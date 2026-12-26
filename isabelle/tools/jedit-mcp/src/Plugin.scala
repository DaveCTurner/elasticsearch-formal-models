package jedit_mcp

import isabelle.*
import isabelle.jedit.{Document_Model, JEdit_Editor, JEdit_Lib, JEdit_Options, PIDE}
import org.gjt.sp.jedit.{Buffer, EBMessage, EBPlugin, View, jEdit}
import org.gjt.sp.jedit.buffer.{BufferAdapter, JEditBuffer}
import org.gjt.sp.jedit.msg.BufferUpdate
import org.gjt.sp.jedit.visitors.SaveCaretInfoVisitor
import org.gjt.sp.util.Log

import java.nio.charset.StandardCharsets.UTF_8
import java.nio.file.{Files, Path}
import java.util.concurrent.{CompletableFuture, TimeUnit, TimeoutException}
import scala.collection.mutable
import scala.jdk.CollectionConverters.*
import scala.jdk.OptionConverters.*
import scala.util.control.NonFatal

/** Uses jEdit's buffer as the source of truth and shares its running PIDE session. */
final class Plugin extends EBPlugin {
  import Mcp.{Obj, argument, obj, result, tool}

  private val string = obj("type" -> "string")
  private val integer = obj("type" -> "integer", "minimum" -> 0)
  private val path = obj("type" -> "string", "description" -> "Absolute local .thy path")
  private val offset = obj("type" -> "integer", "minimum" -> 0,
    "description" -> "Zero-based UTF-16 offset in the live buffer")
  private val edits = obj("type" -> "array", "minItems" -> 1,
    "description" -> ("Each edit is either {start, end, text}, which replaces a range, or " +
      "{old_text, new_text}, which replaces the one place where old_text occurs and fails if there are " +
      "none or several. ASCII symbols such as \\<open> in text, old_text and new_text are decoded."),
    "items" -> obj("type" -> "object", "properties" ->
      obj("start" -> offset, "end" -> offset, "text" -> string,
        "old_text" -> string, "new_text" -> string),
      "additionalProperties" -> false))

  /** How many revisions' diagnostics are remembered for each buffer, for `since_revision`. */
  private val baselineRevisions = 5

  private val checkOptions: List[(String, Obj)] = List(
    "slow_ms" -> obj("type" -> "integer", "minimum" -> 0,
      "description" -> "A running step this old ends the wait. Default 5000"),
    "wait_ms" -> obj("type" -> "integer", "minimum" -> 0,
      "description" -> "Longest wait. Default 20000. Zero returns at once"),
    "warnings" -> obj("type" -> "boolean",
      "description" -> "List warnings in diagnostics. Default false. The reply always has the warnings count"),
    "diagnostics" -> obj("type" -> "string", "enum" -> List("all", "errors_only", "none"),
      "description" -> "Which diagnostics to list. Default all (errors, and warnings if warnings is true)"),
    "max_diagnostics" -> obj("type" -> "integer", "minimum" -> 0,
      "description" -> ("List at most this many diagnostics. The reply then has truncated and " +
        "total_diagnostics")),
    "since_revision" -> obj("type" -> "string",
      "description" -> ("An earlier revision of this buffer that was checked as a whole theory. List only " +
        "the diagnostics not already present, unchanged, at that revision (same message in the same proof). " +
        "The counts still describe the whole current state and omitted_unchanged counts what was left out. " +
        "If that revision is unknown or too old, everything is listed and baseline says so")),
    "summary" -> obj("type" -> "boolean",
      "description" -> ("Reply with counts, the first error (first_error) and the other errors of its " +
        "proof (proof_errors), and only the slow running steps. No warnings are listed. Default false")))

  /** The extra inputs of `check` in bulk mode. `slow_ms` is shared with the single-theory options. */
  private val bulkOptions: List[(String, Obj)] = List(
    "paths" -> obj("type" -> "array", "items" -> string, "minItems" -> 1,
      "description" -> ("Bulk mode: absolute .thy paths, checked in this order. A theory must come after the " +
        "theories it imports. Use instead of path and revision")),
    "root" -> obj("type" -> "string",
      "description" -> ("Bulk mode: absolute path of a ROOT file. Its theories lists are checked in order, " +
        "relative to the session directory and its directories")),
    "reload" -> obj("type" -> "boolean",
      "description" -> ("Bulk mode: reload each theory from disk first, discarding unsaved edits. Default true. " +
        "With false the current buffers, with their unsaved edits, are checked")),
    "on_failure" -> obj("type" -> "string", "enum" -> List("continue", "stop"),
      "description" -> ("Bulk mode: after a theory fails, continue with theories that do not depend on it " +
        "(default), or stop and skip the rest")),
    "on_slow" -> obj("type" -> "string", "enum" -> List("continue", "stop"),
      "description" -> ("Bulk mode: when a step has run for slow_ms, stop and return so that it can be " +
        "canceled (default), or keep waiting")),
    "timeout_ms" -> obj("type" -> "integer", "minimum" -> 0,
      "description" -> "Bulk mode: longest time for the whole call. Default 600000"),
    "clear_required_after" -> obj("type" -> "boolean",
      "description" -> ("Bulk mode: afterwards clear the Required flag of every theory in the session, as " +
        "clear_required_theories does. Default false")))

  private val tools = List(
    tool("list_theories", "List the open local .thy buffers in jEdit. With prefix, only the buffers whose " +
      "path starts with it. With paths_only, the reply is {paths: [...]} instead of {theories: [...]}.",
      Nil,
      "prefix" -> obj("type" -> "string", "description" -> "Only list buffers whose path starts with this string"),
      "paths_only" -> obj("type" -> "boolean",
        "description" -> "Return just the paths, as paths, without revision, length, dirty and status. Default false")),
    tool("open_theory", "Open or select a local theory in jEdit and wait until its buffer has loaded, " +
      "so that the revision in the reply is the one to edit. The path must be an existing file inside a " +
      "directory listed in the plugin's save_roots file. The reply has path, revision, length, dirty and " +
      "status, and no text unless include_text is true.",
      List("path"), "path" -> path,
      "include_text" -> obj("type" -> "boolean",
        "description" -> "Also return the buffer text, as read_theory does. Default false")),
    tool("read_theory", "Read the live theory text and revision, including unsaved human edits. " +
      "Every reply includes the buffer length. Without limit, at most " + defaultReadLimit + " UTF-16 units " +
      "are returned from offset, and the reply has truncated: true when there is more; pass limit to ask for " +
      "more, or use find to get the offsets of the places where a string occurs, without the text.",
      List("path"), "path" -> path,
      "offset" -> obj("type" -> "integer", "minimum" -> 0, "description" -> "First UTF-16 offset to return"),
      "limit" -> obj("type" -> "integer", "minimum" -> 0, "description" -> ("Number of UTF-16 units to return. Default " + defaultReadLimit)),
      "find" -> obj("type" -> "string", "description" -> "Return the places where this string occurs"),
      "max_matches" -> obj("type" -> "integer", "minimum" -> 1, "description" -> "Default 20")),
    tool("reload_theory", "Discard the buffer, including unsaved edits, and reload the theory from disk. " +
      "Use it after the file changed outside jEdit, for example after running the formatter.",
      List("path"), "path" -> path),
    tool("apply_edit", "Change the buffer in the given revision as one jEdit undo action. Give edits, " +
      "or whole_text to replace the whole buffer. With check: true, then check the new revision in the same " +
      "call, as check does, and reply with the check reply (which has the new revision) and applied: true. " +
      "A conflict is refused without editing. offset, in the new buffer, selects one command to check.",
      List("path", "revision"), (List("path" -> path, "revision" -> string, "edits" -> edits,
        "whole_text" -> obj("type" -> "string", "description" -> "Replace the whole buffer with this text"),
        "check" -> obj("type" -> "boolean",
          "description" -> "Check the new revision after the edit, with the options of check. Default false"),
        "offset" -> offset) ++ checkOptions)*),
    tool("check", "Report diagnostics and proof progress for a revision. With paths or root instead of path, " +
      "check several theories in one call (bulk mode): one at a time in order, one compact row each, with " +
      "reload, on_failure, on_slow, slow_ms, timeout_ms and clear_required_after. Without offset, " +
      "mark the theory Required in jEdit and check the whole theory. Waits until the check is complete, " +
      "a step fails or a step has run for slow_ms, and then returns with the reason, " +
      "or returns after wait_ms. The reply counts errors and warnings. After a failure it waits for the " +
      "failing top-level proof to finish, and lists every error in that proof (the first is primary: fix it " +
      "first; the rest are secondary and may be cascades) with the proof each belongs to. Errors in later " +
      "proofs are only counted in later_errors. Warnings are listed only if warnings is true.",
      Nil,
      (List("path" -> path, "revision" -> string, "offset" -> offset) ++ checkOptions ++ bulkOptions)*),
    tool("clear_required_theories", "Clear the Required flag on every loaded theory in jEdit, " +
      "including theories without open buffers. Return the theory paths whose flags were cleared.", Nil),
    tool("proof_state", "Show proof state before or after the command at offset for this revision.",
      List("path", "revision", "offset", "at"), "path" -> path, "revision" -> string,
      "offset" -> offset, "at" -> obj("type" -> "string", "enum" -> List("before", "after"))),
    tool("find_theorems", "Search facts in the live Isabelle context at offset, like jEdit's Find Theorems. " +
      "Returns Isabelle's rendered results and available source locations. The offset acts as the caret, using the state after the " +
      "command jEdit selects there.",
      List("path", "revision", "offset", "query"), "path" -> path, "revision" -> string, "offset" -> offset,
      "query" -> obj("type" -> "string",
        "description" -> "Isabelle find_theorems criteria, e.g. name: add_commute or \"_ + _\". Combine criteria with spaces."),
      "limit" -> obj("type" -> "integer", "minimum" -> 0,
        "description" -> "Maximum displayed results. Defaults to Isabelle's find_theorems_limit option."),
      "allow_duplicates" -> obj("type" -> "boolean",
        "description" -> "Include facts with duplicate propositions. Default false.")),
    tool("cancel", "Request cancellation of a running execution returned by check for this revision.",
      List("path", "revision", "execution"), "path" -> path, "revision" -> string, "execution" -> string),
    tool("save_theory", "Save the specified live revision through jEdit to its file. The buffer must have " +
      "been opened from an existing file. If the file changed on disk since the buffer was loaded, the " +
      "default on_conflict is fail. Use overwrite to write the buffer over the file, or reload to discard " +
      "the buffer and read the file.",
      List("path", "revision"), "path" -> path, "revision" -> string,
      "on_conflict" -> obj("type" -> "string", "enum" -> List("fail", "overwrite", "reload"))))

  // Buffer and session tracking is confined to the Swing event dispatch thread.
  private var server: Option[LocalServer] = None
  private var observedSession: Option[Session] = None
  private val tracked = mutable.Map.empty[Buffer, TrackedBuffer]
  private val progress = Session.Consumer[Session.Commands_Changed]("Isabelle MCP") { changed =>
    GUI_Thread.later {
      tracked.foreach { (buffer, entry) =>
        val relevant = changed.assignment || Document_Model.get_model(buffer)
          .exists(model => changed.nodes.contains(model.node_name))
        if (relevant && !buffer.isClosed && !buffer.isPerformingIO)
          stableSnapshot(buffer).foreach(snapshot => observe(entry, snapshot))
      }
    }
  }

  private final class TrackedBuffer {
    var revision: String = UUID.random_string()
    val runningSince = mutable.Map.empty[Document_ID.Exec, Long]
    /** The diagnostics seen by whole-theory checks of the last few revisions, for `since_revision`. */
    val history = new Incremental.History(baselineRevisions)
    val listener: BufferAdapter = new BufferAdapter {
      override def contentInserted(buffer: JEditBuffer, line: Int, offset: Int,
        lines: Int, length: Int): Unit = changed()
      override def contentRemoved(buffer: JEditBuffer, line: Int, offset: Int,
        lines: Int, length: Int): Unit = changed()
      override def bufferLoaded(buffer: JEditBuffer): Unit = changed()
    }
    private def changed(): Unit = { revision = UUID.random_string() }
  }

  // Theory buffers whose file changed on disk are reloaded, whatever they hold, so jEdit never asks.
  private var watcher: Option[javax.swing.Timer] = None
  private val changedOnDisk = mutable.Map.empty[Buffer, Long]
  private val watchMillis = 250

  /** jEdit reloads a buffer without asking only if it has no unsaved changes, and asks about a deleted file.
    * Reload every theory buffer whose file has changed, once its modification time has stopped changing,
    * which is before jEdit looks when the window gets the focus. */
  private def watchDisk(): Unit =
    try {
      val buffers = jEdit.getBufferManager.getBuffers.asScala.toList
        .filter(buffer => !buffer.isClosed && !buffer.isNewFile && localTheory(buffer.getPath))
      changedOnDisk.filterInPlace((buffer, _) => buffers.contains(buffer))
      buffers.filterNot(loading).foreach { buffer =>
        if (!buffer.getAutoReload) buffer.setAutoReload(true)
        if (buffer.getAutoReloadDialog) buffer.setAutoReloadDialog(false)
        val file = new java.io.File(buffer.getPath)
        val modified = if (file.isFile) file.lastModified() else buffer.getLastModified
        if (modified != buffer.getLastModified) {
          if (changedOnDisk.get(buffer).contains(modified)) {
            changedOnDisk.remove(buffer)
            reloadBuffer(buffer)
          } else changedOnDisk(buffer) = modified
        } else changedOnDisk.remove(buffer)
      }
    } catch { case NonFatal(e) => Log.log(Log.ERROR, this, e) }

  override def start(): Unit = {
    GUI_Thread.later {
      jEdit.setBooleanProperty("autoReload", true)
      jEdit.setBooleanProperty("autoReloadDialog", false)
      val timer = new javax.swing.Timer(watchMillis, (_: java.awt.event.ActionEvent) => watchDisk())
      timer.start()
      watcher = Some(timer)
    }
    ensureSaveRootsFile()
    val endpoint = getPluginHome.toPath.resolve("endpoint")
    val local = new LocalServer(endpoint, () => new Mcp.Connection(tools, call))
    try {
      local.start()
      server = Some(local)
      Log.log(Log.NOTICE, this, s"Isabelle MCP endpoint: $endpoint")
    } catch {
      case NonFatal(e) =>
        local.close()
        Log.log(Log.ERROR, this, e)
    }
  }

  override def stop(): Unit = {
    server.foreach(_.close())
    server = None
    GUI_Thread.now {
      watcher.foreach(_.stop())
      watcher = None
      changedOnDisk.clear()
      observedSession.foreach(_.commands_changed -= progress)
      observedSession = None
      tracked.foreach((buffer, entry) => buffer.removeBufferListener(entry.listener))
      tracked.clear()
    }
  }

  override def handleMessage(message: EBMessage): Unit = message match {
    case update: BufferUpdate if update.getWhat == BufferUpdate.CLOSED =>
      val buffer = update.getBuffer
      tracked.remove(buffer).foreach(entry => buffer.removeBufferListener(entry.listener))
    case _ =>
  }

  private def call(name: String, arguments: Obj): Obj = {
    if (name == "proof_state") proofState(arguments)
    else if (name == "find_theorems") findTheorems(arguments)
    else if (name == "check")
      (if (arguments.contains("paths") || arguments.contains("root")) bulkCheck(arguments) else checkWaiting(arguments))
    else if (name == "apply_edit" && JSON.bool(arguments, "check").getOrElse(false)) applyAndCheck(arguments)
    else if (name == "open_theory") openTheory(arguments)
    else if (name == "read_theory") readTheory(arguments)
    else if (name == "reload_theory") reloadTheory(arguments)
    else GUI_Thread.now {
      name match {
        case "list_theories" =>
          val prefix = JSON.string(arguments, "prefix").getOrElse("")
          val buffers = jEdit.getBufferManager.getBuffers.asScala.toList
            .filter(buffer => localTheory(buffer.getPath) && !buffer.isClosed && buffer.getPath.startsWith(prefix))
          if (JSON.bool(arguments, "paths_only").getOrElse(false))
            result(obj("paths" -> buffers.map(_.getPath)))
          else result(obj("theories" -> buffers.map(buffer => bufferInfo(buffer))))

        case "apply_edit" => withRevision(arguments)((buffer, _) => applyEdit(buffer, arguments))

        case "clear_required_theories" => result(obj("cleared" -> clearRequired()))

        case "cancel" => withRevision(arguments)((buffer, _) => cancel(buffer, arguments))
        case "save_theory" => withRevision(arguments)((buffer, _) => save(buffer, arguments))
        case _ => error(s"Unknown tool $name")
      }
    }
  }

  /** Clear the Required flag of every loaded theory in the session, and return their paths. */
  private def clearRequired(): List[String] = {
    val required = Document_Model.nodes_required().iterator.filter(_.is_theory).toList.sortBy(_.node)
    required.foreach(name => Document_Model.node_required(name, set = false))
    required.map(_.node)
  }

  private def localTheory(value: String): Boolean =
    value.endsWith(".thy") && !value.contains("://") && Path.of(value).isAbsolute

  private def getPath(arguments: Obj): String = {
    val value = argument(JSON.string(arguments, "path"), "path")
    require(localTheory(value), "path must be an absolute local .thy path")
    Path.of(value).toAbsolutePath.normalize().toString
  }

  private def getBuffer(arguments: Obj): Buffer = {
    val requested = getPath(arguments)
    jEdit.getBufferManager.getBuffer(requested).toScala.filter(buffer => !buffer.isClosed && localTheory(buffer.getPath))
      .getOrElse(error(s"Theory is not open: $requested"))
  }

  private def track(buffer: Buffer): TrackedBuffer =
    tracked.getOrElseUpdate(buffer, {
      session()
      val entry = new TrackedBuffer
      buffer.addBufferListener(entry.listener)
      entry
    })

  private def loading(buffer: Buffer): Boolean =
    !buffer.isLoaded || buffer.isPerformingIO

  private def bufferInfo(buffer: Buffer): Obj =
    obj("path" -> buffer.getPath, "dirty" -> buffer.isDirty,
      "revision" -> track(buffer).revision, "length" -> buffer.getLength,
      "status" -> (if (loading(buffer)) "busy" else "ready"))

  /** The most text that read_theory returns when the caller gives no limit; set with -Djedit_mcp.read_limit. */
  private lazy val defaultReadLimit: Int =
    Option(System.getProperty("jedit_mcp.read_limit")).flatMap(_.toIntOption).filter(_ >= 1).getOrElse(4000)

  private def decode(text: String): String = Symbol.decode(text)

  /** The text of a buffer, or the places where a string occurs in it, as requested. */
  private def read(buffer: Buffer, arguments: Obj): Obj = {
    val length = buffer.getLength
    JSON.string(arguments, "find") match {
      case Some(requested) =>
        val needle = decode(requested)
        require(needle.nonEmpty, "find must not be empty")
        val limit = JSON.int(arguments, "max_matches").getOrElse(20)
        require(limit >= 1, "max_matches must be positive")
        val text = buffer.getText(0, length)
        val found = Iterator.iterate(text.indexOf(needle))(at => text.indexOf(needle, at + 1))
          .takeWhile(_ >= 0).take(limit + 1).toList
        bufferInfo(buffer) ++ obj(
          "matches" -> found.take(limit).map(at => obj("start" -> at, "end" -> (at + needle.length),
            "line" -> (buffer.getLineOfOffset(at) + 1))),
          "truncated" -> (found.length > limit))
      case None =>
        val start = JSON.int(arguments, "offset").getOrElse(0)
        require(start >= 0 && start <= length, "offset is outside buffer")
        val explicitLimit = JSON.int(arguments, "limit")
        val requestedEnd =
          math.min(length.toLong, start.toLong + explicitLimit.getOrElse(defaultReadLimit)).toInt
        val end = if (requestedEnd > start && requestedEnd < length &&
          Character.isHighSurrogate(buffer.getText(requestedEnd - 1, 1).charAt(0))) requestedEnd - 1 else requestedEnd
        require(validBoundary(buffer.getText(0, length), start), "offset splits a UTF-16 surrogate pair")
        val reply = bufferInfo(buffer) ++ obj("text" -> buffer.getText(start, end - start), "offset" -> start,
          "end" -> end, "truncated" -> (end < length))
        if (end < length)
          reply ++ obj("hint" -> (s"Returned $start to $end of $length. Use find to locate text, or " +
            "offset and limit to read more."))
        else reply
    }
  }

  /** Wait, outside the event dispatch thread, until jEdit has finished loading the buffer. */
  private def awaitLoaded(buffer: Buffer, timeoutMillis: Long): Unit = {
    val deadline = System.nanoTime() + TimeUnit.MILLISECONDS.toNanos(timeoutMillis)
    while (GUI_Thread.now(loading(buffer)) && System.nanoTime() < deadline) Thread.sleep(25)
  }

  private def openTheory(arguments: Obj): Obj = {
    val buffer = openAllowed(getPath(arguments))
    val includeText = JSON.bool(arguments, "include_text").getOrElse(false)
    GUI_Thread.now(result(
      if (loading(buffer) || !includeText) bufferInfo(buffer) else read(buffer, obj.empty)))
  }

  private def readTheory(arguments: Obj): Obj = {
    val buffer = GUI_Thread.now(getBuffer(arguments))
    awaitLoaded(buffer, 5000)
    GUI_Thread.now(result(if (loading(buffer)) bufferInfo(buffer) else read(buffer, arguments)))
  }

  /** Reload from disk without asking. `Buffer.reload` asks before it discards unsaved changes, which would
    * block the request on a dialog, so this does the rest of what it does: remember the carets and load. */
  private def reloadBuffer(buffer: Buffer): Unit = {
    val view = Option(jEdit.getActiveView).getOrElse(error("jEdit has no active view"))
    track(buffer)
    view.visit(new SaveCaretInfoVisitor)
    buffer.load(view, true)
  }

  /** Reload the buffer of a theory from disk, or open the theory if it has no buffer, and wait for the load. */
  private def reloadedBuffer(requested: String): Buffer = {
    val existing = GUI_Thread.now(jEdit.getBufferManager.getBuffer(requested).toScala.filter(!_.isClosed))
    val buffer = existing match {
      case Some(open) =>
        GUI_Thread.now {
          require(new java.io.File(requested).isFile, s"File does not exist: $requested")
          reloadBuffer(open)
          open
        }
      case None => openAllowed(requested)
    }
    awaitLoaded(buffer, 15000)
    buffer
  }

  private def reloadTheory(arguments: Obj): Obj = {
    val buffer = reloadedBuffer(getPath(arguments))
    GUI_Thread.now(result(if (loading(buffer)) bufferInfo(buffer)
      else bufferInfo(buffer) + ("status" -> "reloaded")))
  }

  private def revisionBuffer(arguments: Obj): Either[Obj, (Buffer, TrackedBuffer)] = {
    val buffer = getBuffer(arguments)
    val entry = track(buffer)
    val revision = argument(JSON.string(arguments, "revision"), "revision")
    if (entry.revision != revision)
      Left(result(bufferInfo(buffer) + ("status" -> "conflict"), failed = true))
    else if (loading(buffer)) Left(result(bufferInfo(buffer)))
    else Right((buffer, entry))
  }

  private def withRevision(arguments: Obj)(body: (Buffer, TrackedBuffer) => Obj): Obj =
    revisionBuffer(arguments).fold(identity, body.tupled)

  private case class Edit(start: Int, end: Int, text: String)

  private def lineFeeds(inserted: String): String = {
    require(!inserted.contains('\r'), "Use LF line endings in edits")
    inserted
  }

  /** An edit by range, or by the one place where a text occurs. */
  private def resolve(text: String, item: Obj): Edit =
    if (item.contains("old_text") || item.contains("new_text")) {
      require(!item.contains("start") && !item.contains("end") && !item.contains("text"),
        "An edit is either start, end and text, or old_text and new_text")
      val old = decode(argument(JSON.string(item, "old_text"), "old_text"))
      val fresh = lineFeeds(decode(argument(JSON.string(item, "new_text"), "new_text")))
      require(old.nonEmpty, "old_text must not be empty")
      val first = text.indexOf(old)
      require(first >= 0, "old_text does not occur in the buffer")
      require(text.indexOf(old, first + 1) < 0, "old_text occurs more than once. Include more context")
      Edit(first, first + old.length, fresh)
    } else {
      val start = argument(JSON.int(item, "start"), "start")
      val end = argument(JSON.int(item, "end"), "end")
      require(start >= 0 && end >= start && end <= text.length, "Edit range is outside buffer")
      require(validBoundary(text, start) && validBoundary(text, end),
        "Edit range splits a UTF-16 surrogate pair")
      Edit(start, end, lineFeeds(decode(argument(JSON.string(item, "text"), "text"))))
    }

  private def applyEdit(buffer: Buffer, arguments: Obj): Obj = {
    require(buffer.isEditable, "Buffer is read-only")
    val text = buffer.getText(0, buffer.getLength)
    val whole = JSON.string(arguments, "whole_text")
    val items = JSON.list(arguments, "edits", JSON.Object.unapply)
    require(whole.isDefined != items.isDefined, "Give exactly one of edits and whole_text")
    val replacements = (whole match {
      case Some(replacement) => List(Edit(0, text.length, lineFeeds(decode(replacement))))
      case None => items.get.map(resolve(text, _))
    }).sortBy(_.start)
    require(replacements.nonEmpty, "At least one edit is required")
    require(replacements.zip(replacements.drop(1)).forall { (left, right) =>
      left.start < right.start && left.end <= right.start
    }, "Edits must have distinct starts and may not overlap")

    JEdit_Lib.buffer_edit(buffer) {
      replacements.reverseIterator.foreach { edit =>
        if (text.substring(edit.start, edit.end) != edit.text) {
          buffer.remove(edit.start, edit.end - edit.start)
          buffer.insert(edit.start, edit.text)
        }
      }
    }
    result(bufferInfo(buffer))
  }

  /** `apply_edit` with `check`. The edit runs on the event dispatch thread. The check then waits off it,
    * on the new revision. The reply is the check reply with `applied: true`. If nothing was applied (a
    * conflict or a loading buffer), the reply is the one of `apply_edit` without `check`. */
  private def applyAndCheck(arguments: Obj): Obj = {
    // Refuse bad check options before changing the buffer.
    diagnosticOptions(arguments)
    for (name <- List("slow_ms", "wait_ms"); if arguments.contains(name))
      require(argument(JSON.int(arguments, name), name) >= 0, s"$name must be nonnegative")
    val (reply, revision) = GUI_Thread.now {
      revisionBuffer(arguments) match {
        case Left(refused) => (refused, None)
        case Right((buffer, entry)) =>
          val applied = applyEdit(buffer, arguments)
          (applied, Some(entry.revision))
      }
    }
    revision match {
      case None => reply
      case Some(fresh) =>
        val checked = checkWaiting(arguments + ("revision" -> fresh))
        result(content(checked) + ("applied" -> true), failed = checked.get("isError").contains(true))
    }
  }

  private def validBoundary(text: String, offset: Int): Boolean =
    offset == 0 || offset == text.length ||
      !Character.isSurrogatePair(text.charAt(offset - 1), text.charAt(offset))

  /** One absolute directory per line. The agent cannot change this file by editing the workspace. */
  private def saveRootsFile: Path = getPluginHome.toPath.resolve("save_roots")

  private def ensureSaveRootsFile(): Unit =
    if (!Files.exists(saveRootsFile)) {
      Files.createDirectories(saveRootsFile.getParent)
      Files.writeString(saveRootsFile,
        "# Directories the plugin may open. One absolute directory per line.\n",
        UTF_8)
    }

  /** Reread on each save so an edit takes effect without restarting jEdit. */
  private def configuredSaveRoots: List[Path] =
    if (!Files.isRegularFile(saveRootsFile)) Nil
    else Files.readAllLines(saveRootsFile, UTF_8).asScala.toList.flatMap { line =>
      val text = line.trim
      if (text.isEmpty || text.startsWith("#")) None
      else {
        val path = Path.of(text)
        if (path.isAbsolute) Some(path.toAbsolutePath.normalize) else None
      }
    }

  /** Where the file is, following a symlink. */
  private def realSavePath(target: Path): Path = {
    val normalized = target.toAbsolutePath.normalize
    require(Files.isRegularFile(normalized), s"File does not exist: $normalized")
    normalized.toRealPath()
  }

  private def requireInsideSaveRoots(target: Path): Unit = {
    val real = realSavePath(target)
    val allowed = configuredSaveRoots.exists(root => Files.isDirectory(root) && real.startsWith(root.toRealPath()))
    require(allowed, s"path must be inside a directory listed in $saveRootsFile. One absolute directory per line")
  }

  /** Open an existing theory. The path must be inside save_roots, including when the buffer is already open. */
  private def openAllowed(requested: String): Buffer = {
    requireInsideSaveRoots(Path.of(requested))
    val buffer = GUI_Thread.now {
      val view = Option(jEdit.getActiveView).getOrElse(error("jEdit has no active view"))
      Option(jEdit.openFile(view, requested)).getOrElse(error(s"Could not open $requested"))
    }
    awaitLoaded(buffer, 15000)
    buffer
  }

  private def save(buffer: Buffer, arguments: Obj): Obj = {
    val view = Option(jEdit.getActiveView).getOrElse(error("jEdit has no active view"))
    val policy = JSON.string(arguments, "on_conflict").getOrElse("fail")
    require(Set("fail", "overwrite", "reload")(policy), "on_conflict must be fail, overwrite or reload")
    // A buffer jEdit has never saved, such as the default Scratch buffer, has no file. Passing no path
    // to save would open a dialog.
    require(!buffer.isNewFile, "Buffer has never been saved")
    val file = new java.io.File(buffer.getPath)
    val diskChanged = !file.isFile || file.lastModified() != buffer.getLastModified
    if (diskChanged && policy == "fail") {
      result(bufferInfo(buffer) + ("status" -> "disk_conflict"), failed = true)
    }
    else if (diskChanged && policy == "reload") {
      if (file.isFile) {
        reloadBuffer(buffer)
        result(bufferInfo(buffer) + ("status" -> "reloading"))
      } else result(bufferInfo(buffer) + ("status" -> "disk_conflict"), failed = true)
    }
    else if (!diskChanged && !buffer.isDirty)
      result(bufferInfo(buffer) + ("status" -> "saved"))
    else if ({
      // jEdit asks before it overwrites a file that changed since the buffer was loaded, which would block
      // the request on a dialog, so say that the buffer is as new as the file.
      if (diskChanged && file.isFile) buffer.setLastModified(file.lastModified())
      buffer.save(view, null, true)
    })
      result(bufferInfo(buffer) + ("status" -> "saving"))
    else result(bufferInfo(buffer) + ("status" -> "save_failed"), failed = true)
  }

  private def session(): Option[Session] = {
    val current = PIDE.get_plugin.flatMap(plugin => Option(plugin.session)).filter(_.is_ready)
    if (current != observedSession) {
      observedSession.foreach(_.commands_changed -= progress)
      current.foreach(_.commands_changed += progress)
      tracked.valuesIterator.foreach(_.runningSince.clear())
      observedSession = current
    }
    current
  }

  private def stableSnapshot(buffer: Buffer): Option[Document.Snapshot] =
    if (PIDE.get_plugin.flatMap(plugin => Option(plugin.session)).exists(_.is_ready))
      Document_Model.get_snapshot(buffer).filterNot(_.is_outdated)
    else None

  private case class Step(command: Command, start: Int, status: Document_Status.Command_Status,
    executions: List[Document_ID.Exec])

  private def steps(snapshot: Document.Snapshot): Iterator[Step] = {
    val executions = snapshot.state.the_assignment(snapshot.version).command_execs
    snapshot.node.command_iterator().filterNot(_._1.is_ignored).map { (command, start) =>
      Step(command, start, snapshot.state.command_status(snapshot.version, command),
        executions.getOrElse(command.id, Nil))
    }
  }

  private def observe(entry: TrackedBuffer, snapshot: Document.Snapshot): List[Step] = {
    val current = steps(snapshot).toList
    val running = current.iterator.filter(_.status.is_running).flatMap(_.executions.headOption).toSet
    val now = System.nanoTime()
    entry.runningSince.filterInPlace((execution, _) => running(execution))
    running.foreach(execution => entry.runningSince.getOrElseUpdate(execution, now))
    current
  }

  private def commandInfo(buffer: Buffer, step: Step): Obj =
    obj("command" -> step.command.span.name, "start" -> step.start,
      "end" -> (step.start + step.command.length), "line" -> (buffer.getLineOfOffset(step.start) + 1))

  private def checkedOffset(buffer: Buffer, arguments: Obj): Option[Int] =
    if (arguments.contains("offset")) {
      val offset = argument(JSON.int(arguments, "offset"), "offset")
      require(offset >= 0 && offset <= buffer.getLength, "offset is outside buffer")
      Some(offset)
    } else None

  private val settledStatuses = Set("checked", "failed", "canceled", "unavailable",
    "checking_unavailable", "conflict")

  private def content(reply: Obj): Obj =
    JSON.Object.unapply(reply.getOrElse("structuredContent", obj.empty)).getOrElse(obj.empty)

  private def listOf(value: Option[Any]): List[Any] = value match {
    case Some(items: List[?]) => items
    case _ => Nil
  }

  /** The reason for ending the wait, if the reply of one look at the check gives one. A failure ends the
    * wait once the failing proof has finished (`proof_unfinished` is 0), so that the reply lists all its
    * errors. When `expired` is true, the wait is over and a failure is reported as it is. */
  private def checkReason(reply: Obj, expired: Boolean = false, ignoreSlow: Boolean = false): Option[String] = {
    val state = content(reply)
    val status = JSON.string(state, "status").getOrElse("")
    val failed = status == "failed" || JSON.int(state, "errors").getOrElse(0) > 0
    val unfinished = JSON.int(state, "proof_unfinished").getOrElse(0)
    val slow = listOf(state.get("running")).exists {
      case item: Map[String @unchecked, Any @unchecked] => item.get("slow").contains(true)
      case _ => false
    }
    if (failed && (unfinished == 0 || expired)) Some("failed")
    else if (!failed && settledStatuses(status)) Some(status)
    else if (slow && !ignoreSlow) Some("slow")
    else None
  }

  /** Look at the check repeatedly, off the event dispatch thread, until it is complete, a step has failed or
    * a step has run for a long time, or the wait is over. */
  private def checkWaiting(arguments: Obj): Obj = {
    val waitMillis = JSON.int(arguments, "wait_ms").getOrElse(20000)
    require(waitMillis >= 0, "wait_ms must be nonnegative")
    val deadline = System.nanoTime() + TimeUnit.MILLISECONDS.toNanos(waitMillis)
    def expired: Boolean = System.nanoTime() >= deadline
    def look(): Obj = GUI_Thread.now(withRevision(arguments)(check(_, _, arguments)))
    var reply = look()
    var reason = checkReason(reply, expired)
    while (reason.isEmpty && !expired) {
      Thread.sleep(100)
      reply = look()
      reason = checkReason(reply, expired)
    }
    result(content(reply) + ("reason" -> reason.getOrElse("timeout")),
      failed = reply.get("isError").contains(true))
  }

  private case class BulkOptions(reload: Boolean, onFailure: String, onSlow: String, slowMillis: Int,
    timeoutMillis: Int, clearAfter: Boolean)

  private def bulkOptionsOf(arguments: Obj): BulkOptions = {
    def choice(name: String): String = {
      val value = JSON.string(arguments, name).getOrElse(if (name == "on_slow") "stop" else "continue")
      require(Set("continue", "stop")(value), s"$name must be continue or stop")
      value
    }
    for (name <- List("path", "revision", "offset", "since_revision"); if arguments.contains(name))
      require(false, s"$name cannot be combined with paths or root")
    require(!(arguments.contains("paths") && arguments.contains("root")), "Give paths or root, not both")
    val slow = if (arguments.contains("slow_ms")) argument(JSON.int(arguments, "slow_ms"), "slow_ms") else 5000
    val timeout = if (arguments.contains("timeout_ms"))
      argument(JSON.int(arguments, "timeout_ms"), "timeout_ms") else 600000
    require(slow >= 0, "slow_ms must be nonnegative")
    require(timeout >= 0, "timeout_ms must be nonnegative")
    BulkOptions(JSON.bool(arguments, "reload").getOrElse(true), choice("on_failure"), choice("on_slow"),
      slow, timeout, JSON.bool(arguments, "clear_required_after").getOrElse(false))
  }

  /** The theories of a bulk call, in order: a path, or for a theory of a `ROOT` file that does not exist, its
    * name as `Left`. */
  private def bulkTargets(arguments: Obj): List[Either[String, String]] =
    JSON.string(arguments, "root") match {
      case Some(root) =>
        val file = Path.of(root)
        require(file.isAbsolute && file.getFileName.toString == "ROOT" && file.toFile.isFile,
          "root must be the absolute path of an existing ROOT file")
        requireInsideSaveRoots(file)
        val dir = file.getParent
        val entries = Sessions.parse_root_entries(isabelle.Path.explode(file.toString)).map { entry =>
          (dir.resolve(entry.path).normalize().toString, entry.directories,
            entry.theories.flatMap(_._2.map(_._1._1)))
        }
        Bulk.resolveRoot(entries, name => new java.io.File(name).isFile)
      case None =>
        val paths = argument(JSON.strings(arguments, "paths"), "paths")
        paths.foreach(value => require(localTheory(value), s"Not an absolute local .thy path: $value"))
        Bulk.distinct(paths.map(value => Path.of(value).toAbsolutePath.normalize().toString)).map(Right(_))
    }

  /** The theories that a theory imports, as the prover resolves them, from the current text of the buffer.
    * Empty if the text has no valid header or the buffer has no document model yet. */
  private def headerImports(buffer: Buffer): List[String] =
    Document_Model.get_model(buffer).toList.flatMap { model =>
      PIDE.resources.check_thy(model.node_name, Scan.char_reader(buffer.getText(0, buffer.getLength)),
        strict = false).imports.map(_.node)
    }

  private def openedBuffer(requested: String): Buffer = openAllowed(requested)

  /** Check one theory of a bulk call to the end. Returns its row, and what stops the call, if anything. */
  private def bulkTheory(path: String, options: BulkOptions, deadline: Long,
    outcomes: Map[String, String], listed: Map[String, String]): (Bulk.Row, Option[String]) = {
    val started = System.nanoTime()
    def elapsed = TimeUnit.NANOSECONDS.toMillis(System.nanoTime() - started)
    def unavailable(reason: String) = (Bulk.Row(path, "unavailable", reason = Some(reason)), None)
    try {
      val existing = GUI_Thread.now(jEdit.getBufferManager.getBuffer(path).toScala.filter(!_.isClosed))
      if (!new java.io.File(path).isFile && (options.reload || existing.isEmpty)) return unavailable("not_found")
      val buffer = if (options.reload) reloadedBuffer(path) else existing.getOrElse(openedBuffer(path))
      // The revision is the one the reload or the load produced. The plugin's disk watcher can still reload
      // the buffer once more if the file changes again, which is handled as a conflict below.
      def revisionNow(): Option[String] = {
        awaitLoaded(buffer, 15000)
        GUI_Thread.now(if (loading(buffer)) None else Some(track(buffer).revision))
      }
      var revision = revisionNow()
      if (revision.isEmpty) return unavailable("loading")
      Bulk.blockedBy(GUI_Thread.now(headerImports(buffer)), outcomes) match {
        case Some(dependency) =>
          return (Bulk.skipped(path, "dependency_failed", Some(listed.getOrElse(dependency, dependency))), None)
        case None =>
      }

      val slowSteps = new Bulk.SlowSteps
      var state: Obj = obj.empty
      var reason: Option[String] = None
      var conflicts = 0
      var over = false
      while (!over) {
        val arguments = obj("path" -> path, "revision" -> revision.get, "slow_ms" -> options.slowMillis,
          "summary" -> true, "max_diagnostics" -> 0)
        val (reply, unterminated) = GUI_Thread.now {
          revisionBuffer(arguments).fold((_, 0), (buffer, entry) => checkState(buffer, entry, arguments))
        }
        state = content(reply)
        val slowNow = listOf(state.get("running")).flatMap(Bulk.slowOf)
        slowSteps.observe(slowNow)
        val expired = System.nanoTime() >= deadline
        reason = checkReason(reply, expired, ignoreSlow = options.onSlow == "continue")
        if (reason.contains("conflict") && options.reload && conflicts < 3) {
          conflicts += 1
          revision = revisionNow()
          if (revision.isEmpty) { reason = Some("loading"); over = true }
        }
        else if (Bulk.waitOver(reason, options.onFailure, unterminated, expired)) over = true
        else if (options.onSlow == "stop" && slowNow.nonEmpty) { reason = Some("slow"); over = true }
        else if (expired) { reason = Some("timeout"); over = true }
        else Thread.sleep(100)
      }
      val why = reason.getOrElse("timeout")
      val errors = JSON.int(state, "errors").getOrElse(0)
      val status = Bulk.rowStatus(why, JSON.string(state, "status").getOrElse(""), errors)
      val running = listOf(state.get("running")).flatMap(Bulk.slowOf).map(_.execution).toSet
      val row = Bulk.Row(path, status, revision, if (status == "running" || status == "unavailable") Some(why) else None,
        None, errors, JSON.int(state, "warnings").getOrElse(0), Bulk.firstError(state.getOrElse("first_error", null)),
        slowSteps.result(running), Some(elapsed))
      (row, Bulk.stopAfter(status, options.onFailure, options.onSlow, why))
    } catch {
      case NonFatal(e) => (Bulk.Row(path, "unavailable", reason = Some(Option(e.getMessage).getOrElse(e.getClass.getSimpleName))), None)
    }
  }

  /** Bulk `check`: the theories one at a time, in order, each to the end before the next is marked required. */
  private def bulkCheck(arguments: Obj): Obj = {
    val options = bulkOptionsOf(arguments)
    val targets = bulkTargets(arguments)
    require(targets.nonEmpty, "No theories to check")
    val started = System.nanoTime()
    val deadline = started + TimeUnit.MILLISECONDS.toNanos(options.timeoutMillis)
    val listed = targets.collect { case Right(path) => Bulk.canonical(path) -> path }.toMap
    val rows = mutable.ListBuffer.empty[Bulk.Row]
    val outcomes = mutable.Map.empty[String, String]
    var stop: Option[String] = None
    var remaining = targets
    while (remaining.nonEmpty && stop.isEmpty) {
      val target = remaining.head
      remaining = remaining.tail
      if (System.nanoTime() >= deadline) {
        stop = Some(Bulk.Timeout)
        remaining = target :: remaining
      } else target match {
        case Left(name) => rows += Bulk.Row(name, "unavailable", reason = Some("not_found"))
        case Right(path) =>
          val (row, stopped) = bulkTheory(path, options, deadline, outcomes.toMap, listed)
          rows += row
          outcomes(Bulk.canonical(path)) = row.status
          stop = stopped
      }
    }
    stop.foreach(why => rows ++= Bulk.skippedRest(remaining.map(_.merge), why))
    val all = rows.toList
    val cleared = if (Bulk.clearsRequired(options.clearAfter, all)) Some(GUI_Thread.now(clearRequired()).size) else None
    result(obj((Bulk.summary(all, stop) ++
      Map("theories" -> all.map(_.toMap), "elapsed_ms" -> TimeUnit.NANOSECONDS.toMillis(System.nanoTime() - started)) ++
      cleared.map("cleared_required" -> _)).toSeq*))
  }

  /** What `check` lists. `warnings` has no effect when `mode` is not `all`. */
  private case class DiagnosticOptions(warnings: Boolean, mode: String, max: Option[Int], summary: Boolean,
    since: Option[String])

  private def diagnosticOptions(arguments: Obj): DiagnosticOptions = {
    val mode = JSON.string(arguments, "diagnostics").getOrElse("all")
    require(Set("all", "errors_only", "none")(mode), "diagnostics must be all, errors_only or none")
    val max = if (arguments.contains("max_diagnostics"))
      Some(argument(JSON.int(arguments, "max_diagnostics"), "max_diagnostics")) else None
    require(max.forall(_ >= 0), "max_diagnostics must be nonnegative")
    val since = if (arguments.contains("since_revision"))
      Some(argument(JSON.string(arguments, "since_revision"), "since_revision")) else None
    DiagnosticOptions(JSON.bool(arguments, "warnings").getOrElse(false), mode, max,
      JSON.bool(arguments, "summary").getOrElse(false), since)
  }

  /** The diagnostics of the selected steps, as fields of the `check` reply: the counts, the failing proof and
    * the listed diagnostics. `all` holds every step of the snapshot, in order, to find each step's proof.
    * Only errors from the proof with the first error are listed. With a `baseline` (the diagnostics of an
    * earlier revision), diagnostics that match it are not listed, and the failing proof is the one with the
    * first error that does not match; the counts still cover all diagnostics. Also returns the keys of all
    * the diagnostics, to remember them as a baseline. */
  private def diagnosticsReport(buffer: Buffer, snapshot: Document.Snapshot, all: List[Step],
    selected: List[Step], options: DiagnosticOptions, baseline: Option[Incremental.Tally]): (Obj, List[Incremental.Key]) = {
    val proofs = Proofs.enclosing(all.map(_.command.span.kind.keyword_kind))
    val position = all.iterator.zipWithIndex.map((step, i) => step.command.id -> i).toMap
    def group(step: Step): Int = proofs(position(step.command.id)).getOrElse(position(step.command.id))
    val found = for {
      step <- selected
      elem <- snapshot.command_results(step.command).iterator.map(_._2).toList
      if Protocol.is_error(elem) || Protocol.is_warning_or_legacy(elem)
    } yield (step, elem)
    val keys = found.map { (step, elem) =>
      Incremental.Key(Protocol.is_error(elem), Protocol.message_text(elem, recode = Symbol.decode),
        all(group(step)).command.source)
    }
    val same = baseline.map(Incremental.unchanged(keys, _)).getOrElse(Vector.fill(found.size)(false))
    val fresh = found.indices.filterNot(same).toList
    val plan = Proofs.plan(
      fresh.map(i => Proofs.Item(group(found(i)._1), Protocol.is_error(found(i)._2))),
      options.mode, options.warnings, options.summary, options.max)
    val failing = plan.failing.orElse(found.collectFirst { case (step, elem) if Protocol.is_error(elem) => group(step) })
    val listed = plan.listed.map { (position0, role) =>
      val (step, elem) = found(fresh(position0))
      val error = Protocol.is_error(elem)
      commandInfo(buffer, step) ++
        obj("severity" -> (if (error) "error" else "warning"),
          "message" -> Protocol.message_text(elem, recode = Symbol.decode)) ++
        proofs(position(step.command.id)).map(i => obj("proof" -> commandInfo(buffer, all(i))))
          .getOrElse(obj.empty) ++
        role.map(r => obj("role" -> r)).getOrElse(obj.empty)
    }
    val unfinished = failing.fold(0) { failing =>
      selected.count(step => group(step) == failing && !step.status.is_terminated && !step.status.is_failed)
    }
    val laterErrors = found.count((step, elem) => Protocol.is_error(elem) && !failing.contains(group(step)))
    val counts = obj("errors" -> found.count((_, elem) => Protocol.is_error(elem)),
      "warnings" -> found.count((_, elem) => !Protocol.is_error(elem)),
      "later_errors" -> laterErrors, "proof_unfinished" -> unfinished)
    val capped = if (options.max.isEmpty) obj.empty
      else obj("truncated" -> plan.truncated, "total_diagnostics" -> plan.total)
    val omitted = if (baseline.isEmpty) obj.empty
      else obj("omitted_unchanged" -> obj(
        "errors" -> found.indices.count(i => same(i) && keys(i).error),
        "warnings" -> found.indices.count(i => same(i) && !keys(i).error)))
    val report =
      if (options.summary)
        counts ++ capped ++ omitted ++ listed.headOption.map(e => obj("first_error" -> e)).getOrElse(obj.empty) ++
          obj("proof_errors" -> listed.drop(1))
      else counts ++ capped ++ omitted ++ obj("diagnostics" -> listed)
    (report, keys)
  }

  private def check(buffer: Buffer, entry: TrackedBuffer, arguments: Obj): Obj =
    checkState(buffer, entry, arguments)._1

  /** One look at the check: the reply, and how many of the selected steps have not yet ended (finished,
    * failed or canceled), which bulk mode uses to tell when a failed theory has stopped running. */
  private def checkState(buffer: Buffer, entry: TrackedBuffer, arguments: Obj): (Obj, Int) = {
    val offset = checkedOffset(buffer, arguments)
    val slowMillis = if (arguments.contains("slow_ms"))
      argument(JSON.int(arguments, "slow_ms"), "slow_ms") else 5000
    require(slowMillis >= 0, "slow_ms must be nonnegative")
    val options = diagnosticOptions(arguments)
    val base = bufferInfo(buffer)
    if (session().isEmpty || !JEdit_Options.continuous_checking())
      return (result(base + ("status" -> "checking_unavailable")), 0)

    if (offset.isEmpty) {
      Document_Model.get_model(buffer).foreach { model =>
        Document_Model.node_required(model.node_name, set = true)
      }
    }

    stableSnapshot(buffer) match {
      case None => (result(base + ("status" -> "pending")), 0)
      case Some(snapshot) =>
        val current = observe(entry, snapshot)
        val target = offset.flatMap(snapshot.current_command(snapshot.node_name, _))
        val selected = if (offset.isEmpty) current else current.filter(step => target.contains(step.command))
        val running = current.filter(_.status.is_running).map { step =>
          val elapsed = step.executions.headOption.flatMap(entry.runningSince.get)
            .map(since => TimeUnit.NANOSECONDS.toMillis(System.nanoTime() - since)).getOrElse(0L)
          commandInfo(buffer, step) ++ obj("running_ms" -> elapsed, "slow" -> (elapsed >= slowMillis),
            "execution" -> step.executions.headOption.map(_.toString).orNull)
        }
        // The baseline is looked up before this look is remembered. The current revision is no baseline for
        // itself, since the repeated looks of one wait would then hide what an earlier look listed.
        val (baselineState, baseline) = options.since match {
          case None => (obj.empty, None)
          case Some(since) =>
            val found = if (since == entry.revision) None else entry.history.get(since)
            val state = if (since == entry.revision) "current" else if (found.isDefined) "available" else "unknown"
            (obj("since_revision" -> since, "baseline" -> state), found)
        }
        val (report, keys) = diagnosticsReport(buffer, snapshot, current, selected, options, baseline)
        // Only whole-theory looks see every diagnostic, so only they can serve as a baseline.
        if (offset.isEmpty) entry.history.record(entry.revision, Incremental.tally(keys))
        val status =
          if (JSON.int(report, "errors").getOrElse(0) > 0) "failed"
          else if (selected.exists(_.status.is_canceled)) "canceled"
          else if (selected.exists(_.status.is_failed)) "failed"
          else if (selected.isEmpty && offset.nonEmpty) "unavailable"
          else if (selected.nonEmpty && selected.forall(_.status.is_finished)) "checked"
          else if (running.nonEmpty) "running"
          else "pending"
        // A summary lists only the slow steps, which are the ones to inspect or cancel.
        val steps = if (options.summary)
          obj("running" -> running.filter(_.get("slow").contains(true)), "running_steps" -> running.size)
        else obj("running" -> running)
        (result(base ++ obj("status" -> status) ++ baselineState ++ report ++ steps ++
          obj("commands" -> selected.size, "finished" -> selected.count(_.status.is_finished))),
          selected.count(step => !step.status.is_terminated && !step.status.is_failed))
    }
  }

  private def cancel(buffer: Buffer, arguments: Obj): Obj = {
    val requested = argument(JSON.string(arguments, "execution"), "execution")
    val execution = for {
      current <- session()
      snapshot <- stableSnapshot(buffer)
      step <- steps(snapshot).find(step =>
        step.status.is_running && step.executions.headOption.exists(_.toString == requested))
      id <- step.executions.headOption
    } yield { current.cancel_exec(id); id }
    result(bufferInfo(buffer) ++ obj(
      "status" -> (if (execution.isDefined) "cancel_requested" else "unavailable"),
      "execution" -> requested))
  }

  private def proofState(arguments: Obj): Obj =
    commandQuery(arguments, "print_state", Nil, before = {
      val boundary = argument(JSON.string(arguments, "at"), "at")
      require(Set("before", "after")(boundary), "at must be before or after")
      boundary == "before"
    }) { (base, output) =>
      val states = output.messages.filter(Protocol.is_state).map(queryText)
      if (states.isEmpty) result(base + ("status" -> "unavailable"))
      else result(base ++ obj("status" -> "ready", "state" -> states.mkString("\n")))
    }

  private def findTheorems(arguments: Obj): Obj = {
    val criteria = argument(JSON.string(arguments, "query"), "query")
    val limit = if (arguments.contains("limit")) {
      val value = argument(JSON.int(arguments, "limit"), "limit")
      require(value >= 0, "limit must be nonnegative")
      Some(value)
    } else None
    val duplicates = if (arguments.contains("allow_duplicates"))
      argument(JSON.bool(arguments, "allow_duplicates"), "allow_duplicates") else false
    commandQuery(arguments, "find_theorems",
      List(limit.getOrElse(PIDE.options.int("find_theorems_limit")).toString, duplicates.toString, criteria)) {
      (base, output) =>
      val errors = output.messages.filter(Protocol.is_error).map(queryText)
      val results = output.messages.filter(Protocol.is_writeln)
      if (errors.nonEmpty) result(base ++ obj("status" -> "error", "message" -> errors.mkString("\n")), failed = true)
      else if (results.isEmpty) result(base + ("status" -> "unavailable"))
      else result(base ++ obj("status" -> "ready", "output" -> results.map(queryText).mkString("\n"),
        "locations" -> theoremLocations(results, output.snapshot)))
    }
  }

  /** Isabelle prints one ITEM per result, with the fact entity in its heading. */
  private def theoremLocations(results: XML.Body, snapshot: Document.Snapshot): List[Obj] = {
    def facts(body: XML.Body, inItem: Boolean): Iterator[(String, Position.T)] =
      body.iterator.flatMap {
        case XML.Elem(Markup(Markup.ITEM, _), children) if !inItem => facts(children, inItem = true).take(1)
        case XML.Elem(markup @ Markup.Entity("fact", name), _) if inItem =>
          Iterator.single((name, markup.properties))
        case XML.Wrapped_Elem(_, _, children) => facts(children, inItem)
        case XML.Elem(_, children) => facts(children, inItem)
        case _ => Iterator.empty
      }

    facts(results, inItem = false).distinct.flatMap { (name, properties) =>
      val commandPosition = properties match {
        case Position.Item_Def_Id(id, range) => snapshot.find_command_position(id, range.start)
        case _ => None
      }
      commandPosition.map(pos => obj("name" -> name, "path" -> pos.name,
        "line" -> pos.line1, "column" -> pos.column1)).orElse {
        for {
          source <- Position.Def_File.unapply(properties)
          path <- PIDE.session.store.source_file(source)
        } yield obj("name" -> name, "path" -> path) ++ Position.Def_Line.unapply(properties).map("line" -> _)
      }
    }.toList
  }

  private def queryText(message: XML.Elem): String = Protocol.message_text(message, recode = Symbol.decode)

  private def commandQuery(arguments: Obj, operation: String, queryArgs: => List[String], before: => Boolean = false)
    (reply: (Obj, Editor.Output) => Obj): Obj = {
    val completed = new CompletableFuture[Unit]()
    val prepared = GUI_Thread.now {
      revisionBuffer(arguments).flatMap { (buffer, _) =>
        val offset = argument(checkedOffset(buffer, arguments), "offset")
        val previous = before
        val current = session()
        val snapshot = stableSnapshot(buffer)
        val choice = for {
          active <- current
          snap <- snapshot
          at <- snap.current_command(snap.node_name, offset)
          command <- if (previous) snap.node.commands.reverse.iterator(at).drop(1).find(_.is_proper) else Some(at)
        } yield (active, snap, command)
        choice match {
          case Some((active, snap, command)) =>
            val status = snap.state.command_status(snap.version, command)
            if (status.is_finished) Right(startCommandQuery(active, buffer, command, operation, queryArgs, completed))
            else Left(result(bufferInfo(buffer) + ("status" ->
              (if (status.is_failed || status.is_canceled) "unavailable" else "pending"))))
          case None => Left(result(bufferInfo(buffer) + ("status" ->
            (if (snapshot.isDefined) "unavailable" else "pending"))))
        }
      }
    }

    prepared match {
      case Right(CommandQuery(active, query, messages)) =>
        try {
          val done = try { completed.get(3, TimeUnit.SECONDS); true }
            catch { case _: TimeoutException => false }
          GUI_Thread.now {
            withRevision(arguments) { (buffer, _) =>
              val base = bufferInfo(buffer)
              if (!done || !session().contains(active)) result(base + ("status" -> "pending"))
              else reply(base, messages.output)
            }
          }
        } finally GUI_Thread.now {
          query.deactivate()
          if (PIDE.get_plugin.isDefined) PIDE.editor.invoke()
        }
      case Left(reply) => reply
    }
  }

  private final class QueryMessages {
    var output: Editor.Output = Editor.Output.init
  }

  private case class CommandQuery(session: Session, query: Query_Operation, messages: QueryMessages)

  private def startCommandQuery(active: Session, buffer: Buffer, command: Command, operation: String,
    queryArgs: List[String], completed: CompletableFuture[Unit]): CommandQuery = {
    val messages = new QueryMessages
    val editor = new JEdit_Editor {
      override def session: Session = active
      override def current_node_snapshot(view: View): Option[Document.Snapshot] = stableSnapshot(buffer)
      override def current_command(view: View, snapshot: Document.Snapshot): Option[Command] = Some(command)
    }
    val query = new Query_Operation(editor, jEdit.getActiveView, operation,
      status => if (status == Query_Operation.Status.finished) completed.complete(()),
      output => messages.output = output)
    query.activate()
    try { query.apply_query(queryArgs); CommandQuery(active, query, messages) }
    catch {
      case NonFatal(e) => query.deactivate(); throw e
    }
  }
}

/** Pure helpers for grouping diagnostics by proof, with no dependence on the prover. */
private[jedit_mcp] object Proofs {
  /** For each command, given its keyword kind, in document order: the index of the top-level goal command
    * (`lemma`, `theorem` and so on) whose proof it belongs to, if any. A proof runs from its goal command to
    * the command that closes it, by counting goal and block openers against closers. A command that can only
    * occur at the top level (`definition`, `end`) also ends a proof that was left open. */
  def enclosing(kinds: Seq[Option[String]]): Vector[Option[Int]] = {
    var open: Option[Int] = None
    var depth = 0
    kinds.zipWithIndex.map { (kind, index) =>
      val name = kind.getOrElse("")
      if (Keyword.theory_goal(name)) {
        open = Some(index)
        depth = 1
        open
      }
      else if (Keyword.theory(name)) { open = None; depth = 0; None }
      else if (open.isEmpty) None
      else {
        val current = open
        if (Keyword.proof_open(name)) depth += 1
        else if (Keyword.proof_close(name)) depth -= 1
        else if (Keyword.qed_global(name)) depth = 0
        if (depth <= 0) { open = None; depth = 0 }
        current
      }
    }.toVector
  }

  /** A diagnostic of a command: the group is the index of the proof's goal command, or of the command itself
    * when it is not inside a proof. */
  case class Item(group: Int, error: Boolean)

  /** `listed` pairs the index of an item with its role (`primary` or `secondary`, for errors only). */
  case class Plan(failing: Option[Int], listed: List[(Int, Option[String])], total: Int, truncated: Boolean,
    laterErrors: Int)

  /** Choose what to list from the diagnostics of the selected commands, in document order. The failing group
    * is the group of the first error. Its errors are listed, the first as primary and the others as secondary,
    * and so are its warnings when `warnings` and `mode` is `all`. With no error, the warnings are listed under
    * the same condition. `summary` lists no warnings and allows one more diagnostic than `max`, the first
    * error. `total` counts what would be listed without `max`. */
  def plan(items: Seq[Item], mode: String, warnings: Boolean, summary: Boolean, max: Option[Int]): Plan = {
    val failing = items.find(_.error).map(_.group)
    val withWarnings = warnings && mode == "all" && !summary
    val candidates = if (mode == "none") Nil else items.zipWithIndex.filter { (item, _) =>
      if (item.error) failing.contains(item.group) else withWarnings && (failing.isEmpty || failing.contains(item.group))
    }.map(_._2).toList
    val first = items.indexWhere(_.error)
    val capped = max.map(limit => candidates.take(if (summary) limit + 1 else limit)).getOrElse(candidates)
    Plan(failing,
      capped.map(i => (i, if (!items(i).error) None else Some(if (i == first) "primary" else "secondary"))),
      candidates.size, capped.size < candidates.size,
      items.count(item => item.error && !failing.contains(item.group)))
  }
}
