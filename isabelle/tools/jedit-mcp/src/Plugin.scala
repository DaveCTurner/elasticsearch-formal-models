package jedit_mcp

import isabelle.*
import isabelle.jedit.{Document_Model, JEdit_Editor, JEdit_Lib, JEdit_Options, PIDE}
import org.gjt.sp.jedit.{Buffer, EBMessage, EBPlugin, View, jEdit}
import org.gjt.sp.jedit.buffer.{BufferAdapter, JEditBuffer}
import org.gjt.sp.jedit.msg.BufferUpdate
import org.gjt.sp.util.Log

import java.nio.file.Path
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
    "items" -> obj("type" -> "object", "properties" ->
      obj("start" -> offset, "end" -> offset, "text" -> string),
      "required" -> List("start", "end", "text"), "additionalProperties" -> false))

  private val tools = List(
    tool("list_theories", "List the open local .thy buffers in jEdit.", Nil),
    tool("open_theory", "Open or select a local theory in jEdit. If loading, call read_theory next.",
      List("path"), "path" -> path),
    tool("read_theory", "Read the live theory text and revision, including unsaved human edits.",
      List("path"), "path" -> path),
    tool("apply_edit", "Replace non-overlapping ranges in the given revision as one jEdit undo action.",
      List("path", "revision", "edits"), "path" -> path, "revision" -> string, "edits" -> edits),
    tool("check", "Report diagnostics and proof progress for a revision. Without offset, " +
      "mark the theory Required in jEdit and check the whole theory.",
      List("path", "revision"), "path" -> path, "revision" -> string, "offset" -> offset,
      "slow_ms" -> integer),
    tool("clear_required_theories", "Clear the Required flag on every loaded theory in jEdit, " +
      "including theories without open buffers. Return the theory paths whose flags were cleared.", Nil),
    tool("proof_state", "Show proof state before or after the command at offset for this revision.",
      List("path", "revision", "offset", "at"), "path" -> path, "revision" -> string,
      "offset" -> offset, "at" -> obj("type" -> "string", "enum" -> List("before", "after"))),
    tool("cancel", "Request cancellation of a running execution returned by check for this revision.",
      List("path", "revision", "execution"), "path" -> path, "revision" -> string, "execution" -> string),
    tool("save_theory", "Save the specified live revision to its original path through jEdit.",
      List("path", "revision"), "path" -> path, "revision" -> string))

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
    val listener: BufferAdapter = new BufferAdapter {
      override def contentInserted(buffer: JEditBuffer, line: Int, offset: Int,
        lines: Int, length: Int): Unit = changed()
      override def contentRemoved(buffer: JEditBuffer, line: Int, offset: Int,
        lines: Int, length: Int): Unit = changed()
      override def bufferLoaded(buffer: JEditBuffer): Unit = changed()
    }
    private def changed(): Unit = { revision = UUID.random_string() }
  }

  override def start(): Unit = {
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
    else GUI_Thread.now {
      name match {
        case "list_theories" =>
          result(obj("theories" -> jEdit.getBufferManager.getBuffers.asScala.toList
            .filter(buffer => localTheory(buffer.getPath) && !buffer.isClosed)
            .map(buffer => bufferInfo(buffer))))

        case "open_theory" =>
          val requested = getPath(arguments)
          val view = Option(jEdit.getActiveView).getOrElse(error("jEdit has no active view"))
          val buffer = Option(jEdit.openFile(view, requested))
            .getOrElse(error(s"Could not open $requested"))
          result(if (loading(buffer)) bufferInfo(buffer) else read(buffer))

        case "read_theory" =>
          val buffer = getBuffer(arguments)
          result(if (loading(buffer)) bufferInfo(buffer) else read(buffer))

        case "apply_edit" => withRevision(arguments)((buffer, _) => applyEdit(buffer, arguments))
        case "check" => withRevision(arguments)(check(_, _, arguments))

        case "clear_required_theories" =>
          val required = Document_Model.nodes_required().iterator.filter(_.is_theory).toList.sortBy(_.node)
          required.foreach(name => Document_Model.node_required(name, set = false))
          result(obj("cleared" -> required.map(_.node)))

        case "cancel" => withRevision(arguments)((buffer, _) => cancel(buffer, arguments))
        case "save_theory" => withRevision(arguments)((buffer, _) => save(buffer))
        case _ => error(s"Unknown tool $name")
      }
    }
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
      "revision" -> track(buffer).revision,
      "status" -> (if (loading(buffer)) "busy" else "ready"))

  private def read(buffer: Buffer): Obj =
    bufferInfo(buffer) + ("text" -> buffer.getText(0, buffer.getLength))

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

  private def applyEdit(buffer: Buffer, arguments: Obj): Obj = {
    require(buffer.isEditable, "Buffer is read-only")
    val text = buffer.getText(0, buffer.getLength)
    val replacements = argument(JSON.list(arguments, "edits", JSON.Object.unapply), "edits")
      .map { item =>
        val start = argument(JSON.int(item, "start"), "start")
        val end = argument(JSON.int(item, "end"), "end")
        require(start >= 0 && end >= start && end <= text.length, "Edit range is outside buffer")
        require(validBoundary(text, start) && validBoundary(text, end),
          "Edit range splits a UTF-16 surrogate pair")
        val inserted = argument(JSON.string(item, "text"), "text")
        require(!inserted.contains('\r'), "Use LF line endings in edits")
        Edit(start, end, inserted)
      }.sortBy(_.start)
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

  private def validBoundary(text: String, offset: Int): Boolean =
    offset == 0 || offset == text.length ||
      !Character.isSurrogatePair(text.charAt(offset - 1), text.charAt(offset))

  private def save(buffer: Buffer): Obj = {
    val view = Option(jEdit.getActiveView).getOrElse(error("jEdit has no active view"))
    val file = new java.io.File(buffer.getPath)
    val diskChanged =
      if (buffer.isNewFile) file.exists()
      else !file.isFile || file.lastModified() != buffer.getLastModified
    if (diskChanged) {
      result(bufferInfo(buffer) + ("status" -> "disk_conflict"), failed = true)
    }
    else if (!buffer.isDirty && !buffer.isNewFile)
      result(bufferInfo(buffer) + ("status" -> "saved"))
    else if (buffer.save(view, null, true))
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

  private def check(buffer: Buffer, entry: TrackedBuffer, arguments: Obj): Obj = {
    val offset = checkedOffset(buffer, arguments)
    val slowMillis = if (arguments.contains("slow_ms"))
      argument(JSON.int(arguments, "slow_ms"), "slow_ms") else 5000
    require(slowMillis >= 0, "slow_ms must be nonnegative")
    val base = bufferInfo(buffer)
    if (session().isEmpty || !JEdit_Options.continuous_checking())
      return result(base + ("status" -> "checking_unavailable"))

    if (offset.isEmpty) {
      Document_Model.get_model(buffer).foreach { model =>
        Document_Model.node_required(model.node_name, set = true)
      }
    }

    stableSnapshot(buffer) match {
      case None => result(base + ("status" -> "pending"))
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
        val diagnostics = selected.flatMap { step =>
          snapshot.command_results(step.command).iterator.map(_._2)
            .filter(elem => Protocol.is_error(elem) || Protocol.is_warning_or_legacy(elem))
            .map(elem => commandInfo(buffer, step) ++
              obj("severity" -> (if (Protocol.is_error(elem)) "error" else "warning"),
                "message" -> Protocol.message_text(elem, recode = Symbol.decode))).toList
        }
        val status =
          if (diagnostics.exists(_.get("severity").contains("error"))) "failed"
          else if (selected.exists(_.status.is_canceled)) "canceled"
          else if (selected.exists(_.status.is_failed)) "failed"
          else if (selected.isEmpty && offset.nonEmpty) "unavailable"
          else if (selected.nonEmpty && selected.forall(_.status.is_finished)) "checked"
          else if (running.nonEmpty) "running"
          else "pending"
        result(base ++ obj("status" -> status, "diagnostics" -> diagnostics, "running" -> running,
          "commands" -> selected.size, "finished" -> selected.count(_.status.is_finished)))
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

  private def proofState(arguments: Obj): Obj = {
    val completed = new CompletableFuture[Unit]()
    val prepared = GUI_Thread.now {
      revisionBuffer(arguments).flatMap { (buffer, _) =>
        val offset = argument(checkedOffset(buffer, arguments), "offset")
        val boundary = argument(JSON.string(arguments, "at"), "at")
        require(Set("before", "after")(boundary), "at must be before or after")
        val choice = for {
          _ <- session()
          snapshot <- stableSnapshot(buffer)
          at <- snapshot.current_command(snapshot.node_name, offset)
          command <- if (boundary == "after") Some(at)
            else snapshot.node.commands.iterator.takeWhile(_ != at).filter(_.is_proper).toList.lastOption
        } yield (snapshot, command)
        choice match {
          case Some((snapshot, command)) if snapshot.state.command_status(snapshot.version, command).is_finished =>
            Right(startStateQuery(buffer, command, completed))
          case Some((snapshot, command)) =>
            val status = snapshot.state.command_status(snapshot.version, command)
            Left(result(bufferInfo(buffer) + ("status" ->
              (if (status.is_failed || status.is_canceled) "unavailable" else "pending"))))
          case None => Left(result(bufferInfo(buffer) + ("status" ->
            (if (stableSnapshot(buffer).isDefined) "unavailable" else "pending"))))
        }
      }
    }

    prepared match {
      case Right(StateQuery(query, messages)) =>
        try {
          val done = try { completed.get(3, TimeUnit.SECONDS); true }
            catch { case _: TimeoutException => false }
          GUI_Thread.now {
            withRevision(arguments) { (buffer, _) =>
              result(bufferInfo(buffer) ++
                (if (!done) obj("status" -> "pending")
                 else if (messages.text.isEmpty) obj("status" -> "unavailable")
                 else obj("status" -> "ready", "state" -> messages.text.mkString("\n"))))
            }
          }
        } finally GUI_Thread.now {
          query.deactivate()
          if (PIDE.get_plugin.isDefined) PIDE.editor.invoke()
        }
      case Left(reply) => reply
    }
  }

  private final class StateMessages {
    var text: List[String] = Nil
  }

  private case class StateQuery(query: Query_Operation, messages: StateMessages)

  private def startStateQuery(buffer: Buffer, command: Command,
    completed: CompletableFuture[Unit]): StateQuery = {
    val messages = new StateMessages
    val editor = new JEdit_Editor {
      override def current_node_snapshot(view: View): Option[Document.Snapshot] = stableSnapshot(buffer)
      override def current_command(view: View, snapshot: Document.Snapshot): Option[Command] = Some(command)
    }
    val query = new Query_Operation(editor, jEdit.getActiveView, "print_state",
      status => if (status == Query_Operation.Status.finished) completed.complete(()),
      output => messages.text = output.messages.filter(Protocol.is_state)
        .map(elem => Protocol.message_text(elem, recode = Symbol.decode)))
    query.activate()
    try { query.apply_query(Nil); StateQuery(query, messages) }
    catch {
      case NonFatal(e) => query.deactivate(); throw e
    }
  }
}
