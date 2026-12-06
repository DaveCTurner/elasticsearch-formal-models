package jedit_mcp

import java.nio.file.Path

/** Pure helpers for the bulk mode of `check`: resolving the theory list, deciding which theories to skip,
  * the stop rules, and building the rows and the summary. Nothing here depends on the prover or on jEdit,
  * and replies are plain maps, so that they can be tested on their own. */
private[jedit_mcp] object Bulk {
  /** A path in one form, so that import names and requested paths can be compared. */
  def canonical(path: String): String =
    try Path.of(path).toRealPath().toString
    catch { case _: Exception => Path.of(path).toAbsolutePath.normalize().toString }

  /** The requested paths in order, each once (by canonical form). */
  def distinct(paths: List[String]): List[String] = {
    val seen = scala.collection.mutable.Set.empty[String]
    paths.filter(path => seen.add(canonical(path)))
  }

  /** The files a `theories` entry of a `ROOT` file can mean, most likely first: relative to the session
    * directory, then relative to each of its `directories`. `dir` is the session directory. */
  def candidates(dir: String, name: String, directories: List[String]): List[String] =
    (dir :: directories.map(Path.of(dir).resolve(_).toString)).map { base =>
      Path.of(base).resolve(name + ".thy").normalize().toString
    }.distinct

  /** The theory files of the entries of a `ROOT` file, in order and without repeats. An entry is the session
    * directory, its `directories` and the names in its `theories` lists. Each element of the result is a
    * path, or the name of a theory for which no candidate file exists, as `Left`. */
  def resolveRoot(entries: List[(String, List[String], List[String])],
    exists: String => Boolean): List[Either[String, String]] = {
    val all = for ((dir, directories, names) <- entries; name <- names)
      yield candidates(dir, name, directories).find(exists).toRight(name)
    val seen = scala.collection.mutable.Set.empty[Either[String, String]]
    all.filter(seen.add)
  }

  /** What stops the rest of a bulk call. */
  val Failure = "failed"
  val SlowStep = "slow"
  val Timeout = "timeout"

  /** A theory that is not `checked` (failed, canceled, unavailable, skipped, still running) holds back every
    * theory that imports it. Returns the first import (in header order) that does. `outcomes` maps the
    * canonical path of each theory already dealt with to its row status. Imports that are not in the list
    * (library theories) are no reason to skip. */
  def blockedBy(imports: List[String], outcomes: Map[String, String]): Option[String] =
    imports.map(canonical).find(path => outcomes.get(path).exists(_ != "checked"))

  /** The row status for the end of the wait on one theory. `reason` is the reason of `check`
    * (`failed`, `slow`, `timeout` or a final status) and `status` its status. */
  def rowStatus(reason: String, status: String, errors: Int): String =
    if (reason == "slow" || reason == "timeout") "running"
    else if (reason == "failed" || errors > 0 || status == "failed") "failed"
    else if (reason == "checked") "checked"
    else if (reason == "canceled") "canceled"
    else "unavailable"

  /** Whether the stop rules end the call after a theory ended with this row status. */
  def stopAfter(status: String, onFailure: String, onSlow: String, reasonOfWait: String): Option[String] =
    if (status == "running") Some(if (reasonOfWait == "slow") SlowStep else Timeout)
    else if (status == "failed" && onFailure == "stop") Some(Failure)
    else None

  /** Whether the wait on a theory is over, given the reason `check` gives for the current look. After a
    * failure with `on_failure: continue`, the wait goes on until every step has ended, so that the theory is
    * complete before the next starts, unless the time is up. */
  def waitOver(reason: Option[String], onFailure: String, unterminated: Int, expired: Boolean): Boolean =
    reason match {
      case None => false
      case Some("failed") => onFailure == "stop" || unterminated == 0 || expired
      case Some(_) => true
    }

  /** A step that ran longer than the slow threshold. */
  case class Slow(command: String, start: Int, end: Int, line: Int, ms: Long, execution: String)

  def slowOf(item: Any): Option[Slow] = item match {
    case m: Map[?, ?] =>
      def number(key: String): Long = m.asInstanceOf[Map[String, Any]].get(key) match {
        case Some(n: Number) => n.longValue
        case _ => 0L
      }
      val fields = m.asInstanceOf[Map[String, Any]]
      Some(Slow(fields.get("command").map(_.toString).getOrElse(""), number("start").toInt, number("end").toInt,
        number("line").toInt, number("running_ms"), fields.get("execution").map(_.toString).orNull))
    case _ => None
  }

  /** Remembers the longest time seen for each slow step, so that steps that have finished are still
    * reported. A step is identified by its execution. */
  final class SlowSteps {
    private val seen = scala.collection.mutable.LinkedHashMap.empty[String, Slow]
    def observe(items: List[Slow]): Unit =
      items.foreach(item => seen.get(item.execution) match {
        case Some(old) if old.ms >= item.ms =>
        case _ => seen(item.execution) = item
      })
    /** In document order. The execution is given only for steps in `running`, the ones that can be canceled. */
    def result(running: Set[String]): List[Map[String, Any]] =
      seen.values.toList.sortBy(_.start).map { item =>
        val base = Map("command" -> item.command, "start" -> item.start, "end" -> item.end,
          "line" -> item.line, "duration_ms" -> item.ms)
        if (running(item.execution)) base + ("execution" -> item.execution) else base
      }
  }

  /** The part of a `first_error` of `check` that a row keeps: the message, the command and its range. */
  def firstError(error: Any): Option[Map[String, Any]] = error match {
    case m: Map[?, ?] =>
      val fields = m.asInstanceOf[Map[String, Any]]
      Some(fields.view.filterKeys(Set("message", "command", "start", "end", "line")).toMap)
    case _ => None
  }

  case class Row(path: String, status: String, revision: Option[String] = None, reason: Option[String] = None,
    dependency: Option[String] = None, errors: Int = 0, warnings: Int = 0, firstError: Option[Map[String, Any]] = None,
    slow: List[Map[String, Any]] = Nil, elapsedMs: Option[Long] = None) {
    def toMap: Map[String, Any] = {
      val measured = status == "checked" || status == "failed" || status == "running"
      Map("path" -> path, "status" -> status) ++
        revision.map("revision" -> _) ++ reason.map("reason" -> _) ++ dependency.map("dependency" -> _) ++
        (if (measured) Map("errors" -> errors, "warnings" -> warnings) else Map.empty) ++
        firstError.map("first_error" -> _) ++ (if (slow.nonEmpty) Map("slow" -> slow) else Map.empty) ++
        elapsedMs.map("elapsed_ms" -> _)
    }
  }

  def skipped(path: String, reason: String, dependency: Option[String] = None): Row =
    Row(path, "skipped", reason = Some(reason), dependency = dependency)

  /** Rows for the theories that were not reached. */
  def skippedRest(paths: List[String], stop: String): List[Row] =
    paths.map(skipped(_, if (stop == Timeout) "timeout" else "stopped"))

  /** The summary of a call: `status` is `checked` if every theory is, `incomplete` if a theory is still
    * running or the rest was left out because of that, and `failed` otherwise. `reason` is `complete`, or
    * what stopped the call. */
  def summary(rows: List[Row], stop: Option[String]): Map[String, Any] = {
    val counts = rows.groupBy(_.status).view.mapValues(_.size).toMap
    val status =
      if (rows.forall(_.status == "checked")) "checked"
      else if (rows.exists(_.status == "running")) "incomplete"
      else if (stop.contains(Timeout)) "incomplete"
      else "failed"
    Map("status" -> status, "reason" -> stop.getOrElse("complete"), "counts" -> counts)
  }

  /** Whether `clear_required_after` takes effect: not while a theory is still running. */
  def clearsRequired(requested: Boolean, rows: List[Row]): Boolean =
    requested && !rows.exists(_.status == "running")
}
