package jedit_mcp

/** Pure helpers for `since_revision`: which diagnostics were already present, unchanged, at an earlier
  * revision. Nothing here depends on the prover or on jEdit. */
private[jedit_mcp] object Incremental {
  /** What identifies a diagnostic across revisions. Offsets are no use, because an edit shifts them. A
    * diagnostic is the same if it has the same severity and message text and belongs to the same proof,
    * and the proof is identified by the source text of its top-level goal command (for a diagnostic
    * outside a proof, the source text of its own command). Editing the statement of a lemma therefore
    * makes all its diagnostics new, while editing its proof does not. */
  case class Key(error: Boolean, message: String, proof: String)

  /** How often each key occurs. */
  type Tally = Map[Key, Int]

  def tally(keys: Seq[Key]): Tally = keys.groupMapReduce(identity)(_ => 1)(_ + _)

  /** For each key, in document order, whether it matches a diagnostic of the baseline. Each baseline
    * diagnostic matches at most one key, so if a message occurs twice now and once in the baseline, the
    * first occurrence is unchanged and the second is new. */
  def unchanged(keys: Seq[Key], baseline: Tally): Vector[Boolean] = {
    val left = scala.collection.mutable.Map.from(baseline)
    keys.map { key =>
      val n = left.getOrElse(key, 0)
      if (n > 0) { left(key) = n - 1; true } else false
    }.toVector
  }

  /** The tallies of the most recent revisions, at most `limit`. Recording a revision again replaces its
    * tally and makes it the most recent. */
  final class History(limit: Int) {
    private var entries = Vector.empty[(String, Tally)]
    def record(revision: String, tally: Tally): Unit =
      entries = (entries.filterNot(_._1 == revision) :+ (revision -> tally)).takeRight(limit)
    def get(revision: String): Option[Tally] = entries.collectFirst { case (`revision`, t) => t }
    def size: Int = entries.size
  }
}
