theory Requirement
  imports Main
begin

section \<open>Requirements: identity, level, expected response, and selection\<close>

text \<open>
  A prose requirement of RFC 9112 (or of an RFC it references) is described by a record @{text requirement}. The identifiers are those of the rows of
  @{verbatim \<open>docs/REQUIREMENTS.md\<close>} (@{verbatim \<open>R<rfc>-<section>-<nn>\<close>}), so that a predicate in theory @{text Predicates} can be traced to the triage table and from there to the RFC.

  The record carries data only; the predicate that decides whether a request violates the requirement is attached in theory @{text Predicates}.
\<close>

subsection \<open>Level\<close>

text \<open>
  The BCP 14 level of the sentence (RFC 2119, RFC 8174), plus @{verbatim \<open>OUGHT\<close>} / @{verbatim \<open>OUGHT_NOT\<close>} for ``ought (not) to'' (counted as in ambiguity A-16) and @{verbatim \<open>RECOMMENDED\<close>}.
  @{verbatim \<open>MAY\<close>} is a permission, not an obligation; MAY rows describe a *reject* option that a server may choose (for instance ``a server MAY reject a request that contains both Content-Length and Transfer-Encoding'').
\<close>

datatype level = MUST | MUST_NOT | SHOULD | SHOULD_NOT | RECOMMENDED | OUGHT | OUGHT_NOT | MAY

subsection \<open>Where the instruction to close the connection comes from\<close>

text \<open>
  Ambiguity A-12 of @{verbatim \<open>docs/REQUIREMENTS.md\<close>}: RFC 9112 \<section>2.2 (R9112-2.2-10) and \<section>6.3 (R9112-6.3-04, R9112-6.3-06) say ``400 and close the connection''. For the other rejections the RFC gives a status
  (or none) but does not say to close; applying ``close'' to them is a modelling extension of R9112-2.2-10 (the framing of a message that was invalid is unreliable).
  @{text Close_RFC}: the quoted RFC text itself says to close; @{text Close_extension}: closing is a modelling extension; @{text Close_none}: no closing is expected for this requirement.
\<close>

datatype close_origin = Close_RFC | Close_extension | Close_none

subsection \<open>The record\<close>

text \<open>
  @{text rq_id}: the row identifier; @{text rq_rfc}: the RFC the sentence is in (for instance @{verbatim \<open>RFC 9112\<close>}); @{text rq_section}: the section number there;
  @{text rq_level}: the level; @{text rq_quote}: the sentence, verbatim (several adjacent sentences of one row are given as the row gives them; @{verbatim \<open>[...]\<close>} marks an omission);
  @{text rq_status}: the status code expected for a request violating the requirement, either stated by the RFC or the modelling choice of ambiguity A-11 (400); @{text rq_close}: see above;
  @{text rq_ambiguities}: the ambiguities of @{verbatim \<open>docs/REQUIREMENTS.md\<close>} (@{verbatim \<open>A-1\<close>} to @{verbatim \<open>A-19\<close>}) that bear on the requirement.
\<close>

record requirement =
  rq_id :: string
  rq_rfc :: string
  rq_section :: string
  rq_level :: level
  rq_quote :: string
  rq_status :: nat
  rq_close :: close_origin
  rq_ambiguities :: \<open>string list\<close>

subsection \<open>Selection of the enabled requirements\<close>

text \<open>
  A selection is a predicate on requirements, so it can look at the id (a given set of rows) or the level.
  The default enables every requirement that is an obligation or a recommendation on the server in the BCP 14 sense, i.e.\ MUST, MUST NOT, SHOULD and SHOULD NOT
  (README, design decision 7); MAY, ``ought'' and RECOMMENDED rows are off unless selected.
\<close>

type_synonym selection = \<open>requirement \<Rightarrow> bool\<close>

definition enabled_default :: selection where
  \<open>enabled_default r \<longleftrightarrow> rq_level r \<in> {MUST, MUST_NOT, SHOULD, SHOULD_NOT}\<close>

definition enabled_all :: selection where
  \<open>enabled_all r \<longleftrightarrow> True\<close>

definition enabled_levels :: \<open>level set \<Rightarrow> selection\<close> where
  \<open>enabled_levels levels r \<longleftrightarrow> rq_level r \<in> levels\<close>

definition enabled_ids :: \<open>string set \<Rightarrow> selection\<close> where
  \<open>enabled_ids ids r \<longleftrightarrow> rq_id r \<in> ids\<close>

definition enabled_except :: \<open>selection \<Rightarrow> string set \<Rightarrow> selection\<close> where
  \<open>enabled_except sel ids r \<longleftrightarrow> sel r \<and> rq_id r \<notin> ids\<close>

definition enabled_plus :: \<open>selection \<Rightarrow> string set \<Rightarrow> selection\<close> where
  \<open>enabled_plus sel ids r \<longleftrightarrow> sel r \<or> rq_id r \<in> ids\<close>

definition requirement_template :: requirement where
  \<open>requirement_template =
    \<lparr> rq_id = '''', rq_rfc = ''RFC 9112'', rq_section = '''', rq_level = MUST, rq_quote = '''',
      rq_status = 400, rq_close = Close_extension, rq_ambiguities = [] \<rparr>\<close>

lemma enabled_default_examples:
  \<open>enabled_default (requirement_template\<lparr> rq_level := SHOULD_NOT \<rparr>)\<close>
  \<open>\<not> enabled_default (requirement_template\<lparr> rq_level := MAY \<rparr>)\<close>
  \<open>enabled_ids {''R9112-3.2-06''} (requirement_template\<lparr> rq_id := ''R9112-3.2-06'', rq_level := MAY \<rparr>)\<close>
  by (simp_all add: enabled_default_def enabled_ids_def requirement_template_def)

end
