theory Identifiers
  imports Main
begin

section \<open>Shared identifiers and scalars\<close>

text \<open>
  Common types for the document-write model. Components import this theory and
  must not redefine these types (CONVENTIONS §2.5). Names follow the Java where
  practical (\<open>SequenceNumbers\<close>, \<open>primaryTerm\<close>, document id, allocation id).
\<close>

subsection \<open>Opaque identifiers\<close>

typedecl document_id
typedecl allocation_id
typedecl index_uuid

type_synonym shard_id = nat

subsection \<open>Sequence numbers and primary terms\<close>

text \<open>
  Java \<^verbatim>\<open>SequenceNumbers\<close>: \<open>UNASSIGNED_SEQ_NO = -2\<close>, \<open>NO_OPS_PERFORMED = -1\<close>,
  and non-negative assigned seqnos. We use \<open>int\<close> so sentinels fit.
\<close>

type_synonym seq_no = int

definition unassigned_seq_no :: seq_no where
  "unassigned_seq_no = -2"

definition no_ops_performed :: seq_no where
  "no_ops_performed = -1"

definition is_assigned_seq_no :: "seq_no \<Rightarrow> bool" where
  "is_assigned_seq_no seq_no \<longleftrightarrow> seq_no \<ge> 0"

type_synonym primary_term = nat

definition unassigned_primary_term :: primary_term where
  "unassigned_primary_term = 0"

subsection \<open>Translog location (abstract)\<close>

text \<open>
  Opaque ordered locations for refresh waiters and realtime get. Ordering is a
  parameter of later Translog theories; here only the carrier exists.
\<close>

typedecl translog_location

subsection \<open>Basic lemmas\<close>

lemma unassigned_seq_no_not_assigned: "\<not> is_assigned_seq_no unassigned_seq_no"
  by (simp add: is_assigned_seq_no_def unassigned_seq_no_def)

lemma no_ops_performed_not_assigned: "\<not> is_assigned_seq_no no_ops_performed"
  by (simp add: is_assigned_seq_no_def no_ops_performed_def)

lemma assigned_seq_no_ge_zero: "is_assigned_seq_no seq_no \<Longrightarrow> seq_no \<ge> 0"
  by (simp add: is_assigned_seq_no_def)

end
