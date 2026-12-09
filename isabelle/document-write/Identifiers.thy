theory Identifiers
  imports Main
begin

section ‹Shared identifiers and scalars›

text ‹
  Common types for the document-write model. Components import this theory and
  must not redefine these types (CONVENTIONS §2.5). Names follow the Java where
  practical (‹SequenceNumbers›, ‹primaryTerm›, document id, allocation id).
›

subsection ‹Opaque identifiers›

typedecl document_id
typedecl allocation_id
typedecl index_uuid

type_synonym shard_id = nat

subsection ‹Sequence numbers and primary terms›

text ‹
  Java ▩‹SequenceNumbers›: ‹UNASSIGNED_SEQ_NO = -2›, ‹NO_OPS_PERFORMED = -1›,
  and non-negative assigned seqnos. We use ‹int› so sentinels fit.
›

type_synonym seq_no = int

definition unassigned_seq_no :: seq_no where
  "unassigned_seq_no = -2"

definition no_ops_performed :: seq_no where
  "no_ops_performed = -1"

definition is_assigned_seq_no :: "seq_no ⇒ bool" where
  "is_assigned_seq_no seq_no ⟷ seq_no ≥ 0"

type_synonym primary_term = nat

definition unassigned_primary_term :: primary_term where
  "unassigned_primary_term = 0"

subsection ‹Translog location›

text ‹
  Java ▩‹Translog.Location›: generation, byte offset, size. Ordering is
  generation then offset (size ignored for ‹≤›); used by refresh waiters and
  realtime get.
›

datatype translog_location = Translog_location
  (tl_generation: nat)
  (tl_offset: nat)
  (tl_size: nat)

definition translog_location_le :: "translog_location ⇒ translog_location ⇒ bool"
  (infix "≤⇩t⇩l" 50)
  where
  "loc⇩1 ≤⇩t⇩l loc⇩2 ⟷
     tl_generation loc⇩1 < tl_generation loc⇩2
     ∨ (tl_generation loc⇩1 = tl_generation loc⇩2
        ∧ tl_offset loc⇩1 ≤ tl_offset loc⇩2)"

lemma translog_location_le_refl: "loc ≤⇩t⇩l loc"
  by (simp add: translog_location_le_def)

lemma translog_location_le_trans:
  assumes "loc⇩1 ≤⇩t⇩l loc⇩2" and "loc⇩2 ≤⇩t⇩l loc⇩3"
  shows "loc⇩1 ≤⇩t⇩l loc⇩3"
  using assms by (auto simp: translog_location_le_def)

lemma translog_location_le_total:
  "loc⇩1 ≤⇩t⇩l loc⇩2 ∨ loc⇩2 ≤⇩t⇩l loc⇩1"
  by (auto simp: translog_location_le_def)

subsection ‹Basic lemmas›

lemma unassigned_seq_no_not_assigned: "¬ is_assigned_seq_no unassigned_seq_no"
  by (simp add: is_assigned_seq_no_def unassigned_seq_no_def)

lemma no_ops_performed_not_assigned: "¬ is_assigned_seq_no no_ops_performed"
  by (simp add: is_assigned_seq_no_def no_ops_performed_def)

lemma assigned_seq_no_ge_zero: "is_assigned_seq_no seq_no ⟹ seq_no ≥ 0"
  by (simp add: is_assigned_seq_no_def)

end
