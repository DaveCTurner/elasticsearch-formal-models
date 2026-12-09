theory Message_Bag
  imports Identifiers
begin

section \<open>A3 message bag\<close>

text \<open>
  Assumption A3 (M37): replication / peer-recovery / resync messages may be
  delayed, reordered, duplicated, or dropped. The bag is a multiset of opaque
  messages; delivery removes one occurrence; drop removes without delivery;
  duplicate inserts another copy of an existing message.
\<close>

typedecl network_message

type_synonym message_bag = "network_message \<Rightarrow> nat"

definition message_bag_empty :: message_bag where
  "message_bag_empty = (\<lambda>_. 0)"

definition bag_count :: "message_bag \<Rightarrow> network_message \<Rightarrow> nat" where
  "bag_count bag m = bag m"

definition bag_insert :: "network_message \<Rightarrow> message_bag \<Rightarrow> message_bag" where
  "bag_insert m bag = bag(m := Suc (bag m))"

definition bag_remove_one :: "network_message \<Rightarrow> message_bag \<Rightarrow> message_bag" where
  "bag_remove_one m bag =
     (if bag m = 0 then bag else bag(m := bag m - 1))"

definition bag_has :: "message_bag \<Rightarrow> network_message \<Rightarrow> bool" where
  "bag_has bag m \<longleftrightarrow> bag m > 0"

definition send_message :: "network_message \<Rightarrow> message_bag \<Rightarrow> message_bag" where
  "send_message = bag_insert"

definition deliver_message :: "network_message \<Rightarrow> message_bag \<Rightarrow> message_bag" where
  "deliver_message m bag =
     (if bag_has bag m then bag_remove_one m bag else bag)"

definition drop_message :: "network_message \<Rightarrow> message_bag \<Rightarrow> message_bag" where
  "drop_message = deliver_message"

definition duplicate_message :: "network_message \<Rightarrow> message_bag \<Rightarrow> message_bag" where
  "duplicate_message m bag =
     (if bag_has bag m then bag_insert m bag else bag)"

lemma send_increases_count:
  "bag_count (send_message m bag) m = Suc (bag_count bag m)"
  by (simp add: send_message_def bag_insert_def bag_count_def)

lemma deliver_decreases_when_present:
  assumes "bag_has bag m"
  shows "bag_count (deliver_message m bag) m = bag_count bag m - 1"
  using assms by (simp add: deliver_message_def bag_remove_one_def bag_has_def bag_count_def)

lemma deliver_absent_noop:
  assumes "\<not> bag_has bag m"
  shows "deliver_message m bag = bag"
  using assms by (simp add: deliver_message_def)

lemma drop_equals_deliver:
  "drop_message m bag = deliver_message m bag"
  by (simp add: drop_message_def)

lemma duplicate_increases_when_present:
  assumes "bag_has bag m"
  shows "bag_count (duplicate_message m bag) m = Suc (bag_count bag m)"
  using assms
  by (simp add: duplicate_message_def bag_insert_def bag_count_def bag_has_def)

lemma reorder_freedom:
  "deliver_message m1 (deliver_message m2 bag) =
     deliver_message m2 (deliver_message m1 bag)"
  by (simp add: deliver_message_def bag_remove_one_def bag_has_def fun_eq_iff)

end
