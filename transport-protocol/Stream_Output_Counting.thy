theory Stream_Output_Counting
  imports Stream_Output
begin

section \<open>CountingStreamOutput\<close>

text \<open>
  \<open>CountingStreamOutput\<close> does not keep the bytes, only how many were written. Every operation it
  overrides adds a count to \<open>position\<close> computed arithmetically, without encoding anything. For it to be
  compatible with the others, that count has to be the length of the specification's bytes, so that
  \<open>position()\<close> after a sequence of writes is what a \<open>BytesStreamOutput\<close> would report.

  The pure function \<open>counting_delta\<close> is the amount each override adds to \<open>position\<close>.
\<close>

definition count_extra :: "char16 \<Rightarrow> nat" where
  "count_extra char = (if 0x7F < char then (if 0x7FF < char then 2 else 1) else 0)"

definition counting_string :: "java_string \<Rightarrow> nat" where
  "counting_string str =
    (38 - number_of_leading_zeros (of_nat (length str) OR (1 :: int32))) div 7
      + length str + sum_list (map count_extra str)"

fun counting_delta :: "write_op \<Rightarrow> nat" where
  "counting_delta (Write_Byte _) = 1"
| "counting_delta (Write_Bytes bytes) = length bytes"
| "counting_delta (Write_Short _) = 2"
| "counting_delta (Write_Int _) = 4"
| "counting_delta (Write_Int_LE _) = 4"
| "counting_delta (Write_Long _) = 8"
| "counting_delta (Write_Long_LE _) = 8"
| "counting_delta (Write_VInt value) = (38 - number_of_leading_zeros (value OR 1)) div 7"
| "counting_delta (Write_VLong value) = (70 - number_of_leading_zeros (value OR 1)) div 7"
| "counting_delta (Write_ZLong value) = (70 - number_of_leading_zeros (zigzag_encode value OR 1)) div 7"
| "counting_delta (Write_String str) = counting_string str"
| "counting_delta (Write_Optional_String None) = 1"
| "counting_delta (Write_Optional_String (Some str)) = 1 + counting_string str"
| "counting_delta (Write_Generic_String str) = 1 + counting_string str"

lemma length_concat_char_utf8:
  "length (concat (map char_utf8 str)) = length str + sum_list (map count_extra str)"
  by (induction str) (auto simp: length_char_utf8 count_extra_def)

lemma counting_string_length: "counting_string str = length (string_bytes str)"
  by (simp add: counting_string_def string_bytes_def counting_vint length_concat_char_utf8)

theorem counting_delta_is_length: "counting_delta op = length (spec_bytes op)"
proof (cases op)
  case (Write_Optional_String str)
  then show ?thesis
    by (cases str) (simp_all add: counting_string_length)
qed (simp_all add: counting_vint counting_vlong counting_string_length zlong_bytes_def
    vlong_bytes_def)

end
