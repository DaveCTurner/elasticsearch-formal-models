theory Stream_Arrays
  imports Stream_Roundtrip Stream_Output_Buffers Stream_Output_Counting
begin

unbundle bit_operations_syntax

section \<open>Arrays\<close>

text \<open>
  An array is written as its length, as a vInt, followed by each element. The elements are written
  with \<open>writeInt\<close> (\<open>writeIntArray\<close>), \<open>writeVInt\<close> (\<open>writeVIntArray\<close>), \<open>writeLong\<close>, \<open>writeVLong\<close>,
  \<open>writeFloat\<close> and \<open>writeDouble\<close>. Elements are 32 or 64 bit words; floats and doubles are given by
  their raw bits.
\<close>

subsection \<open>Floats and doubles\<close>

text \<open>
  \<open>writeFloat\<close> writes \<open>Float.floatToIntBits\<close>, and \<open>writeDouble\<close> \<open>Double.doubleToLongBits\<close>, not the \<open>Raw\<close>
  variants, so every NaN is written as the canonical NaN. A NaN with another payload therefore comes
  back as the canonical one. All other elements are written exactly.
\<close>

definition canonical_float :: "int32 \<Rightarrow> int32" where
  "canonical_float bits =
    (if drop_bit 23 bits AND 0xFF = 0xFF \<and> bits AND 0x7FFFFF \<noteq> 0 then 0x7FC00000 else bits)"

definition canonical_double :: "int64 \<Rightarrow> int64" where
  "canonical_double bits =
    (if drop_bit 52 bits AND 0x7FF = 0x7FF \<and> bits AND 0xFFFFFFFFFFFFF \<noteq> 0 then 0x7FF8000000000000
     else bits)"

subsection \<open>The specification\<close>

datatype (plugins del: size) array_op =
    Int_Array "int32 list"
  | VInt_Array "int32 list"
  | Long_Array "int64 list"
  | VLong_Array "int64 list"
  | Float_Array "int32 list"
  | Double_Array "int64 list"

fun valid_array_op :: "array_op \<Rightarrow> bool" where
  "valid_array_op (VLong_Array elements) = (\<forall>value \<in> set elements. \<not> bit value 63)"
| "valid_array_op _ = True"

definition array_length_bytes :: "'a list \<Rightarrow> byte list" where
  "array_length_bytes elements = vint_bytes (of_nat (length elements))"

fun array_spec :: "array_op \<Rightarrow> byte list" where
  "array_spec (Int_Array elements) = array_length_bytes elements @ concat (map int_be elements)"
| "array_spec (VInt_Array elements) = array_length_bytes elements @ concat (map vint_bytes elements)"
| "array_spec (Long_Array elements) = array_length_bytes elements @ concat (map long_be elements)"
| "array_spec (VLong_Array elements) = array_length_bytes elements @ concat (map vlong_bytes elements)"
| "array_spec (Float_Array elements) =
    array_length_bytes elements @ concat (map (\<lambda>bits. int_be (canonical_float bits)) elements)"
| "array_spec (Double_Array elements) =
    array_length_bytes elements @ concat (map (\<lambda>bits. long_be (canonical_double bits)) elements)"

subsection \<open>CountingStreamOutput\<close>

text \<open>
  \<open>CountingStreamOutput\<close> overrides the int, long, float and double arrays to add the length's vInt size
  and then the element count times the element size. The vInt and vLong arrays are not overridden, so
  they count each element as \<open>writeVInt\<close> or \<open>writeVLong\<close> does.
\<close>

fun counting_array_delta :: "array_op \<Rightarrow> nat" where
  "counting_array_delta (Int_Array elements) =
    counting_delta (Write_VInt (of_nat (length elements))) + 4 * length elements"
| "counting_array_delta (VInt_Array elements) =
    counting_delta (Write_VInt (of_nat (length elements)))
      + sum_list (map (\<lambda>value. counting_delta (Write_VInt value)) elements)"
| "counting_array_delta (Long_Array elements) =
    counting_delta (Write_VInt (of_nat (length elements))) + 8 * length elements"
| "counting_array_delta (VLong_Array elements) =
    counting_delta (Write_VInt (of_nat (length elements)))
      + sum_list (map (\<lambda>value. counting_delta (Write_VLong value)) elements)"
| "counting_array_delta (Float_Array elements) =
    counting_delta (Write_VInt (of_nat (length elements))) + 4 * length elements"
| "counting_array_delta (Double_Array elements) =
    counting_delta (Write_VInt (of_nat (length elements))) + 8 * length elements"

lemma length_concat_map_const:
  assumes "\<forall>value. length (encode value) = width"
  shows "length (concat (map encode elements)) = width * length elements"
  using assms by (induction elements) simp_all

lemma concat_map_take_drop:
  "concat (map encode (take count elements)) @ concat (map encode (drop count elements))
    = concat (map encode elements)"
  by (simp flip: concat_append map_append)

lemma length_concat_map_sum:
  "length (concat (map encode elements)) = sum_list (map (\<lambda>value. length (encode value)) elements)"
  by (induction elements) simp_all

lemma counting_vint_length:
  "counting_delta (Write_VInt (of_nat (length elements))) = length (array_length_bytes elements)"
  using counting_delta_is_length[of "Write_VInt (of_nat (length elements))"]
  by (simp only: spec_bytes.simps array_length_bytes_def)

lemma counting_vint_element: "counting_delta (Write_VInt value) = length (vint_bytes value)"
  using counting_delta_is_length[of "Write_VInt value"] by (simp only: spec_bytes.simps)

lemma counting_vlong_element: "counting_delta (Write_VLong value) = length (vlong_bytes value)"
  using counting_delta_is_length[of "Write_VLong value"] by (simp only: spec_bytes.simps)

theorem counting_array_delta_is_length:
  assumes "valid_array_op op"
  shows "counting_array_delta op = length (array_spec op)"
proof (cases op)
  case (Int_Array elements)
  have "length (concat (map int_be elements)) = 4 * length elements"
    by (rule length_concat_map_const) simp
  with Int_Array show ?thesis
    by (simp only: counting_array_delta.simps array_spec.simps length_append counting_vint_length)
next
  case (VInt_Array elements)
  have "sum_list (map (\<lambda>value. counting_delta (Write_VInt value)) elements)
      = length (concat (map vint_bytes elements))"
    by (simp only: counting_vint_element length_concat_map_sum)
  with VInt_Array show ?thesis
    by (simp only: counting_array_delta.simps array_spec.simps length_append counting_vint_length)
next
  case (Long_Array elements)
  have "length (concat (map long_be elements)) = 8 * length elements"
    by (rule length_concat_map_const) simp
  with Long_Array show ?thesis
    by (simp only: counting_array_delta.simps array_spec.simps length_append counting_vint_length)
next
  case (VLong_Array elements)
  have "sum_list (map (\<lambda>value. counting_delta (Write_VLong value)) elements)
      = length (concat (map vlong_bytes elements))"
    by (simp only: counting_vlong_element length_concat_map_sum)
  with VLong_Array show ?thesis
    by (simp only: counting_array_delta.simps array_spec.simps length_append counting_vint_length)
next
  case (Float_Array elements)
  have "length (concat (map (\<lambda>bits. int_be (canonical_float bits)) elements)) = 4 * length elements"
    by (rule length_concat_map_const) simp
  with Float_Array show ?thesis
    by (simp only: counting_array_delta.simps array_spec.simps length_append counting_vint_length)
next
  case (Double_Array elements)
  have "length (concat (map (\<lambda>bits. long_be (canonical_double bits)) elements)) = 8 * length elements"
    by (rule length_concat_map_const) simp
  with Double_Array show ?thesis
    by (simp only: counting_array_delta.simps array_spec.simps length_append counting_vint_length)
qed


subsection \<open>BufferedStreamOutput.writeVIntArray\<close>

text \<open>
  The fast path writes the whole array straight into the buffer if \<open>(length + 1) * 5\<close> bytes fit,
  which bounds the length's vInt and every element. That product is an \<open>int\<close>. Otherwise it writes the
  length and then each element, directly into the buffer if five bytes remain and with \<open>writeVInt\<close>
  if not.
\<close>

primrec slow_vints :: "nat \<Rightarrow> nat \<Rightarrow> int32 list \<Rightarrow> byte list option" where
  "slow_vints page room [] = Some []"
| "slow_vints page room (element # rest) =
    (if 5 \<le> room
     then (case fit_check room (vint_bytes element) of
             None \<Rightarrow> None
           | Some written \<Rightarrow>
               map_option ((@) written) (slow_vints page (room - length written) rest))
     else map_option ((@) (vint_bytes element))
            (slow_vints page (consume page room (length (vint_bytes element))) rest))"

lemma slow_vints: "slow_vints page room elements = Some (concat (map vint_bytes elements))"
proof (induction elements arbitrary: room)
  case Nil
  then show ?case
    by simp
next
  case (Cons element rest)
  have "length (vint_bytes element) \<le> 5"
    by (rule length_vint_bytes_le)
  with Cons show ?case
    by (auto simp: fit_check_def)
qed

definition buffered_vint_array_guard :: "nat \<Rightarrow> nat \<Rightarrow> bool" where
  "buffered_vint_array_guard count room = (sint ((of_nat count + 1) * 5 :: int32) \<le> int room)"

definition buffered_write_vint_array :: "nat \<Rightarrow> nat \<Rightarrow> int32 list \<Rightarrow> byte list option" where
  "buffered_write_vint_array page room elements =
    (if buffered_vint_array_guard (length elements) room
     then fit_check room (array_length_bytes elements @ concat (map vint_bytes elements))
     else map_option ((@) (array_length_bytes elements))
            (slow_vints page (consume page room (length (array_length_bytes elements))) elements))"

lemma vint_bytes_nonempty: "vint_bytes value \<noteq> []"
  unfolding vint_bytes_def by (subst vint_loop.simps) simp

lemma vlong_bytes_nonempty: "vlong_bytes value \<noteq> []"
  unfolding vlong_bytes_def by (subst vlong_loop.simps) simp

lemma length_concat_vint_bytes_le: "length (concat (map vint_bytes elements)) \<le> 5 * length elements"
proof (induction elements)
  case Nil
  then show ?case
    by simp
next
  case (Cons element rest)
  have "length (vint_bytes element) \<le> 5"
    by (rule length_vint_bytes_le)
  with Cons show ?case
    by simp
qed

lemma length_concat_vint_bytes_ge: "length elements \<le> length (concat (map vint_bytes elements))"
  by (induction elements) (auto simp: vint_bytes_def)

text \<open>
  For arrays too short for \<open>(length + 1) * 5\<close> to overflow an \<open>int\<close>, the fast path never writes beyond the
  room it checked, and the method writes the specification's bytes.
\<close>

lemma sint_guard_no_overflow:
  assumes "count < 429496729"
  shows "sint ((of_nat count + 1) * 5 :: int32) = int ((count + 1) * 5)"
proof -
  have equal: "(of_nat count + 1) * 5 = (of_int (int ((count + 1) * 5)) :: int32)"
    by simp
  have "sint (of_int (int ((count + 1) * 5)) :: int32) = int ((count + 1) * 5)"
    using assms
    by (simp only: sint_sbintrunc') (intro signed_take_bit_int_eq_self; simp)
  then show ?thesis
    by (subst equal)
qed

theorem buffered_write_vint_array_spec:
  assumes "length elements < 429496729"
  shows "buffered_write_vint_array page room elements = Some (array_spec (VInt_Array elements))"
proof -
  have guard: "buffered_vint_array_guard (length elements) room \<longleftrightarrow> (length elements + 1) * 5 \<le> room"
    unfolding buffered_vint_array_guard_def sint_guard_no_overflow[OF assms] by arith
  have "length (array_length_bytes elements) \<le> 5"
    by (simp add: array_length_bytes_def length_vint_bytes_le)
  moreover have "length (concat (map vint_bytes elements)) \<le> 5 * length elements"
    by (rule length_concat_vint_bytes_le)
  ultimately have total: "length (array_length_bytes elements @ concat (map vint_bytes elements))
      \<le> (length elements + 1) * 5"
    by simp
  show ?thesis
  proof (cases "(length elements + 1) * 5 \<le> room")
    case True
    with total show ?thesis
      unfolding buffered_write_vint_array_def guard fit_check_def by simp
  next
    case False
    then show ?thesis
      unfolding buffered_write_vint_array_def guard
      by (simp add: slow_vints)
  qed
qed

text \<open>
  But for 429496730 elements or more, \<open>(length + 1) * 5\<close> overflows to a negative number, the guard holds
  whatever the room, and the fast path writes at least that many bytes into a buffer with no room
  for them. Here the buffer has 1000 bytes left.
\<close>

theorem buffered_vint_array_guard_overflows:
  assumes "length elements = 429496730"
  shows "buffered_write_vint_array page 1000 elements = None"
proof -
  have guard: "buffered_vint_array_guard (length elements) 1000"
    using assms by (simp add: buffered_vint_array_guard_def)
  have "length elements \<le> length (concat (map vint_bytes elements))"
    by (rule length_concat_vint_bytes_ge)
  then have "\<not> length (array_length_bytes elements @ concat (map vint_bytes elements)) \<le> 1000"
    using assms by simp
  then show ?thesis
    using guard by (simp add: buffered_write_vint_array_def fit_check_def)
qed

subsection \<open>The same overflow in the string guards\<close>

text \<open>
  \<open>BufferedStreamOutput.writeString\<close> tests \<open>MAX_VINT_BYTES + charCount * MAX_CHAR_BYTES <= room\<close> in
  \<open>int\<close> arithmetic, and \<open>RecyclerBytesStreamOutput.writeString\<close> tests the same sum the other way round. For
  a string of 715827883 characters the sum overflows to a negative number.
\<close>

definition buffered_string_guard :: "nat \<Rightarrow> nat \<Rightarrow> bool" where
  "buffered_string_guard count room = (sint (5 + of_nat count * 3 :: int32) \<le> int room)"

definition buffered_write_string_int32 :: "nat \<Rightarrow> nat \<Rightarrow> java_string \<Rightarrow> byte list option" where
  "buffered_write_string_int32 page room str =
    (if buffered_string_guard (length str) room then fit_check room (string_bytes str)
     else slow_string page room str)"

theorem buffered_string_guard_overflows:
  assumes "length str = 715827883"
  shows "buffered_write_string_int32 page 1000 str = None"
proof -
  have guard: "buffered_string_guard (length str) 1000"
    using assms by (simp add: buffered_string_guard_def)
  have "length str \<le> length (concat (map char_utf8 str))"
    by (rule length_concat_char_utf8_ge)
  then have "\<not> length (string_bytes str) \<le> 1000"
    using assms by (simp add: string_bytes_def)
  then show ?thesis
    using guard by (simp add: buffered_write_string_int32_def fit_check_def)
qed


subsection \<open>RecyclerBytesStreamOutput.writeIntsLE and writeLongsLE\<close>

text \<open>
  These write as many elements as fit in the rest of the page straight into it, then one element the
  slow way if fewer than one fit, and repeat. \<open>width\<close> is 4 or 8. A write that fit is checked against
  the room, and the slow write may move to a new page.
\<close>

function bulk_fit :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> ('a \<Rightarrow> byte list) \<Rightarrow> 'a list \<Rightarrow> byte list option" where
  "bulk_fit width page room encode [] = Some []"
| "bulk_fit width page room encode (element # rest) =
    (let fit = min (Suc (length rest)) (room div width) in
      if fit = 0
      then map_option ((@) (encode element)) (bulk_fit width page (consume page room width) encode rest)
      else
        (case fit_check room (concat (map encode (take fit (element # rest)))) of
          None \<Rightarrow> None
        | Some written \<Rightarrow>
            map_option ((@) written)
              (bulk_fit width page (room - width * fit) encode (drop fit (element # rest)))))"
  by pat_completeness auto
termination
  by (relation "measure (\<lambda>(width, page, room, encode, elements). length elements)")
    (auto simp: Let_def)

lemma bulk_fit:
  assumes "\<And>element. length (encode element) = width" "0 < width"
  shows "bulk_fit width page room encode elements = Some (concat (map encode elements))"
proof (induction elements arbitrary: room rule: length_induct)
  case (1 elements)
  show ?case
  proof (cases elements)
    case Nil
    then show ?thesis
      by simp
  next
    case (Cons element rest)
    let ?fit = "min (Suc (length rest)) (room div width)"
    have all: "\<forall>element. length (encode element) = width"
      by (simp add: assms(1))
    show ?thesis
    proof (cases "?fit = 0")
      case True
      have "bulk_fit width page (consume page room width) encode rest
          = Some (concat (map encode rest))"
        using 1 Cons by simp
      with True Cons show ?thesis
        by (simp add: Let_def)
    next
      case False
      have fits: "width * ?fit \<le> room"
      proof -
        have "?fit \<le> room div width"
          by simp
        then have "width * ?fit \<le> width * (room div width)"
          by (rule mult_le_mono2)
        also have "\<dots> \<le> room"
          by (rule times_div_less_eq_dividend)
        finally show ?thesis .
      qed
      have written: "length (concat (map encode (take ?fit (element # rest)))) = width * ?fit"
      proof -
        have "length (concat (map encode (take ?fit (element # rest))))
            = width * length (take ?fit (element # rest))"
          using length_concat_map_const[OF all, where elements = "take ?fit (element # rest)"] by simp
        moreover have "length (take ?fit (element # rest)) = ?fit"
          by simp
        ultimately show ?thesis
          by simp
      qed
      have shorter: "length (drop ?fit (element # rest)) < length elements"
        using False Cons by simp
      have recursion: "bulk_fit width page (room - width * ?fit) encode (drop ?fit (element # rest))
          = Some (concat (map encode (drop ?fit (element # rest))))"
        using 1 shorter by blast
      have fit_ok: "fit_check room (concat (map encode (take ?fit (element # rest))))
          = Some (concat (map encode (take ?fit (element # rest))))"
        using fits written by (simp add: fit_check_def)
      have "bulk_fit width page room encode (element # rest)
          = map_option ((@) (concat (map encode (take ?fit (element # rest)))))
              (bulk_fit width page (room - width * ?fit) encode (drop ?fit (element # rest)))"
        using False fit_ok by (simp only: bulk_fit.simps(2) Let_def if_False option.case(2))
      also have "\<dots> = Some (concat (map encode (element # rest)))"
        using recursion concat_map_take_drop[of encode ?fit "element # rest"] by simp
      finally show ?thesis
        using Cons by simp
    qed
  qed
qed

definition recycler_write_ints_le :: "nat \<Rightarrow> nat \<Rightarrow> int32 list \<Rightarrow> byte list option" where
  "recycler_write_ints_le page room elements = bulk_fit 4 page room int_le elements"

definition recycler_write_longs_le :: "nat \<Rightarrow> nat \<Rightarrow> int64 list \<Rightarrow> byte list option" where
  "recycler_write_longs_le page room elements = bulk_fit 8 page room long_le elements"

theorem recycler_write_ints_le_spec:
  "recycler_write_ints_le page room elements = Some (concat (map int_le elements))"
  unfolding recycler_write_ints_le_def by (rule bulk_fit) simp_all

theorem recycler_write_longs_le_spec:
  "recycler_write_longs_le page room elements = Some (concat (map long_le elements))"
  unfolding recycler_write_longs_le_def by (rule bulk_fit) simp_all


subsection \<open>RecyclerBytesStreamOutput.repeatLastBytes\<close>

text \<open>
  \<open>repeatLastBytes(length, copies)\<close> appends \<open>copies\<close> more copies of the last \<open>length\<close> bytes already
  written. It copies by doubling: each round appends the first \<open>blocks * length\<close> bytes from the start
  of the block, where \<open>blocks\<close> is the smaller of the copies made so far (\<open>present\<close>) and the copies
  still to make. The source region is everything written since the block started, so it lies
  entirely before the destination. Here \<open>written\<close> is those bytes, starting with the block itself.
\<close>

function repeat_rounds :: "nat \<Rightarrow> byte list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> byte list" where
  "repeat_rounds block_length written present remaining =
    (if remaining = 0 \<or> present = 0 then []
     else
       (let blocks = min present remaining;
            appended = take (blocks * block_length) written
        in appended @ repeat_rounds block_length (written @ appended) (present + blocks) (remaining - blocks)))"
  by pat_completeness auto
termination
  by (relation "measure (\<lambda>(block_length, written, present, remaining). remaining)") (auto simp: Let_def)

lemma take_replicated_blocks:
  assumes "length block = block_length" "blocks \<le> present"
  shows "take (blocks * block_length) (concat (replicate present block)) = concat (replicate blocks block)"
proof -
  have "concat (replicate present block)
      = concat (replicate blocks block) @ concat (replicate (present - blocks) block)"
    using assms(2) by (metis concat_append le_add_diff_inverse replicate_add)
  moreover have "length (concat (replicate blocks block)) = blocks * block_length"
    using assms(1) by (induction blocks) simp_all
  ultimately show ?thesis
    by simp
qed

lemma repeat_rounds:
  assumes "length block = block_length" "1 \<le> present"
  shows "repeat_rounds block_length (concat (replicate present block)) present remaining
    = concat (replicate remaining block)"
  using assms
proof (induction remaining arbitrary: present rule: less_induct)
  case (less remaining)
  show ?case
  proof (cases "remaining = 0")
    case True
    then show ?thesis
      by simp
  next
    case False
    let ?blocks = "min present remaining"
    have blocks_pos: "0 < ?blocks"
      using False less.prems(2) by simp
    have appended: "take (?blocks * block_length) (concat (replicate present block))
        = concat (replicate ?blocks block)"
      by (rule take_replicated_blocks[OF less.prems(1)]) simp
    have extended: "concat (replicate present block) @ concat (replicate ?blocks block)
        = concat (replicate (present + ?blocks) block)"
      by (simp add: replicate_add)
    have rest: "repeat_rounds block_length (concat (replicate (present + ?blocks) block)) (present + ?blocks)
          (remaining - ?blocks) = concat (replicate (remaining - ?blocks) block)"
      using less.IH[of "remaining - ?blocks" "present + ?blocks"] False blocks_pos less.prems(1)
      by (simp del: repeat_rounds.simps)
    have unfolded: "repeat_rounds block_length (concat (replicate present block)) present remaining
        = take (?blocks * block_length) (concat (replicate present block))
          @ repeat_rounds block_length
              (concat (replicate present block) @ take (?blocks * block_length) (concat (replicate present block)))
              (present + ?blocks) (remaining - ?blocks)"
      using False less.prems(2)
      by (subst repeat_rounds.simps) (simp add: Let_def del: repeat_rounds.simps)
    have "?blocks \<le> remaining"
      by simp
    then have total: "concat (replicate ?blocks block) @ concat (replicate (remaining - ?blocks) block)
        = concat (replicate remaining block)"
      by (simp flip: concat_append replicate_add)
    show ?thesis
      unfolding unfolded appended extended
      using rest total by simp
  qed
qed

text \<open>
  So after \<open>repeatLastBytes\<close> the stream is what was there, then \<open>copies\<close> copies of its last
  \<open>length\<close> bytes.
\<close>

theorem repeat_last_bytes:
  assumes "block_length \<le> length previous" "0 < block_length"
  shows "previous @ repeat_rounds block_length (drop (length previous - block_length) previous) 1 copies
    = previous @ concat (replicate copies (drop (length previous - block_length) previous))"
proof -
  have "length (drop (length previous - block_length) previous) = block_length"
    using assms by simp
  then have "repeat_rounds block_length (concat (replicate 1 (drop (length previous - block_length) previous))) 1 copies
      = concat (replicate copies (drop (length previous - block_length) previous))"
    by (rule repeat_rounds) simp
  then show ?thesis
    by simp
qed


subsection \<open>Reading arrays back\<close>

text \<open>
  \<open>readIntArray\<close> and its relatives read the length with \<open>readArraySize\<close> and then that many elements,
  each with the matching reader. \<open>readArraySize\<close> rejects a length that is negative, over the largest
  array Java can hold, or more than the bytes left, which is no obstacle when every element takes at
  least one byte.
\<close>

primrec read_items :: "'a decoder \<Rightarrow> nat \<Rightarrow> 'a list decoder" where
  "read_items item 0 bytes = Some ([], bytes)"
| "read_items item (Suc count) bytes =
    (case item bytes of
      None \<Rightarrow> None
    | Some (element, rest) \<Rightarrow>
        (case read_items item count rest of
          None \<Rightarrow> None
        | Some (elements, rest') \<Rightarrow> Some (element # elements, rest')))"

lemma read_items_encoded:
  assumes "\<And>element rest. item (encode element @ rest) = Some (decoded element, rest)"
  shows "read_items item (length elements) (concat (map encode elements) @ after)
    = Some (map decoded elements, after)"
  using assms by (induction elements) simp_all

definition read_array :: "nat \<Rightarrow> 'a decoder \<Rightarrow> 'a list decoder" where
  "read_array max_length item bytes =
    (case base_read_vint bytes of
      None \<Rightarrow> None
    | Some (count, rest) \<Rightarrow>
        (if 2 ^ 31 \<le> unat count \<or> max_length < unat count \<or> length rest < unat count then None
         else read_items item (unat count) rest))"

lemma length_le_length_concat:
  assumes "\<forall>element. encode element \<noteq> []"
  shows "length elements \<le> length (concat (map encode elements))"
proof (induction elements)
  case Nil
  then show ?case
    by simp
next
  case (Cons element rest)
  have "Suc 0 \<le> length (encode element)"
    using assms by (cases "encode element") simp_all
  with Cons show ?case
    by simp
qed

lemma read_array_encoded:
  assumes "\<And>element rest. item (encode element @ rest) = Some (decoded element, rest)"
    and "\<And>element. encode element \<noteq> []"
    and "length elements \<le> max_length" "max_length < 2 ^ 31"
  shows "read_array max_length item (array_length_bytes elements @ concat (map encode elements) @ rest)
    = Some (map decoded elements, rest)"
proof -
  have small: "length elements < 2 ^ 32"
    using assms(3,4) by simp
  have count: "unat (of_nat (length elements) :: int32) = length elements"
    using small by (simp add: unat_of_nat take_bit_nat_eq_self_iff)
  have nonempty: "\<forall>element. encode element \<noteq> []"
    by (simp add: assms(2))
  have "length elements \<le> length (concat (map encode elements))"
    by (rule length_le_length_concat[OF nonempty])
  then have enough: "length elements \<le> length (concat (map encode elements) @ rest)"
    by simp
  show ?thesis
    using assms(3,4) count enough read_vint_roundtrip[of "of_nat (length elements)"
        "concat (map encode elements) @ rest"] read_items_encoded[OF assms(1), where elements = elements and after = rest]
    by (simp add: read_array_def array_length_bytes_def vint_bytes_def del: vint_loop.simps)
qed

text \<open>
  The decoder for each array, returning the array it read. A float or double array comes back with
  every NaN canonical, as above.
\<close>

fun canonicalize_array :: "array_op \<Rightarrow> array_op" where
  "canonicalize_array (Float_Array elements) = Float_Array (map canonical_float elements)"
| "canonicalize_array (Double_Array elements) = Double_Array (map canonical_double elements)"
| "canonicalize_array op = op"

fun read_array_like :: "nat \<Rightarrow> array_op \<Rightarrow> array_op decoder" where
  "read_array_like max_length (Int_Array _) bytes =
    map_option (\<lambda>(elements, rest). (Int_Array elements, rest)) (read_array max_length read_int bytes)"
| "read_array_like max_length (VInt_Array _) bytes =
    map_option (\<lambda>(elements, rest). (VInt_Array elements, rest))
      (read_array max_length base_read_vint bytes)"
| "read_array_like max_length (Long_Array _) bytes =
    map_option (\<lambda>(elements, rest). (Long_Array elements, rest)) (read_array max_length read_long bytes)"
| "read_array_like max_length (VLong_Array _) bytes =
    map_option (\<lambda>(elements, rest). (VLong_Array elements, rest)) (read_array max_length read_vlong bytes)"
| "read_array_like max_length (Float_Array _) bytes =
    map_option (\<lambda>(elements, rest). (Float_Array elements, rest)) (read_array max_length read_int bytes)"
| "read_array_like max_length (Double_Array _) bytes =
    map_option (\<lambda>(elements, rest). (Double_Array elements, rest)) (read_array max_length read_long bytes)"

fun array_length :: "array_op \<Rightarrow> nat" where
  "array_length (Int_Array elements) = length elements"
| "array_length (VInt_Array elements) = length elements"
| "array_length (Long_Array elements) = length elements"
| "array_length (VLong_Array elements) = length elements"
| "array_length (Float_Array elements) = length elements"
| "array_length (Double_Array elements) = length elements"

lemma int_be_nonempty: "int_be value \<noteq> []"
  by (simp add: int_be_def)

lemma long_be_nonempty: "long_be value \<noteq> []"
  by (simp add: long_be_def)

theorem read_array_roundtrip:
  assumes "valid_array_op op" "array_length op \<le> max_length" "max_length < 2 ^ 31"
  shows "read_array_like max_length op (array_spec op @ rest) = Some (canonicalize_array op, rest)"
proof (cases op)
  case (Int_Array elements)
  then show ?thesis
    using assms read_array_encoded[of read_int int_be id elements max_length rest]
    by (simp add: read_int_roundtrip int_be_nonempty)
next
  case (VInt_Array elements)
  then show ?thesis
    using assms read_array_encoded[of base_read_vint vint_bytes id elements max_length rest]
    by (simp add: read_vint_roundtrip vint_bytes_nonempty)
next
  case (Long_Array elements)
  then show ?thesis
    using assms read_array_encoded[of read_long long_be id elements max_length rest]
    by (simp add: read_long_roundtrip long_be_nonempty)
next
  case (VLong_Array elements)
  then show ?thesis
    using assms read_array_encoded[of read_vlong vlong_bytes id elements max_length rest]
    by (simp add: read_vlong_roundtrip vlong_bytes_nonempty)
next
  case (Float_Array elements)
  then show ?thesis
    using assms
      read_array_encoded[of read_int "\<lambda>bits. int_be (canonical_float bits)" canonical_float elements
        max_length rest]
    by (simp add: read_int_roundtrip int_be_nonempty)
next
  case (Double_Array elements)
  then show ?thesis
    using assms
      read_array_encoded[of read_long "\<lambda>bits. long_be (canonical_double bits)" canonical_double elements
        max_length rest]
    by (simp add: read_long_roundtrip long_be_nonempty)
qed

text \<open>
  The only elements that change are NaNs whose bits are not already the canonical NaN.
\<close>

lemma canonical_float_unchanged:
  assumes "drop_bit 23 bits AND 0xFF \<noteq> 0xFF \<or> bits AND 0x7FFFFF = 0 \<or> bits = 0x7FC00000"
  shows "canonical_float bits = bits"
  using assms by (auto simp: canonical_float_def)

lemma canonical_double_unchanged:
  assumes "drop_bit 52 bits AND 0x7FF \<noteq> 0x7FF \<or> bits AND 0xFFFFFFFFFFFFF = 0 \<or> bits = 0x7FF8000000000000"
  shows "canonical_double bits = bits"
  using assms by (auto simp: canonical_double_def)

lemma nan_payload_lost: "canonical_float 0x7FC00001 \<noteq> 0x7FC00001"
  by (simp add: canonical_float_def)

end
