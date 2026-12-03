theory Stream_Roundtrip
  imports Stream_Input
begin

unbundle bit_operations_syntax

section \<open>Round trips for the fixed-width integers\<close>

text \<open>
  A decoder for each write operation, transcribed from \<open>StreamInput\<close> (or, for the little-endian
  writes, which \<open>StreamInput\<close> has no reader for, from \<open>ByteUtils.readIntLE\<close> and \<open>readLongLE\<close>), and a
  proof that it recovers the value and leaves exactly the bytes after it.
\<close>

lemma short_roundtrip: "short_of_bytes_be (ucast (drop_bit 8 value)) (ucast value) = value"
  unfolding short_of_bytes_be_def
proof (rule bit_word_eqI)
  fix n
  assume "n < LENGTH(16)"
  then have "n < 16"
    by simp
  then consider "n < 8" | "8 \<le> n" "n < 16"
    by linarith
  then show "bit (push_bit 8 (ucast (ucast (drop_bit 8 value) :: byte)) OR (ucast (ucast value :: byte) :: char16)) n
    = bit value n"
    by cases (auto simp: bit_simps bit_or_iff le_add_diff_inverse)
qed

lemma int_roundtrip:
  "int_of_bytes_be (ucast (drop_bit 24 value)) (ucast (drop_bit 16 value)) (ucast (drop_bit 8 value))
      (ucast value) = value"
  unfolding int_of_bytes_be_def
proof (rule bit_word_eqI)
  fix n
  assume "n < LENGTH(32)"
  then have "n < 32"
    by simp
  then consider "n < 8" | "8 \<le> n" "n < 16" | "16 \<le> n" "n < 24" | "24 \<le> n" "n < 32"
    by linarith
  then show "bit (push_bit 24 (ucast (ucast (drop_bit 24 value) :: byte))
      OR push_bit 16 (ucast (ucast (drop_bit 16 value) :: byte))
      OR push_bit 8 (ucast (ucast (drop_bit 8 value) :: byte)) OR ucast (ucast value :: byte) :: int32) n
    = bit value n"
    by cases (auto simp: bit_simps bit_or_iff le_add_diff_inverse)
qed


subsection \<open>Decoders and their round trips\<close>

definition read_short :: "char16 decoder" where
  "read_short bytes =
    (case bytes of
      b1 # b0 # rest \<Rightarrow> Some (short_of_bytes_be b1 b0, rest)
    | _ \<Rightarrow> None)"

definition read_int :: "int32 decoder" where
  "read_int bytes =
    (case bytes of
      b3 # b2 # b1 # b0 # rest \<Rightarrow> Some (int_of_bytes_be b3 b2 b1 b0, rest)
    | _ \<Rightarrow> None)"

text \<open>
  \<open>readLong\<close> is \<open>(((long) readInt()) << 32) | (readInt() & 0xFFFFFFFFL)\<close>: the first int sign-extended
  and shifted, the second zero-extended.
\<close>

definition read_long :: "int64 decoder" where
  "read_long bytes =
    (case read_int bytes of
      None \<Rightarrow> None
    | Some (high, rest) \<Rightarrow>
        (case read_int rest of
          None \<Rightarrow> None
        | Some (low, rest') \<Rightarrow> Some (push_bit 32 (scast high) OR ucast low, rest')))"

definition int_of_bytes_le :: "byte \<Rightarrow> byte \<Rightarrow> byte \<Rightarrow> byte \<Rightarrow> int32" where
  "int_of_bytes_le b0 b1 b2 b3 =
    ucast b0 OR push_bit 8 (ucast b1) OR push_bit 16 (ucast b2) OR push_bit 24 (ucast b3)"

definition read_int_le :: "int32 decoder" where
  "read_int_le bytes =
    (case bytes of
      b0 # b1 # b2 # b3 # rest \<Rightarrow> Some (int_of_bytes_le b0 b1 b2 b3, rest)
    | _ \<Rightarrow> None)"

definition read_long_le :: "int64 decoder" where
  "read_long_le bytes =
    (case read_int_le bytes of
      None \<Rightarrow> None
    | Some (low, rest) \<Rightarrow>
        (case read_int_le rest of
          None \<Rightarrow> None
        | Some (high, rest') \<Rightarrow> Some (ucast low OR push_bit 32 (scast high), rest')))"

theorem read_short_roundtrip: "read_short (short_be value @ rest) = Some (value, rest)"
  using short_roundtrip by (simp add: read_short_def short_be_def)

theorem read_int_roundtrip: "read_int (int_be value @ rest) = Some (value, rest)"
  using int_roundtrip by (simp add: read_int_def int_be_def)

lemma ucast_drop_bit_ucast:
  assumes "k \<le> 24"
  shows "(ucast (drop_bit k (ucast (drop_bit m value) :: int32)) :: byte) = ucast (drop_bit (k + m) value)"
proof (rule bit_word_eqI)
  fix n
  assume "n < LENGTH(8)"
  then have "n + k < 32"
    using assms by simp
  then show "bit (ucast (drop_bit k (ucast (drop_bit m value) :: int32)) :: byte) n
      = bit (ucast (drop_bit (k + m) value) :: byte) n"
    using \<open>n < LENGTH(8)\<close>
    by (simp add: bit_simps ac_simps)
qed

lemma long_be_halves:
  "long_be value = int_be (ucast (drop_bit 32 value)) @ int_be (ucast value)"
proof -
  have "\<And>k. k \<le> 24 \<Longrightarrow>
      (ucast (drop_bit k (ucast (drop_bit 32 value) :: int32)) :: byte) = ucast (drop_bit (k + 32) value)"
    by (rule ucast_drop_bit_ucast)
  moreover have "\<And>k. k \<le> 24 \<Longrightarrow>
      (ucast (drop_bit k (ucast value :: int32)) :: byte) = ucast (drop_bit k value)"
    using ucast_drop_bit_ucast[where m = 0] by simp
  moreover have "(ucast (ucast (drop_bit 32 value) :: int32) :: byte) = ucast (drop_bit 32 value)"
    using ucast_drop_bit_ucast[of 0 32 "value"] by simp
  moreover have "(ucast (ucast value :: int32) :: byte) = ucast value"
    using ucast_drop_bit_ucast[of 0 0 "value"] by simp
  ultimately show ?thesis
    by (simp add: long_be_def int_be_def)
qed

lemma long_recombine:
  "push_bit 32 (scast (ucast (drop_bit 32 value) :: int32)) OR (ucast (ucast value :: int32) :: int64) = value"
proof (rule bit_word_eqI)
  fix n
  assume "n < LENGTH(64)"
  then have "n < 64"
    by simp
  then consider "n < 32" | "32 \<le> n" "n < 64"
    by linarith
  then show "bit (push_bit 32 (scast (ucast (drop_bit 32 value) :: int32))
      OR (ucast (ucast value :: int32) :: int64)) n = bit value n"
    by cases (auto simp: bit_simps bit_or_iff le_add_diff_inverse)
qed

theorem read_long_roundtrip: "read_long (long_be value @ rest) = Some (value, rest)"
  using long_recombine
  by (simp add: read_long_def long_be_halves read_int_roundtrip)

theorem read_int_le_roundtrip: "read_int_le (int_le value @ rest) = Some (value, rest)"
proof -
  have "int_of_bytes_le (ucast value) (ucast (drop_bit 8 value)) (ucast (drop_bit 16 value))
      (ucast (drop_bit 24 value)) = value"
    using int_roundtrip[of "value"]
    by (simp add: int_of_bytes_be_def int_of_bytes_le_def ac_simps)
  then show ?thesis
    by (simp add: read_int_le_def int_le_def int_be_def)
qed

theorem read_long_le_roundtrip: "read_long_le (long_le value @ rest) = Some (value, rest)"
proof -
  have "long_le value = int_le (ucast value) @ int_le (ucast (drop_bit 32 value))"
    by (simp only: long_le_def long_be_halves rev_append int_le_def)
  then show ?thesis
    using long_recombine[of "value"]
    by (simp add: read_long_le_def read_int_le_roundtrip ac_simps)
qed


section \<open>Round trips for varints\<close>

subsection \<open>The bytes the loops write\<close>

lemma split_seven: "(x AND 0x7F) OR push_bit 7 (drop_bit 7 x) = (x :: 'a::len word)"
proof -
  have eq: "(0x7F :: 'a word) = mask 7"
    by (simp add: mask_eq_exp_minus_1)
  have "(x AND mask 7) OR (x AND NOT (mask 7)) = x"
    by (rule bit_word_eqI) (auto simp: bit_and_iff bit_or_iff bit_not_iff)
  then have "(x AND mask 7) OR push_bit 7 (drop_bit 7 x) = x"
    by (simp only: and_not_mask7)
  then show ?thesis
    by (subst eq)
qed

lemma bit_group_power:
  "bit ((x :: 'a::len word) AND mask 7 OR 2 ^ 7) n
    \<longleftrightarrow> (bit x n \<and> n < 7) \<or> (n = 7 \<and> 7 < LENGTH('a))"
  by (auto simp only: bit_or_iff bit_and_iff bit_mask_iff bit_exp_iff possible_bit_word
      dest: bit_imp_le_length)

lemma bit_group:
  "bit ((x :: 'a::len word) AND mask 7 OR 128) n
    \<longleftrightarrow> (bit x n \<and> n < 7) \<or> (n = 7 \<and> 7 < LENGTH('a))"
proof -
  have "(128 :: 'a word) = 2 ^ 7"
    by simp
  then show ?thesis
    using bit_group_power by simp
qed

lemma low_seven_group_aux:
  "low_seven (ucast ((x :: 'a::len word) AND mask 7 OR 2 ^ 7) :: byte) = x AND mask 7"
proof -
  have byte_mask: "(0x7F :: byte) = mask 7"
    by (simp add: mask_eq_exp_minus_1)
  show ?thesis
    unfolding low_seven_def byte_mask
    by (rule bit_word_eqI)
      (auto simp: bit_and_iff bit_mask_iff bit_ucast_iff bit_group dest: bit_imp_le_length)
qed

lemma low_seven_group:
  "low_seven (ucast ((x :: 'a::len word) AND 0x7F OR 0x80) :: byte) = x AND 0x7F"
proof -
  have mask_word: "(0x7F :: 'a word) = mask 7"
    by (simp add: mask_eq_exp_minus_1)
  have power_word: "(0x80 :: 'a word) = 2 ^ 7"
    by simp
  show ?thesis
    by (simp only: mask_word power_word) (rule low_seven_group_aux)
qed

lemma group_continues_aux:
  assumes "7 < LENGTH('a)"
  shows "continues (ucast ((x :: 'a::len word) AND mask 7 OR 2 ^ 7) :: byte)"
proof -
  have "bit ((ucast (x AND mask 7 OR 2 ^ 7) :: byte) AND 0x80) 7"
  proof -
    have "bit (0x80 :: byte) 7"
      by eval
    moreover have "bit (ucast (x AND mask 7 OR 2 ^ 7) :: byte) 7"
      using assms by (simp add: bit_ucast_iff bit_group)
    ultimately show ?thesis
      by (simp add: bit_and_iff)
  qed
  then show ?thesis
    unfolding continues_def by (intro notI) simp
qed

lemma group_continues:
  assumes "7 < LENGTH('a)"
  shows "continues (ucast ((x :: 'a::len word) AND 0x7F OR 0x80) :: byte)"
proof -
  have mask_word: "(0x7F :: 'a word) = mask 7"
    by (simp add: mask_eq_exp_minus_1)
  have power_word: "(0x80 :: 'a word) = 2 ^ 7"
    by simp
  show ?thesis
    by (simp only: mask_word power_word) (rule group_continues_aux[OF assms])
qed


subsection \<open>Small values: a single byte\<close>

lemma unat_ucast_mod:
  "unat (ucast (x :: 'a::len word) :: 'b::len word) = unat x mod 2 ^ LENGTH('b)"
  using unsigned_ucast_eq[of x, where 'c = 'b]
  by (simp add: take_bit_eq_mod)

lemma unat_ucast_byte:
  assumes "unat (x :: 'a::len word) < 256"
  shows "unat (ucast x :: byte) = unat x"
  using assms by (simp add: unat_ucast_mod)

lemma ucast_ucast_small:
  assumes "unat (x :: 'a::len word) < 128"
  shows "(ucast (ucast x :: byte) :: 'a word) = x"
proof (rule word_unat_eq_iff[THEN iffD2])
  have "unat (ucast x :: byte) = unat x"
    using assms by (intro unat_ucast_byte) simp
  moreover have "unat x < 2 ^ LENGTH('a)"
    by simp
  ultimately show "unat (ucast (ucast x :: byte) :: 'a word) = unat x"
    by (simp add: unat_ucast_mod)
qed

lemma byte_below_128:
  "\<forall>byte :: byte. unat byte < 128 \<longrightarrow> \<not> continues byte \<and> byte AND 0x7F = byte"
  unfolding continues_def by eval

lemma byte_below_16:
  "\<forall>byte :: byte. unat byte < 16 \<longrightarrow> byte AND 0xF0 = 0 \<and> byte AND 0x0F = byte"
  by eval

lemma small_not_continues:
  assumes "unat (x :: 'a::len word) < 128"
  shows "\<not> continues (ucast x :: byte)"
  using byte_below_128 assms unat_ucast_byte[of x] by auto

lemma small_low_seven:
  assumes "unat (x :: 'a::len word) < 128"
  shows "low_seven (ucast x :: byte) = x"
proof -
  have "(ucast x :: byte) AND 0x7F = ucast x"
    using byte_below_128 assms unat_ucast_byte[of x] by auto
  then show ?thesis
    using assms by (simp add: low_seven_def ucast_ucast_small)
qed

lemma large_step:
  assumes "\<not> unat (x :: int32) < 128"
  shows "vint_loop x = ucast (x AND 0x7F OR 0x80) # vint_loop (drop_bit 7 x)"
proof -
  have "x AND NOT 0x7F \<noteq> 0"
    using assms by (simp only: mask_zero_iff) simp
  then have "x AND - 128 \<noteq> 0"
    by simp
  then show ?thesis
    by (subst vint_loop.simps) simp
qed

lemma small_step:
  assumes "unat (x :: int32) < 128"
  shows "vint_loop x = [ucast x]"
proof -
  have "x AND NOT 0x7F = 0"
    using assms by (simp only: mask_zero_iff)
  then have "x AND - 128 = 0"
    by simp
  then show ?thesis
    by (subst vint_loop.simps) simp
qed

lemma large_step_long:
  assumes "\<not> unat (x :: int64) < 128"
  shows "vlong_loop x = ucast (x AND 0x7F OR 0x80) # vlong_loop (drop_bit 7 x)"
proof -
  have "x AND NOT 0x7F \<noteq> 0"
    using assms by (simp only: mask_zero_iff) simp
  then have "x AND - 128 \<noteq> 0"
    by simp
  then show ?thesis
    by (subst vlong_loop.simps) simp
qed

lemma small_step_long:
  assumes "unat (x :: int64) < 128"
  shows "vlong_loop x = [ucast x]"
proof -
  have "x AND NOT 0x7F = 0"
    using assms by (simp only: mask_zero_iff)
  then have "x AND - 128 = 0"
    by simp
  then show ?thesis
    by (subst vlong_loop.simps) simp
qed

lemma unat_drop_bit_less:
  assumes "unat (x :: 'a::len word) < 2 ^ width" "7 \<le> width"
  shows "unat (drop_bit 7 x) < 2 ^ (width - 7)"
proof -
  obtain extra where width: "width = 7 + extra"
    using assms(2) by (auto simp: le_iff_add)
  have "unat x < 128 * 2 ^ extra"
    using assms(1) by (simp add: width power_add)
  then have "unat x div 128 < 2 ^ extra"
    by (simp add: div_less_iff_less_mult mult.commute)
  then show ?thesis
    by (simp add: width unat_drop_bit_7)
qed


subsection \<open>vInt\<close>

text \<open>
  The decoders read a byte, stop if it does not continue, and otherwise combine its low seven bits
  with whatever the rest decodes to, shifted left by seven. The Java does this in unrolled form with
  the shifts accumulated, and the fifth byte treated specially. \<open>index\<close> counts the bytes read, and
  \<open>last\<close> handles the fifth, which is where \<open>readVIntSlow\<close> and \<open>ByteBuffer.readVInt\<close> differ.
\<close>

definition prepend_group :: "byte \<Rightarrow> ('a::len word \<times> byte list) option \<Rightarrow> ('a word \<times> byte list) option" where
  "prepend_group byte result =
    map_option (\<lambda>pair. (low_seven byte OR push_bit 7 (fst pair), snd pair)) result"

declare prepend_group_def [simp]

primrec vint_dec :: "(byte \<Rightarrow> int32 option) \<Rightarrow> nat \<Rightarrow> int32 decoder" where
  "vint_dec final_byte index [] = None"
| "vint_dec final_byte index (byte # rest) =
    (if index = 4 then map_option (\<lambda>x. (x, rest)) (final_byte byte)
     else if \<not> continues byte then Some (low_seven byte, rest)
     else prepend_group byte (vint_dec final_byte (Suc index) rest))"

definition vint_base_last :: "byte \<Rightarrow> int32 option" where
  "vint_base_last byte = (if continues byte then None else Some (low_seven byte))"

definition vint_buffer_last :: "byte \<Rightarrow> int32 option" where
  "vint_buffer_last byte =
    (if byte AND 0xF0 \<noteq> 0 then None else Some (ucast (byte AND 0x0F)))"

text \<open>The unrolled Java and the recursion are the same function.\<close>

lemma base_read_vint_dec: "base_read_vint bytes = vint_dec vint_base_last 0 bytes"
proof (cases bytes)
  case Nil
  then show ?thesis
    by (simp add: base_read_vint_def vint_base_last_def Let_def push_bit_or push_bit_push_bit or.assoc)
next
  case (Cons b0 r0)
  show ?thesis
  proof (cases "continues b0")
    case False
    with Cons show ?thesis
      by (simp add: base_read_vint_def vint_base_last_def Let_def push_bit_or push_bit_push_bit or.assoc)
  next
    case c0: True
    show ?thesis
    proof (cases r0)
      case Nil
      with Cons c0 show ?thesis
        by (simp add: base_read_vint_def vint_base_last_def Let_def push_bit_or push_bit_push_bit or.assoc)
    next
      case (Cons b1 r1)
      show ?thesis
      proof (cases "continues b1")
        case False
        with \<open>bytes = _\<close> \<open>r0 = _\<close> c0 show ?thesis
          by (simp add: base_read_vint_def vint_base_last_def Let_def push_bit_or push_bit_push_bit or.assoc)
      next
        case c1: True
        show ?thesis
        proof (cases r1)
          case Nil
          with \<open>bytes = _\<close> \<open>r0 = _\<close> c0 c1 show ?thesis
            by (simp add: base_read_vint_def vint_base_last_def Let_def push_bit_or push_bit_push_bit or.assoc)
        next
          case (Cons b2 r2)
          show ?thesis
          proof (cases "continues b2")
            case False
            with \<open>bytes = _\<close> \<open>r0 = _\<close> \<open>r1 = _\<close> c0 c1 show ?thesis
              by (simp add: base_read_vint_def vint_base_last_def Let_def push_bit_or push_bit_push_bit or.assoc)
          next
            case c2: True
            show ?thesis
            proof (cases r2)
              case Nil
              with \<open>bytes = _\<close> \<open>r0 = _\<close> \<open>r1 = _\<close> c0 c1 c2 show ?thesis
                by (simp add: base_read_vint_def vint_base_last_def Let_def push_bit_or push_bit_push_bit or.assoc)
            next
              case (Cons b3 r3)
              show ?thesis
              proof (cases "continues b3")
                case False
                with \<open>bytes = _\<close> \<open>r0 = _\<close> \<open>r1 = _\<close> \<open>r2 = _\<close> c0 c1 c2 show ?thesis
                  by (simp add: base_read_vint_def vint_base_last_def Let_def push_bit_or push_bit_push_bit or.assoc)
              next
                case c3: True
                show ?thesis
                proof (cases r3)
                  case Nil
                  with \<open>bytes = _\<close> \<open>r0 = _\<close> \<open>r1 = _\<close> \<open>r2 = _\<close> c0 c1 c2 c3 show ?thesis
                    by (simp add: base_read_vint_def vint_base_last_def Let_def push_bit_or push_bit_push_bit or.assoc)
                next
                  case (Cons b4 r4)
                  with \<open>bytes = _\<close> \<open>r0 = _\<close> \<open>r1 = _\<close> \<open>r2 = _\<close> c0 c1 c2 c3 show ?thesis
                    by (simp add: base_read_vint_def vint_base_last_def Let_def push_bit_or push_bit_push_bit or.assoc)
                qed
              qed
            qed
          qed
        qed
      qed
    qed
  qed
qed

lemma buffer_read_vint_dec: "buffer_read_vint bytes = vint_dec vint_buffer_last 0 bytes"
proof (cases bytes)
  case Nil
  then show ?thesis
    by (simp add: buffer_read_vint_def vint_buffer_last_def Let_def push_bit_or push_bit_push_bit or.assoc)
next
  case (Cons b0 r0)
  show ?thesis
  proof (cases "continues b0")
    case False
    with Cons show ?thesis
      by (simp add: buffer_read_vint_def vint_buffer_last_def Let_def push_bit_or push_bit_push_bit or.assoc)
  next
    case c0: True
    show ?thesis
    proof (cases r0)
      case Nil
      with Cons c0 show ?thesis
        by (simp add: buffer_read_vint_def vint_buffer_last_def Let_def push_bit_or push_bit_push_bit or.assoc)
    next
      case (Cons b1 r1)
      show ?thesis
      proof (cases "continues b1")
        case False
        with \<open>bytes = _\<close> \<open>r0 = _\<close> c0 show ?thesis
          by (simp add: buffer_read_vint_def vint_buffer_last_def Let_def push_bit_or push_bit_push_bit or.assoc)
      next
        case c1: True
        show ?thesis
        proof (cases r1)
          case Nil
          with \<open>bytes = _\<close> \<open>r0 = _\<close> c0 c1 show ?thesis
            by (simp add: buffer_read_vint_def vint_buffer_last_def Let_def push_bit_or push_bit_push_bit or.assoc)
        next
          case (Cons b2 r2)
          show ?thesis
          proof (cases "continues b2")
            case False
            with \<open>bytes = _\<close> \<open>r0 = _\<close> \<open>r1 = _\<close> c0 c1 show ?thesis
              by (simp add: buffer_read_vint_def vint_buffer_last_def Let_def push_bit_or push_bit_push_bit or.assoc)
          next
            case c2: True
            show ?thesis
            proof (cases r2)
              case Nil
              with \<open>bytes = _\<close> \<open>r0 = _\<close> \<open>r1 = _\<close> c0 c1 c2 show ?thesis
                by (simp add: buffer_read_vint_def vint_buffer_last_def Let_def push_bit_or push_bit_push_bit or.assoc)
            next
              case (Cons b3 r3)
              show ?thesis
              proof (cases "continues b3")
                case False
                with \<open>bytes = _\<close> \<open>r0 = _\<close> \<open>r1 = _\<close> \<open>r2 = _\<close> c0 c1 c2 show ?thesis
                  by (simp add: buffer_read_vint_def vint_buffer_last_def Let_def push_bit_or push_bit_push_bit or.assoc)
              next
                case c3: True
                show ?thesis
                proof (cases r3)
                  case Nil
                  with \<open>bytes = _\<close> \<open>r0 = _\<close> \<open>r1 = _\<close> \<open>r2 = _\<close> c0 c1 c2 c3 show ?thesis
                    by (simp add: buffer_read_vint_def vint_buffer_last_def Let_def push_bit_or push_bit_push_bit or.assoc)
                next
                  case (Cons b4 r4)
                  with \<open>bytes = _\<close> \<open>r0 = _\<close> \<open>r1 = _\<close> \<open>r2 = _\<close> c0 c1 c2 c3 show ?thesis
                    by (simp add: buffer_read_vint_def vint_buffer_last_def Let_def push_bit_or push_bit_push_bit or.assoc)
                qed
              qed
            qed
          qed
        qed
      qed
    qed
  qed
qed

lemma vint_dec_loop:
  assumes "\<And>x. unat x < 16 \<Longrightarrow> final_byte (ucast x) = Some x"
  shows "index \<le> 4 \<Longrightarrow> unat x < 2 ^ (32 - 7 * index)
    \<Longrightarrow> vint_dec final_byte index (vint_loop x @ rest) = Some (x, rest)"
proof (induction x arbitrary: index rule: vint_loop.induct)
  case (1 input)
  show ?case
  proof (cases "unat input < 128")
    case True
    show ?thesis
    proof (cases "index = 4")
      case index_four: True
      have "unat input < 2 ^ (32 - 7 * index)"
        using 1(3) .
      then have "unat input < 16"
        using index_four by simp
      then have last: "final_byte (ucast input) = Some input"
        by (rule assms)
      have loop: "vint_loop input @ rest = ucast input # rest"
        by (simp only: small_step[OF \<open>unat input < 128\<close>] append_Cons append_Nil)
      show ?thesis
        unfolding loop using index_four last by simp
    next
      case index_other: False
      have loop: "vint_loop input @ rest = ucast input # rest"
        by (simp only: small_step[OF \<open>unat input < 128\<close>] append_Cons append_Nil)
      show ?thesis
        unfolding loop
        using index_other small_not_continues[OF \<open>unat input < 128\<close>]
          small_low_seven[OF \<open>unat input < 128\<close>]
        by simp
    qed
  next
    case False
    then have large: "\<not> unat input < 128"
      by simp
    have index_small: "index < 4"
    proof (rule ccontr)
      assume "\<not> index < 4"
      with 1(2) have "index = 4"
        by simp
      with 1(3) have "unat input < 16"
        by simp
      with large show False
        by simp
    qed
    have condition: "input AND NOT 0x7F \<noteq> 0"
      using large by (simp only: mask_zero_iff) simp
    have step: "unat (drop_bit 7 input) < 2 ^ (32 - 7 * Suc index)"
    proof -
      have enough: "7 \<le> 32 - 7 * index"
        using index_small by simp
      have "unat (drop_bit 7 input) < 2 ^ (32 - 7 * index - 7)"
        by (rule unat_drop_bit_less[OF 1(3) enough])
      moreover have "32 - 7 * index - 7 = 32 - 7 * Suc index"
        by simp
      ultimately show ?thesis
        by simp
    qed
    have recursion: "vint_dec final_byte (Suc index) (vint_loop (drop_bit 7 input) @ rest)
        = Some (drop_bit 7 input, rest)"
      by (rule 1(1)[OF condition]) (use index_small step in simp_all)
    have continues_first: "continues (ucast (input AND 0x7F OR 0x80) :: byte)"
      by (rule group_continues) simp
    have "vint_dec final_byte index (vint_loop input @ rest)
        = vint_dec final_byte index (ucast (input AND 0x7F OR 0x80) # (vint_loop (drop_bit 7 input) @ rest))"
      by (simp only: large_step[OF large] append_Cons)
    also have "\<dots> = prepend_group (ucast (input AND 0x7F OR 0x80))
        (vint_dec final_byte (Suc index) (vint_loop (drop_bit 7 input) @ rest))"
      using index_small continues_first by simp
    also have "\<dots> = Some (low_seven (ucast (input AND 0x7F OR 0x80) :: byte)
        OR push_bit 7 (drop_bit 7 input), rest)"
      by (simp only: recursion) simp
    also have "\<dots> = Some (input, rest)"
      by (simp only: low_seven_group split_seven)
    finally show ?thesis .
  qed
qed

theorem read_vint_roundtrip: "base_read_vint (vint_bytes value @ rest) = Some (value, rest)"
proof -
  have "\<And>x :: int32. unat x < 16 \<Longrightarrow> vint_base_last (ucast x) = Some x"
  proof -
    fix x :: int32
    assume "unat x < 16"
    then have small: "unat x < 128"
      by simp
    show "vint_base_last (ucast x) = Some x"
      using small_not_continues[OF small] small_low_seven[OF small]
      by (simp add: vint_base_last_def)
  qed
  then have last_ok: "\<And>x :: int32. unat x < 16 \<Longrightarrow> vint_base_last (ucast x) = Some x" .
  have "vint_dec vint_base_last 0 (vint_loop value @ rest) = Some (value, rest)"
    by (rule vint_dec_loop[OF last_ok]) (use unat_less_power[of "value"] in simp_all)
  then show ?thesis
    by (simp only: base_read_vint_dec vint_bytes_def)
qed

theorem read_vint_buffer_roundtrip:
  "buffer_read_vint (vint_bytes value @ rest) = Some (value, rest)"
proof -
  have "\<And>x :: int32. unat x < 16 \<Longrightarrow> vint_buffer_last (ucast x) = Some x"
  proof -
    fix x :: int32
    assume small: "unat x < 16"
    have small128: "unat x < 128"
      using small by simp
    have "unat (ucast x :: byte) < 16"
      using unat_ucast_byte[of x] small by simp
    then have facts: "(ucast x :: byte) AND 0xF0 = 0 \<and> (ucast x :: byte) AND 0x0F = ucast x"
      using byte_below_16[rule_format, of "ucast x"] by simp
    show "vint_buffer_last (ucast x) = Some x"
      unfolding vint_buffer_last_def
      using facts ucast_ucast_small[OF small128] by simp
  qed
  then have last_ok: "\<And>x :: int32. unat x < 16 \<Longrightarrow> vint_buffer_last (ucast x) = Some x" .
  have "vint_dec vint_buffer_last 0 (vint_loop value @ rest) = Some (value, rest)"
    by (rule vint_dec_loop[OF last_ok]) (use unat_less_power[of "value"] in simp_all)
  then show ?thesis
    by (simp only: buffer_read_vint_dec vint_bytes_def)
qed


subsection \<open>vLong\<close>

text \<open>
  \<open>readVLongSlow\<close>, in the same recursive form. Its tenth byte must be 0 or 1 and carries the sign
  bit of the result, at shift 63.
\<close>

primrec vlong_dec :: "nat \<Rightarrow> int64 decoder" where
  "vlong_dec index [] = None"
| "vlong_dec index (byte # rest) =
    (if index = 9 then (if byte = 0 \<or> byte = 1 then Some (ucast byte, rest) else None)
     else if \<not> continues byte then Some (low_seven byte, rest)
     else prepend_group byte (vlong_dec (Suc index) rest))"

definition read_vlong :: "int64 decoder" where
  "read_vlong = vlong_dec 0"

lemma byte_below_2: "\<forall>byte :: byte. unat byte < 2 \<longrightarrow> byte = 0 \<or> byte = 1"
  by eval

lemma vlong_dec_loop:
  "index \<le> 9 \<Longrightarrow> unat x < 2 ^ (64 - 7 * index)
    \<Longrightarrow> vlong_dec index (vlong_loop x @ rest) = Some (x, rest)"
proof (induction x arbitrary: index rule: vlong_loop.induct)
  case (1 input)
  show ?case
  proof (cases "unat input < 128")
    case True
    show ?thesis
    proof (cases "index = 9")
      case index_nine: True
      have "unat input < 2 ^ (64 - 7 * index)"
        using 1(3) .
      then have "unat input < 2"
        using index_nine by simp
      then have "unat (ucast input :: byte) < 2"
        using unat_ucast_byte[of input] by simp
      then have byte_cases: "(ucast input :: byte) = 0 \<or> (ucast input :: byte) = 1"
        using byte_below_2 by auto
      have loop: "vlong_loop input @ rest = ucast input # rest"
        by (simp only: small_step_long[OF \<open>unat input < 128\<close>] append_Cons append_Nil)
      show ?thesis
        unfolding loop
        using index_nine byte_cases ucast_ucast_small[OF \<open>unat input < 128\<close>] by simp
    next
      case index_other: False
      have loop: "vlong_loop input @ rest = ucast input # rest"
        by (simp only: small_step_long[OF \<open>unat input < 128\<close>] append_Cons append_Nil)
      show ?thesis
        unfolding loop
        using index_other small_not_continues[OF \<open>unat input < 128\<close>]
          small_low_seven[OF \<open>unat input < 128\<close>]
        by simp
    qed
  next
    case False
    then have large: "\<not> unat input < 128"
      by simp
    have index_small: "index < 9"
    proof (rule ccontr)
      assume "\<not> index < 9"
      with 1(2) have "index = 9"
        by simp
      with 1(3) have "unat input < 2"
        by simp
      with large show False
        by simp
    qed
    have condition: "input AND NOT 0x7F \<noteq> 0"
      using large by (simp only: mask_zero_iff) simp
    have step: "unat (drop_bit 7 input) < 2 ^ (64 - 7 * Suc index)"
    proof -
      have enough: "7 \<le> 64 - 7 * index"
        using index_small by simp
      have "unat (drop_bit 7 input) < 2 ^ (64 - 7 * index - 7)"
        by (rule unat_drop_bit_less[OF 1(3) enough])
      moreover have "64 - 7 * index - 7 = 64 - 7 * Suc index"
        by simp
      ultimately show ?thesis
        by simp
    qed
    have recursion: "vlong_dec (Suc index) (vlong_loop (drop_bit 7 input) @ rest)
        = Some (drop_bit 7 input, rest)"
      by (rule 1(1)[OF condition]) (use index_small step in simp_all)
    have continues_first: "continues (ucast (input AND 0x7F OR 0x80) :: byte)"
      by (rule group_continues) simp
    have "vlong_dec index (vlong_loop input @ rest)
        = vlong_dec index (ucast (input AND 0x7F OR 0x80) # (vlong_loop (drop_bit 7 input) @ rest))"
      by (simp only: large_step_long[OF large] append_Cons)
    also have "\<dots> = prepend_group (ucast (input AND 0x7F OR 0x80))
        (vlong_dec (Suc index) (vlong_loop (drop_bit 7 input) @ rest))"
      using index_small continues_first by simp
    also have "\<dots> = Some (low_seven (ucast (input AND 0x7F OR 0x80) :: byte)
        OR push_bit 7 (drop_bit 7 input), rest)"
      by (simp only: recursion) simp
    also have "\<dots> = Some (input, rest)"
      by (simp only: low_seven_group split_seven)
    finally show ?thesis .
  qed
qed

theorem read_vlong_roundtrip: "read_vlong (vlong_bytes value @ rest) = Some (value, rest)"
  using vlong_dec_loop[of 0 "value" "rest"] unat_less_power[of "value"]
  by (simp add: read_vlong_def vlong_bytes_def del: vlong_loop.simps)

subsection \<open>zLong\<close>

definition zigzag_decode :: "int64 \<Rightarrow> int64" where
  "zigzag_decode input = drop_bit 1 input XOR (- (input AND 1))"

text \<open>
  \<open>readZLong\<close> is a loop accumulating seven bits at a time and giving up when the shift would pass
  63. It decodes the result with \<open>BitUtil.zigZagDecode\<close>.
\<close>

primrec zlong_dec :: "nat \<Rightarrow> int64 \<Rightarrow> int64 decoder" where
  "zlong_dec shift accumulator [] = None"
| "zlong_dec shift accumulator (byte # rest) =
    (if continues byte
     then (if 63 < shift + 7 then None
           else zlong_dec (shift + 7) (accumulator OR push_bit shift (low_seven byte)) rest)
     else Some (zigzag_decode (accumulator OR push_bit shift (ucast byte)), rest))"

definition read_zlong :: "int64 decoder" where
  "read_zlong = zlong_dec 0 0"

lemma bit_zigzag_encode:
  assumes "m < 64"
  shows "bit (zigzag_encode input) m \<longleftrightarrow> ((1 \<le> m \<and> bit input (m - 1)) \<noteq> bit input 63)"
proof -
  have "bit (signed_drop_bit 63 input) m = bit input 63"
    using assms by (cases "m = 0") (simp_all add: bit_signed_drop_bit_iff)
  then show ?thesis
    unfolding zigzag_encode_def
    by (simp only: bit_xor_iff bit_push_bit_iff) (use assms in auto)
qed

lemma bit_zigzag_decode:
  assumes "n < 64"
  shows "bit (zigzag_decode input) n \<longleftrightarrow> ((n + 1 < 64 \<and> bit input (n + 1)) \<noteq> bit input 0)"
proof -
  have negated: "- (input AND 1) = (if bit input 0 then - 1 else 0)"
    by (cases "bit input 0") (simp_all add: and_one_eq bit_0 odd_iff_mod_2_eq_one even_iff_mod_2_eq_zero)
  show ?thesis
    unfolding zigzag_decode_def negated
    using assms
    by (cases "bit input 0") (auto simp: bit_xor_iff bit_not_iff bit_drop_bit_eq dest: bit_imp_le_length)
qed

lemma zigzag_decode_encode: "zigzag_decode (zigzag_encode input) = input"
proof (rule bit_word_eqI)
  fix n
  assume "n < LENGTH(64)"
  then have "n < 64"
    by simp
  have zero: "bit (zigzag_encode input) 0 = bit input 63"
    using bit_zigzag_encode[of 0 input] by simp
  show "bit (zigzag_decode (zigzag_encode input)) n = bit input n"
  proof (cases "n = 63")
    case True
    then show ?thesis
      using bit_zigzag_decode[of n "zigzag_encode input"] zero \<open>n < 64\<close> by simp
  next
    case False
    then have "n + 1 < 64"
      using \<open>n < 64\<close> by simp
    then show ?thesis
      using bit_zigzag_decode[of n "zigzag_encode input"] bit_zigzag_encode[of "n + 1" input] zero
        \<open>n < 64\<close>
      by (cases "bit input n"; cases "bit input 63") simp_all
  qed
qed


lemma vlong_loop_nonempty: "vlong_loop x \<noteq> []"
  by (cases "unat x < 128") (simp_all add: small_step_long large_step_long del: vlong_loop.simps)

lemma zlong_dec_loop:
  "shift + 7 * length (vlong_loop x) \<le> 70
    \<Longrightarrow> zlong_dec shift accumulator (vlong_loop x @ rest)
        = Some (zigzag_decode (accumulator OR push_bit shift x), rest)"
proof (induction x arbitrary: shift accumulator rule: vlong_loop.induct)
  case (1 input)
  show ?case
  proof (cases "unat input < 128")
    case True
    then show ?thesis
      using small_step_long[OF True] small_not_continues[OF True] ucast_ucast_small[OF True]
      by (simp del: vlong_loop.simps)
  next
    case False
    then have large: "\<not> unat input < 128"
      by simp
    have condition: "input AND NOT 0x7F \<noteq> 0"
      using large by (simp only: mask_zero_iff) simp
    have length: "length (vlong_loop input) = Suc (length (vlong_loop (drop_bit 7 input)))"
      using large_step_long[OF large] by (simp del: vlong_loop.simps)
    have nonempty: "1 \<le> length (vlong_loop (drop_bit 7 input))"
      using vlong_loop_nonempty[of "drop_bit 7 input"] by (cases "vlong_loop (drop_bit 7 input)") simp_all
    have room: "\<not> 63 < shift + 7"
      using 1(2) length nonempty by simp
    have recursion: "shift + 7 + 7 * length (vlong_loop (drop_bit 7 input)) \<le> 70"
      using 1(2) length by simp
    have combine:
      "(accumulator OR push_bit shift (x AND 0x7F)) OR push_bit (shift + 7) (drop_bit 7 x)
        = accumulator OR push_bit shift (x :: int64)" for x
    proof -
      have "push_bit shift (x AND 0x7F OR push_bit 7 (drop_bit 7 x)) = push_bit shift x"
        by (simp only: split_seven)
      then show ?thesis
        by (simp add: push_bit_or push_bit_push_bit or.assoc add.commute)
    qed
    show ?thesis
      using large_step_long[OF large] group_continues[of "input"] low_seven_group[of "input"] room
        1(1)[OF condition recursion, of "accumulator OR push_bit shift (input AND 0x7F)"] combine[of input]
      by (simp del: vlong_loop.simps)
  qed
qed

theorem read_zlong_roundtrip: "read_zlong (zlong_bytes value @ rest) = Some (value, rest)"
  using zlong_dec_loop[of 0 "zigzag_encode value" 0 rest] length_vlong_bytes_le_ten[of "zigzag_encode value"]
    zigzag_decode_encode[of "value"]
  by (simp add: read_zlong_def zlong_bytes_def vlong_bytes_def del: vlong_loop.simps)


section \<open>Round trips for strings\<close>

text \<open>
  \<open>doReadString\<close> decodes each character from its lead byte: below 0x80 it is the character; 0xC0
  to 0xDF starts a two-byte sequence, 0xE0 to 0xEF a three-byte sequence; anything else is an error.
  The continuation bytes are not validated. The real method does this through a byte buffer that
  it refills and compacts, which we do not model: \<open>decode_char\<close> is what the buffering is meant to
  compute, one character at a time.
\<close>

primrec decode_char :: "byte list \<Rightarrow> (char16 \<times> byte list) option" where
  "decode_char [] = None"
| "decode_char (lead # rest) =
    (let top = drop_bit 4 lead in
      if top < 8 then Some (ucast lead, rest)
      else if top = 12 \<or> top = 13 then
        (case rest of
          b1 # rest' \<Rightarrow> Some (push_bit 6 (ucast lead AND 0x1F) OR (ucast b1 AND 0x3F), rest')
        | _ \<Rightarrow> None)
      else if top = 14 then
        (case rest of
          b1 # b2 # rest' \<Rightarrow>
            Some (push_bit 12 (ucast lead AND 0x0F) OR push_bit 6 (ucast b1 AND 0x3F)
                    OR (ucast b2 AND 0x3F), rest')
        | _ \<Rightarrow> None)
      else None)"

text \<open>
  Every character, decoded after being encoded, comes back. There are only 65536 characters, so this
  is decided by evaluating the encoder and decoder on each, in 16 chunks to keep each step short.
\<close>

lemma decode_char_encode_chunk_0:
  "\<forall>char :: char16. drop_bit 12 char = 0 \<longrightarrow> decode_char (char_utf8 char) = Some (char, [])"
  unfolding char_utf8_def by eval

lemma decode_char_encode_chunk_1:
  "\<forall>char :: char16. drop_bit 12 char = 1 \<longrightarrow> decode_char (char_utf8 char) = Some (char, [])"
  unfolding char_utf8_def by eval

lemma decode_char_encode_chunk_2:
  "\<forall>char :: char16. drop_bit 12 char = 2 \<longrightarrow> decode_char (char_utf8 char) = Some (char, [])"
  unfolding char_utf8_def by eval

lemma decode_char_encode_chunk_3:
  "\<forall>char :: char16. drop_bit 12 char = 3 \<longrightarrow> decode_char (char_utf8 char) = Some (char, [])"
  unfolding char_utf8_def by eval

lemma decode_char_encode_chunk_4:
  "\<forall>char :: char16. drop_bit 12 char = 4 \<longrightarrow> decode_char (char_utf8 char) = Some (char, [])"
  unfolding char_utf8_def by eval

lemma decode_char_encode_chunk_5:
  "\<forall>char :: char16. drop_bit 12 char = 5 \<longrightarrow> decode_char (char_utf8 char) = Some (char, [])"
  unfolding char_utf8_def by eval

lemma decode_char_encode_chunk_6:
  "\<forall>char :: char16. drop_bit 12 char = 6 \<longrightarrow> decode_char (char_utf8 char) = Some (char, [])"
  unfolding char_utf8_def by eval

lemma decode_char_encode_chunk_7:
  "\<forall>char :: char16. drop_bit 12 char = 7 \<longrightarrow> decode_char (char_utf8 char) = Some (char, [])"
  unfolding char_utf8_def by eval

lemma decode_char_encode_chunk_8:
  "\<forall>char :: char16. drop_bit 12 char = 8 \<longrightarrow> decode_char (char_utf8 char) = Some (char, [])"
  unfolding char_utf8_def by eval

lemma decode_char_encode_chunk_9:
  "\<forall>char :: char16. drop_bit 12 char = 9 \<longrightarrow> decode_char (char_utf8 char) = Some (char, [])"
  unfolding char_utf8_def by eval

lemma decode_char_encode_chunk_10:
  "\<forall>char :: char16. drop_bit 12 char = 10 \<longrightarrow> decode_char (char_utf8 char) = Some (char, [])"
  unfolding char_utf8_def by eval

lemma decode_char_encode_chunk_11:
  "\<forall>char :: char16. drop_bit 12 char = 11 \<longrightarrow> decode_char (char_utf8 char) = Some (char, [])"
  unfolding char_utf8_def by eval

lemma decode_char_encode_chunk_12:
  "\<forall>char :: char16. drop_bit 12 char = 12 \<longrightarrow> decode_char (char_utf8 char) = Some (char, [])"
  unfolding char_utf8_def by eval

lemma decode_char_encode_chunk_13:
  "\<forall>char :: char16. drop_bit 12 char = 13 \<longrightarrow> decode_char (char_utf8 char) = Some (char, [])"
  unfolding char_utf8_def by eval

lemma decode_char_encode_chunk_14:
  "\<forall>char :: char16. drop_bit 12 char = 14 \<longrightarrow> decode_char (char_utf8 char) = Some (char, [])"
  unfolding char_utf8_def by eval

lemma decode_char_encode_chunk_15:
  "\<forall>char :: char16. drop_bit 12 char = 15 \<longrightarrow> decode_char (char_utf8 char) = Some (char, [])"
  unfolding char_utf8_def by eval

lemma drop_bit_12_cases:
  obtains n where "n < 16" "drop_bit 12 (char :: char16) = of_nat n"
proof -
  have "unat (drop_bit 12 char) = unat char div 4096"
    by (subst unat_drop_bit_eq) (simp add: drop_bit_eq_div)
  moreover have "unat char < 65536"
    using unat_less_power[of char] by simp
  ultimately have "unat (drop_bit 12 char) < 16"
    by simp
  then show thesis
    by (intro that[of "unat (drop_bit 12 char)"]) simp_all
qed

lemma decode_char_encode_exact: "\<forall>char. decode_char (char_utf8 char) = Some (char, [])"
proof
  fix char :: char16
  obtain n where n: "n < 16" "drop_bit 12 char = of_nat n"
    by (rule drop_bit_12_cases)
  then consider "n = 0" | "n = 1" | "n = 2" | "n = 3" | "n = 4" | "n = 5" | "n = 6" | "n = 7" | "n = 8" | "n = 9" | "n = 10" | "n = 11" | "n = 12" | "n = 13" | "n = 14" | "n = 15"
    by linarith
  then show "decode_char (char_utf8 char) = Some (char, [])"
  proof cases
    case 1
    then have "drop_bit 12 char = 0"
      using n by simp
    then show ?thesis
      using decode_char_encode_chunk_0[rule_format, of char] by simp
  next
    case 2
    then have "drop_bit 12 char = 1"
      using n by simp
    then show ?thesis
      using decode_char_encode_chunk_1[rule_format, of char] by simp
  next
    case 3
    then have "drop_bit 12 char = 2"
      using n by simp
    then show ?thesis
      using decode_char_encode_chunk_2[rule_format, of char] by simp
  next
    case 4
    then have "drop_bit 12 char = 3"
      using n by simp
    then show ?thesis
      using decode_char_encode_chunk_3[rule_format, of char] by simp
  next
    case 5
    then have "drop_bit 12 char = 4"
      using n by simp
    then show ?thesis
      using decode_char_encode_chunk_4[rule_format, of char] by simp
  next
    case 6
    then have "drop_bit 12 char = 5"
      using n by simp
    then show ?thesis
      using decode_char_encode_chunk_5[rule_format, of char] by simp
  next
    case 7
    then have "drop_bit 12 char = 6"
      using n by simp
    then show ?thesis
      using decode_char_encode_chunk_6[rule_format, of char] by simp
  next
    case 8
    then have "drop_bit 12 char = 7"
      using n by simp
    then show ?thesis
      using decode_char_encode_chunk_7[rule_format, of char] by simp
  next
    case 9
    then have "drop_bit 12 char = 8"
      using n by simp
    then show ?thesis
      using decode_char_encode_chunk_8[rule_format, of char] by simp
  next
    case 10
    then have "drop_bit 12 char = 9"
      using n by simp
    then show ?thesis
      using decode_char_encode_chunk_9[rule_format, of char] by simp
  next
    case 11
    then have "drop_bit 12 char = 10"
      using n by simp
    then show ?thesis
      using decode_char_encode_chunk_10[rule_format, of char] by simp
  next
    case 12
    then have "drop_bit 12 char = 11"
      using n by simp
    then show ?thesis
      using decode_char_encode_chunk_11[rule_format, of char] by simp
  next
    case 13
    then have "drop_bit 12 char = 12"
      using n by simp
    then show ?thesis
      using decode_char_encode_chunk_12[rule_format, of char] by simp
  next
    case 14
    then have "drop_bit 12 char = 13"
      using n by simp
    then show ?thesis
      using decode_char_encode_chunk_13[rule_format, of char] by simp
  next
    case 15
    then have "drop_bit 12 char = 14"
      using n by simp
    then show ?thesis
      using decode_char_encode_chunk_14[rule_format, of char] by simp
  next
    case 16
    then have "drop_bit 12 char = 15"
      using n by simp
    then show ?thesis
      using decode_char_encode_chunk_15[rule_format, of char] by simp
  qed
qed

lemma decode_char_append:
  assumes "decode_char bytes = Some (char, [])"
  shows "decode_char (bytes @ extra) = Some (char, extra)"
proof (cases bytes)
  case Nil
  with assms show ?thesis
    by simp
next
  case (Cons lead rest)
  show ?thesis
  proof (cases rest)
    case Nil
    with Cons assms show ?thesis
      by (auto simp: Let_def split: if_splits list.splits)
  next
    case (Cons b1 rest')
    show ?thesis
    proof (cases rest')
      case Nil
      with \<open>bytes = _\<close> \<open>rest = _\<close> assms show ?thesis
        by (auto simp: Let_def split: if_splits list.splits)
    next
      case (Cons b2 rest'')
      with \<open>bytes = _\<close> \<open>rest = _\<close> assms show ?thesis
        by (auto simp: Let_def split: if_splits list.splits)
    qed
  qed
qed

lemma decode_char_encode: "decode_char (char_utf8 char @ extra) = Some (char, extra)"
  using decode_char_encode_exact decode_char_append by blast

primrec decode_chars :: "nat \<Rightarrow> byte list \<Rightarrow> (java_string \<times> byte list) option" where
  "decode_chars 0 bytes = Some ([], bytes)"
| "decode_chars (Suc count) bytes =
    (case decode_char bytes of
      None \<Rightarrow> None
    | Some (char, rest) \<Rightarrow>
        (case decode_chars count rest of
          None \<Rightarrow> None
        | Some (chars, rest') \<Rightarrow> Some (char # chars, rest')))"

lemma decode_chars_encode:
  "decode_chars (length str) (concat (map char_utf8 str) @ extra) = Some (str, extra)"
  by (induction str) (simp_all add: decode_char_encode)

lemma length_concat_char_utf8_ge: "length str \<le> length (concat (map char_utf8 str))"
  by (induction str) (auto simp: length_char_utf8)

text \<open>
  \<open>readString\<close> reads the length with \<open>readArraySize\<close>: a vInt, rejected if it is negative as a signed
  int (that is, at least 2^31) or above \<open>ArrayUtil.MAX_ARRAY_LENGTH\<close>, or if the stream does not have
  that many bytes left (\<open>ensureCanReadBytes\<close>, here as for \<open>ByteArrayStreamInput\<close>, which counts the bytes
  left; \<open>InputStreamStreamInput\<close> checks a size limit instead). Then it decodes that many characters.
\<close>


definition read_string :: "nat \<Rightarrow> byte list \<Rightarrow> (java_string \<times> byte list) option" where
  "read_string max_array_length bytes =
    (case base_read_vint bytes of
      None \<Rightarrow> None
    | Some (count, rest) \<Rightarrow>
        (if 2 ^ 31 \<le> unat count \<or> max_array_length < unat count \<or> length rest < unat count
         then None
         else decode_chars (unat count) rest))"

definition read_boolean :: "bool decoder" where
  "read_boolean bytes =
    (case bytes of
      [] \<Rightarrow> None
    | byte # rest \<Rightarrow>
        (if byte = 0 then Some (False, rest) else if byte = 1 then Some (True, rest) else None))"

definition read_optional_string :: "nat \<Rightarrow> byte list \<Rightarrow> (java_string option \<times> byte list) option" where
  "read_optional_string max_array_length bytes =
    (case read_boolean bytes of
      None \<Rightarrow> None
    | Some (False, rest) \<Rightarrow> Some (None, rest)
    | Some (True, rest) \<Rightarrow>
        (case read_string max_array_length rest of
          None \<Rightarrow> None
        | Some (str, rest') \<Rightarrow> Some (Some str, rest')))"

text \<open>
  \<open>readGenericValue\<close> reads a type byte and then a value of that type; 0 means a string. The other
  types are not modelled.
\<close>

definition read_generic_string :: "nat \<Rightarrow> byte list \<Rightarrow> (java_string \<times> byte list) option" where
  "read_generic_string max_array_length bytes =
    (case bytes of
      [] \<Rightarrow> None
    | byte # rest \<Rightarrow> (if byte = 0 then read_string max_array_length rest else None))"

theorem read_string_roundtrip:
  assumes "length str \<le> max_array_length" "max_array_length < 2 ^ 31"
  shows "read_string max_array_length (string_bytes str @ rest) = Some (str, rest)"
proof -
  have small: "length str < 2 ^ 32"
    using assms by simp
  have count: "unat (of_nat (length str) :: int32) = length str"
    using small by (simp add: unat_of_nat take_bit_nat_eq_self_iff)
  have "length str \<le> length (concat (map char_utf8 str) @ rest)"
    using length_concat_char_utf8_ge[of str] by simp
  then show ?thesis
    using assms count read_vint_roundtrip[of "of_nat (length str)" "concat (map char_utf8 str) @ rest"]
      decode_chars_encode[of str rest]
    by (simp add: read_string_def string_bytes_def del: vint_loop.simps)
qed

theorem read_optional_string_roundtrip:
  assumes "\<And>str. str' = Some str \<Longrightarrow> length str \<le> max_array_length" "max_array_length < 2 ^ 31"
  shows "read_optional_string max_array_length (spec_bytes (Write_Optional_String str') @ rest)
    = Some (str', rest)"
  using assms read_string_roundtrip
  by (cases str') (simp_all add: read_optional_string_def read_boolean_def)

theorem read_generic_string_roundtrip:
  assumes "length str \<le> max_array_length" "max_array_length < 2 ^ 31"
  shows "read_generic_string max_array_length (spec_bytes (Write_Generic_String str) @ rest)
    = Some (str, rest)"
  using assms read_string_roundtrip by (simp add: read_generic_string_def)


section \<open>The round trip for every operation\<close>

definition read_bytes :: "nat \<Rightarrow> byte list decoder" where
  "read_bytes count bytes =
    (if length bytes < count then None else Some (take count bytes, drop count bytes))"

text \<open>
  \<open>read_like max_length op\<close> is the decoder that corresponds to the operation \<open>op\<close>, returning the operation
  that would write what it read. Only the kind of \<open>op\<close> (and, for \<open>Write_Bytes\<close>, how many bytes) is
  used. \<open>max_length\<close> is \<open>ArrayUtil.MAX_ARRAY_LENGTH\<close>.
\<close>

fun read_like :: "nat \<Rightarrow> write_op \<Rightarrow> write_op decoder" where
  "read_like max_length (Write_Byte _) bytes =
    map_option (\<lambda>(byte, rest). (Write_Byte byte, rest)) (read_byte bytes)"
| "read_like max_length (Write_Bytes expected) bytes =
    map_option (\<lambda>(read, rest). (Write_Bytes read, rest)) (read_bytes (length expected) bytes)"
| "read_like max_length (Write_Short _) bytes =
    map_option (\<lambda>(value, rest). (Write_Short value, rest)) (read_short bytes)"
| "read_like max_length (Write_Int _) bytes =
    map_option (\<lambda>(value, rest). (Write_Int value, rest)) (read_int bytes)"
| "read_like max_length (Write_Int_LE _) bytes =
    map_option (\<lambda>(value, rest). (Write_Int_LE value, rest)) (read_int_le bytes)"
| "read_like max_length (Write_Long _) bytes =
    map_option (\<lambda>(value, rest). (Write_Long value, rest)) (read_long bytes)"
| "read_like max_length (Write_Long_LE _) bytes =
    map_option (\<lambda>(value, rest). (Write_Long_LE value, rest)) (read_long_le bytes)"
| "read_like max_length (Write_VInt _) bytes =
    map_option (\<lambda>(value, rest). (Write_VInt value, rest)) (base_read_vint bytes)"
| "read_like max_length (Write_VLong _) bytes =
    map_option (\<lambda>(value, rest). (Write_VLong value, rest)) (read_vlong bytes)"
| "read_like max_length (Write_ZLong _) bytes =
    map_option (\<lambda>(value, rest). (Write_ZLong value, rest)) (read_zlong bytes)"
| "read_like max_length (Write_String _) bytes =
    map_option (\<lambda>(str, rest). (Write_String str, rest)) (read_string max_length bytes)"
| "read_like max_length (Write_Optional_String _) bytes =
    map_option (\<lambda>(str, rest). (Write_Optional_String str, rest)) (read_optional_string max_length bytes)"
| "read_like max_length (Write_Generic_String _) bytes =
    map_option (\<lambda>(str, rest). (Write_Generic_String str, rest)) (read_generic_string max_length bytes)"

text \<open>A string can only be read back if it is no longer than the largest array Java can hold.\<close>

fun string_fits :: "nat \<Rightarrow> write_op \<Rightarrow> bool" where
  "string_fits max_length (Write_String str) = (length str \<le> max_length)"
| "string_fits max_length (Write_Optional_String (Some str)) = (length str \<le> max_length)"
| "string_fits max_length (Write_Generic_String str) = (length str \<le> max_length)"
| "string_fits max_length _ = True"

theorem read_like_roundtrip:
  assumes "valid_op op" "string_fits max_length op" "max_length < 2 ^ 31"
  shows "read_like max_length op (spec_bytes op @ rest) = Some (op, rest)"
proof (cases op)
  case (Write_Optional_String str)
  with assms show ?thesis
    using read_optional_string_roundtrip[of str max_length rest]
    by (cases str) (simp_all add: read_optional_string_def read_boolean_def)
next
  case (Write_Generic_String str)
  with assms show ?thesis
    using read_generic_string_roundtrip[of str max_length rest] by simp
next
  case (Write_String str)
  with assms show ?thesis
    using read_string_roundtrip[of str max_length rest] by simp
qed (simp_all add: assms read_bytes_def read_short_roundtrip read_int_roundtrip read_int_le_roundtrip
    read_long_roundtrip read_long_le_roundtrip read_vint_roundtrip read_vlong_roundtrip
    read_zlong_roundtrip del: vint_loop.simps vlong_loop.simps)

end
