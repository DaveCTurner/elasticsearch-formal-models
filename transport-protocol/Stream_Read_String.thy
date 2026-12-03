theory Stream_Read_String
  imports Stream_Roundtrip
begin

unbundle bit_operations_syntax

section \<open>StreamInput.doReadString\<close>

text \<open>
  \<open>doReadString(charCount)\<close> decodes a string a buffer-full at a time. It keeps a 1024-byte buffer of
  bytes read from the stream and decodes characters out of it, and when the buffer runs out of bytes
  that form a whole character it keeps the one or two bytes of the partial character, refills, and
  carries on. This is the exact loop, with the buffer modelled by the bytes in it.

  The state is the characters decoded so far (\<open>charBuffer[0..charsOffset)\<close>), the bytes in the buffer
  (\<open>byteBuffer[0..sizeByteArray)\<close>, so \<open>sizeByteArray\<close> is the length), \<open>offsetByteArray\<close>, \<open>missingFromPartial\<close>,
  and the rest of the stream.
\<close>

record read_state =
  decoded :: "char16 list"
  window :: "byte list"
  offset :: nat
  missing :: nat
  rest_of_stream :: "byte list"

definition buffer_size :: nat where
  "buffer_size = 1024"

subsection \<open>Decoding one character at the start of the unprocessed bytes\<close>

text \<open>
  The three forms of character, as \<open>doReadString\<close> decodes them: a lead byte whose top four bits are
  below 8 is the character itself, 12 or 13 starts a two-byte sequence, 14 a three-byte one. No
  continuation byte is checked. A lead byte with any other top four bits throws.
\<close>

definition lead_top :: "byte \<Rightarrow> byte" where
  "lead_top lead = drop_bit 4 lead"

definition one_byte_char :: "byte \<Rightarrow> char16" where
  "one_byte_char lead = ucast lead"

definition two_byte_char :: "byte \<Rightarrow> byte \<Rightarrow> char16" where
  "two_byte_char lead next = push_bit 6 (ucast lead AND 0x1F) OR (ucast next AND 0x3F)"

definition three_byte_char :: "byte \<Rightarrow> byte \<Rightarrow> byte \<Rightarrow> char16" where
  "three_byte_char lead next next' =
    push_bit 12 (ucast lead AND 0x0F) OR push_bit 6 (ucast next AND 0x3F) OR (ucast next' AND 0x3F)"

subsection \<open>The fast loop\<close>

text \<open>
  \<open>for (; offsetByteArray < sizeByteArray - 2; offsetByteArray++)\<close>: while at least three bytes are
  unprocessed, decode a character without checking bounds.
\<close>

function fast_decode :: "read_state \<Rightarrow> read_state option" where
  "fast_decode state =
    (if offset state + 2 < length (window state)
     then
       (let lead = window state ! offset state;
            top = lead_top lead
        in
          if top < 8
          then fast_decode (state\<lparr>decoded := decoded state @ [one_byte_char lead],
                                  offset := offset state + 1\<rparr>)
          else if top = 12 \<or> top = 13
          then fast_decode (state\<lparr>decoded := decoded state
                                          @ [two_byte_char lead (window state ! (offset state + 1))],
                                  offset := offset state + 2\<rparr>)
          else if top = 14
          then fast_decode (state\<lparr>decoded := decoded state
                                          @ [three_byte_char lead (window state ! (offset state + 1))
                                               (window state ! (offset state + 2))],
                                  offset := offset state + 3\<rparr>)
          else None)
     else Some state)"
  by pat_completeness auto
termination
  by (relation "measure (\<lambda>state. length (window state) - offset state)") auto

subsection \<open>The slow tail\<close>

text \<open>
  After the fast loop at most two bytes are unprocessed. The tail goes through them with bounds
  checks: \<open>remaining\<close> is \<open>bufferedBytesRemaining\<close> and \<open>index\<close> is \<open>i\<close>. A one-byte character is decoded.
  A two-byte character is decoded if both its bytes are there, and otherwise \<open>missingFromPartial\<close> is
  set to the one byte that is missing. A three-byte character is never decoded here, only
  \<open>missingFromPartial\<close> is set to what is missing, which is one or two bytes. In both partial cases
  the loop ends, leaving the partial bytes unprocessed.
\<close>

function slow_decode :: "nat \<Rightarrow> nat \<Rightarrow> read_state \<Rightarrow> read_state option" where
  "slow_decode index remaining state =
    (if index < remaining
     then
       (let lead = window state ! offset state;
            top = lead_top lead
        in
          if top < 8
          then slow_decode (index + 1) remaining
                 (state\<lparr>decoded := decoded state @ [one_byte_char lead], offset := offset state + 1\<rparr>)
          else if top = 12 \<or> top = 13
          then
            (let still_missing = 2 - (remaining - index) in
              if still_missing = 0
              then slow_decode (index + 2) remaining
                     (state\<lparr>decoded := decoded state
                                       @ [two_byte_char lead (window state ! (offset state + 1))],
                              offset := offset state + 2, missing := 0\<rparr>)
              else slow_decode (index + 2) remaining (state\<lparr>missing := still_missing\<rparr>))
          else if top = 14
          then slow_decode (index + 2) remaining (state\<lparr>missing := 3 - (remaining - index)\<rparr>)
          else None)
     else Some state)"
  by pat_completeness auto
termination
  by (relation "measure (\<lambda>(index, remaining, state). remaining - index)") auto

subsection \<open>One pass of the outer loop\<close>

text \<open>
  One iteration of \<open>for (; charsOffset < charCount;)\<close>. It works out the fewest bytes the rest of the
  string can occupy (\<open>minRemainingBytes\<close>: one per remaining character, or the missing bytes of the
  partial character plus one per other character), compacts the partial bytes to the front of the
  buffer if there is not room, reads at most that many bytes, and then decodes.
\<close>

definition decode_buffer :: "read_state \<Rightarrow> read_state option" where
  "decode_buffer state =
    (case fast_decode state of
      None \<Rightarrow> None
    | Some state' \<Rightarrow> slow_decode 0 (length (window state') - offset state') state')"

definition min_remaining_bytes :: "nat \<Rightarrow> read_state \<Rightarrow> nat" where
  "min_remaining_bytes char_count state =
    (if 0 < missing state then missing state + (char_count - length (decoded state)) - 1
     else char_count - length (decoded state))"

definition compacts :: "nat \<Rightarrow> read_state \<Rightarrow> bool" where
  "compacts char_count state =
    (buffer_size - length (window state) < min_remaining_bytes char_count state \<and> 0 < offset state)"

definition bytes_to_read :: "nat \<Rightarrow> read_state \<Rightarrow> nat" where
  "bytes_to_read char_count state =
    (let buffer_free = buffer_size - length (window state);
         min_remaining = min_remaining_bytes char_count state
     in
       if buffer_free < min_remaining
       then (if 0 < offset state then min (buffer_free + offset state) min_remaining else buffer_free)
       else min_remaining)"

text \<open>
  The state after the bytes are read: the partial bytes moved to the front of the buffer if it was
  compacted, the bytes appended, and \<open>missingFromPartial\<close> reset.
\<close>

definition refill :: "nat \<Rightarrow> read_state \<Rightarrow> read_state" where
  "refill char_count state =
    state\<lparr>window := (if compacts char_count state then drop (offset state) (window state)
                      else window state)
                     @ take (bytes_to_read char_count state) (rest_of_stream state),
           offset := (if compacts char_count state then 0 else offset state),
           missing := 0,
           rest_of_stream := drop (bytes_to_read char_count state) (rest_of_stream state)\<rparr>"

definition read_iteration :: "nat \<Rightarrow> read_state \<Rightarrow> read_state option" where
  "read_iteration char_count state =
    (if length (rest_of_stream state) < bytes_to_read char_count state then None
     else decode_buffer (refill char_count state))"

text \<open>
  The whole method. The loop need not terminate in general, so it is given fuel: \<open>Out_of_fuel\<close> says
  nothing. When it finishes the result is the first \<open>charCount\<close> characters decoded
  (\<open>new String(charBuffer, 0, charCount)\<close>) and the stream after the bytes it read.
\<close>

datatype read_string_result = Failed | Out_of_fuel | Done "char16 list" "byte list"

primrec read_string_loop :: "nat \<Rightarrow> nat \<Rightarrow> read_state \<Rightarrow> read_string_result" where
  "read_string_loop 0 char_count state = Out_of_fuel"
| "read_string_loop (Suc fuel) char_count state =
    (if length (decoded state) < char_count
     then
       (case read_iteration char_count state of
         None \<Rightarrow> Failed
       | Some state' \<Rightarrow> read_string_loop fuel char_count state')
     else Done (take char_count (decoded state)) (rest_of_stream state))"

definition do_read_string :: "nat \<Rightarrow> nat \<Rightarrow> byte list \<Rightarrow> read_string_result" where
  "do_read_string fuel char_count bytes =
    read_string_loop fuel char_count
      \<lparr>decoded = [], window = [], offset = 0, missing = 0, rest_of_stream = bytes\<rparr>"


subsection \<open>Checks against the character-by-character decoder\<close>

text \<open>
  Before proving anything about the loop, these check it on concrete strings: the loop and
  \<open>decode_chars\<close> must agree, including on the bytes left on the stream, for strings whose characters
  straddle the end of the buffer at every alignment, for strings of each kind of character, and for a
  string that is one three-byte character (which needs two refills to complete).
\<close>

definition agrees :: "char16 list \<Rightarrow> bool" where
  "agrees chars =
    (let bytes = concat (map char_utf8 chars) @ [1, 2, 3] in
      do_read_string 500 (length chars) bytes = Done chars [1, 2, 3]
      \<and> decode_chars (length chars) bytes = Some (chars, [1, 2, 3]))"

lemma single_three_byte: "agrees [0x20AC]"
  unfolding agrees_def by eval

lemma single_two_byte: "agrees [0xE9]"
  unfolding agrees_def by eval

lemma short_mixed: "agrees [0x61, 0xE9, 0x20AC, 0x62, 0x20AC, 0x20AC, 0xE9]"
  unfolding agrees_def by eval

lemma three_byte_runs: "\<forall>count \<in> set [1 ..< 12]. agrees (replicate count 0x20AC)"
  unfolding agrees_def by eval

lemma two_byte_runs: "\<forall>count \<in> set [1 ..< 12]. agrees (replicate count 0xE9)"
  unfolding agrees_def by eval

text \<open>
  A three-byte, a two-byte and another three-byte character after \<open>padding\<close> one-byte ones, for
  every padding that puts a character boundary within a few bytes of the end of the 1024-byte buffer.
\<close>

lemma around_buffer_end:
  "\<forall>padding \<in> set [1015 ..< 1030].
    agrees (replicate padding 0x61 @ [0x20AC, 0xE9, 0x20AC, 0x62])"
  unfolding agrees_def by eval

lemma around_buffer_end_two_byte:
  "\<forall>padding \<in> set [1015 ..< 1030].
    agrees (replicate padding 0x61 @ [0xE9, 0xE9, 0xE9])"
  unfolding agrees_def by eval

lemma several_buffers: "agrees (replicate 700 0x20AC @ replicate 500 0xE9 @ [0x61])"
  unfolding agrees_def by eval


section \<open>The loop computes the character-by-character decoding\<close>

subsection \<open>A greedy decoder\<close>

text \<open>
  \<open>greedy bytes\<close> decodes as many whole characters as it can from the front of \<open>bytes\<close>. It returns
  the characters, the bytes left over (a partial character, if the bytes end part-way through one), and
  whether it hit a lead byte that cannot start a character.
\<close>

definition lead_length :: "byte \<Rightarrow> nat option" where
  "lead_length lead =
    (let top = lead_top lead in
      if top < 8 then Some 1 else if top = 12 \<or> top = 13 then Some 2 else if top = 14 then Some 3
      else None)"

definition head_char :: "nat \<Rightarrow> byte \<Rightarrow> byte list \<Rightarrow> char16" where
  "head_char char_width lead tail =
    (if char_width = 1 then one_byte_char lead
     else if char_width = 2 then two_byte_char lead (tail ! 0)
     else three_byte_char lead (tail ! 0) (tail ! 1))"

datatype greedy_result = Greedy "char16 list" "byte list" bool

lemma lead_length_bounds: "lead_length lead = Some width \<Longrightarrow> 1 \<le> width \<and> width \<le> 3"
  unfolding lead_length_def Let_def by (auto split: if_splits)

function greedy :: "byte list \<Rightarrow> greedy_result" where
  "greedy [] = Greedy [] [] False"
| "greedy (lead # rest) =
    (case lead_length lead of
      None \<Rightarrow> Greedy [] [] True
    | Some width \<Rightarrow>
        (if width - 1 \<le> length rest
         then
           (case greedy (drop (width - 1) rest) of
             Greedy chars left failed \<Rightarrow> Greedy (head_char width lead rest # chars) left failed)
         else Greedy [] (lead # rest) False))"
  by pat_completeness auto
termination
  by (relation "measure length") (auto dest: lead_length_bounds)


lemma greedy_cons:
  "greedy (lead # rest) =
    (case lead_length lead of
      None \<Rightarrow> Greedy [] [] True
    | Some width \<Rightarrow>
        (if width - 1 \<le> length rest
         then
           (case greedy (drop (width - 1) rest) of
             Greedy chars left failed \<Rightarrow> Greedy (head_char width lead rest # chars) left failed)
         else Greedy [] (lead # rest) False))"
  by (rule greedy.simps(2))

text \<open>Every character, and a partial character or invalid byte, takes at least one byte.\<close>

lemma greedy_count:
  assumes "greedy bytes = Greedy chars left failed"
  shows "length chars + (if failed then 1 else if left = [] then 0 else 1) \<le> length bytes"
  using assms
proof (induction bytes arbitrary: chars left failed rule: length_induct)
  case (1 bytes)
  show ?case
  proof (cases bytes)
    case Nil
    then show ?thesis
      using 1(2) by simp
  next
    case (Cons lead rest)
    show ?thesis
    proof (cases "lead_length lead")
      case None
      then show ?thesis
        using 1(2) Cons by (simp add: greedy_cons)
    next
      case (Some width)
      note bounds = lead_length_bounds[OF Some]
      show ?thesis
      proof (cases "width - 1 \<le> length rest")
        case enough: True
        obtain chars' left' failed' where inner: "greedy (drop (width - 1) rest) = Greedy chars' left' failed'"
          by (cases "greedy (drop (width - 1) rest)")
        have shorter: "length (drop (width - 1) rest) < length bytes"
          using Cons bounds by simp
        have "length chars' + (if failed' then 1 else if left' = [] then 0 else 1)
            \<le> length (drop (width - 1) rest)"
          using 1(1) shorter inner by blast
        then have inner_count: "length chars' + (if failed' then 1 else if left' = [] then 0 else 1)
            + (width - 1) \<le> length rest"
          using enough by simp
        have result: "chars = head_char width lead rest # chars'" "left = left'" "failed = failed'"
          using 1(2) Cons Some enough inner by (auto simp: greedy_cons)
        show ?thesis
          using Cons result inner_count
          by (cases failed'; cases "left' = []") simp_all
      next
        case short: False
        then show ?thesis
          using 1(2) Cons Some by (auto simp: greedy_cons)
      qed
    qed
  qed
qed

text \<open>
  What is left over is a suffix of the input, and is either nothing or a partial character: a valid
  lead byte followed by fewer bytes than that lead byte needs. So it is at most two bytes.
\<close>

lemma greedy_left:
  assumes "greedy bytes = Greedy chars left failed"
  shows "(failed \<longrightarrow> left = [])
    \<and> (\<not> failed \<longrightarrow> (\<exists>prefix. bytes = prefix @ left))
    \<and> (\<not> failed \<and> left \<noteq> [] \<longrightarrow> (\<exists>width. lead_length (hd left) = Some width \<and> length left < width))"
  using assms
proof (induction bytes arbitrary: chars left failed rule: length_induct)
  case (1 bytes)
  show ?case
  proof (cases bytes)
    case Nil
    then show ?thesis
      using 1(2) by simp
  next
    case (Cons lead rest)
    show ?thesis
    proof (cases "lead_length lead")
      case None
      then show ?thesis
        using 1(2) Cons by (simp add: greedy_cons)
    next
      case (Some width)
      note bounds = lead_length_bounds[OF Some]
      show ?thesis
      proof (cases "width - 1 \<le> length rest")
        case enough: True
        obtain chars' left' failed' where inner: "greedy (drop (width - 1) rest) = Greedy chars' left' failed'"
          by (cases "greedy (drop (width - 1) rest)")
        have shorter: "length (drop (width - 1) rest) < length bytes"
          using Cons bounds by simp
        have IH: "(failed' \<longrightarrow> left' = [])
            \<and> (\<not> failed' \<longrightarrow> (\<exists>prefix. drop (width - 1) rest = prefix @ left'))
            \<and> (\<not> failed' \<and> left' \<noteq> [] \<longrightarrow>
                (\<exists>width'. lead_length (hd left') = Some width' \<and> length left' < width'))"
          using 1(1) shorter inner by blast
        have result: "left = left'" "failed = failed'"
          using 1(2) Cons Some enough inner by (auto simp: greedy_cons)
        have "\<not> failed' \<longrightarrow> (\<exists>prefix. bytes = prefix @ left')"
        proof
          assume "\<not> failed'"
          with IH obtain prefix where "drop (width - 1) rest = prefix @ left'"
            by blast
          then have "bytes = (lead # take (width - 1) rest @ prefix) @ left'"
            using Cons by (metis append_Cons append_assoc append_take_drop_id)
          then show "\<exists>prefix. bytes = prefix @ left'"
            by blast
        qed
        then show ?thesis
          using IH result by simp
      next
        case short: False
        then show ?thesis
          using 1(2) Cons Some bounds by (auto simp: greedy_cons)
      qed
    qed
  qed
qed


subsection \<open>The greedy decoder against the character-by-character decoder\<close>

lemma decode_char_head:
  assumes "lead_length lead = Some width" "width - 1 \<le> length rest"
  shows "decode_char (lead # rest @ ys) = Some (head_char width lead rest, drop (width - 1) rest @ ys)"
proof -
  consider "lead_top lead < 8" | "lead_top lead = 12 \<or> lead_top lead = 13" | "lead_top lead = 14"
    using assms(1) unfolding lead_length_def Let_def by (auto split: if_splits)
  then show ?thesis
  proof cases
    case 1
    then have "width = 1"
      using assms(1) unfolding lead_length_def Let_def by simp
    with 1 show ?thesis
      by (simp add: lead_top_def head_char_def one_byte_char_def)
  next
    case 2
    then have width: "width = 2"
      using assms(1) unfolding lead_length_def Let_def by (auto simp: word_less_nat_alt)
    with assms(2) obtain next_byte extra where rest: "rest = next_byte # extra"
      by (cases rest) auto
    from 2 width rest show ?thesis
      by (auto simp: lead_top_def head_char_def two_byte_char_def word_less_nat_alt)
  next
    case 3
    then have width: "width = 3"
      using assms(1) unfolding lead_length_def Let_def by (auto simp: word_less_nat_alt)
    with assms(2) obtain next_byte next_byte' extra where rest: "rest = next_byte # next_byte' # extra"
      by (cases rest; cases "tl rest") auto
    from 3 width rest show ?thesis
      by (auto simp: lead_top_def head_char_def three_byte_char_def word_less_nat_alt)
  qed
qed

lemma decode_char_invalid:
  assumes "lead_length lead = None"
  shows "decode_char (lead # extra) = None"
  using assms unfolding lead_length_def Let_def lead_top_def
  by (auto simp: word_less_nat_alt split: if_splits)

lemma map_option_pair_id: "map_option (\<lambda>(extra, rest). ([] @ extra, rest)) result = result"
  by (cases result) auto

lemma greedy_spec:
  assumes "greedy bytes = Greedy chars left False" "length chars \<le> count"
  shows "decode_chars count (bytes @ ys)
    = map_option (\<lambda>(extra, rest). (chars @ extra, rest)) (decode_chars (count - length chars) (left @ ys))"
  using assms
proof (induction bytes arbitrary: chars left count rule: length_induct)
  case (1 bytes)
  show ?case
  proof (cases bytes)
    case Nil
    then show ?thesis
      using 1(2) by (simp add: map_option_pair_id option.map_ident)
  next
    case (Cons lead rest)
    show ?thesis
    proof (cases "lead_length lead")
      case None
      then show ?thesis
        using 1(2) Cons by (simp add: greedy_cons)
    next
      case (Some width)
      note bounds = lead_length_bounds[OF Some]
      show ?thesis
      proof (cases "width - 1 \<le> length rest")
        case short: False
        then have "chars = []" "left = bytes"
          using 1(2) Cons Some by (auto simp: greedy_cons)
        then show ?thesis
          by (simp add: map_option_pair_id option.map_ident)
      next
        case enough: True
        obtain chars' left' failed' where inner: "greedy (drop (width - 1) rest) = Greedy chars' left' failed'"
          by (cases "greedy (drop (width - 1) rest)")
        have result: "chars = head_char width lead rest # chars'" "left = left'" "failed' = False"
          using 1(2) Cons Some enough inner by (auto simp: greedy_cons)
        then obtain count' where count: "count = Suc count'" "length chars' \<le> count'"
          using 1(3) by (cases count) auto
        have shorter: "length (drop (width - 1) rest) < length bytes"
          using Cons bounds by simp
        have IH: "decode_chars count' (drop (width - 1) rest @ ys)
            = map_option (\<lambda>(extra, rest). (chars' @ extra, rest))
                (decode_chars (count' - length chars') (left' @ ys))"
          using 1(1) shorter inner result(3) count(2) by blast
        show ?thesis
          using Cons count result IH decode_char_head[OF Some enough, of ys]
          by (cases "decode_chars (count' - length chars') (left' @ ys)") auto
      qed
    qed
  qed
qed

lemma greedy_failed_spec:
  assumes "greedy bytes = Greedy chars left True" "length chars < count"
  shows "decode_chars count (bytes @ ys) = None"
  using assms
proof (induction bytes arbitrary: chars left count rule: length_induct)
  case (1 bytes)
  show ?case
  proof (cases bytes)
    case Nil
    then show ?thesis
      using 1(2) by simp
  next
    case (Cons lead rest)
    show ?thesis
    proof (cases "lead_length lead")
      case None
      then have "chars = []"
        using 1(2) Cons by (simp add: greedy_cons)
      then obtain count' where "count = Suc count'"
        using 1(3) by (cases count) auto
      then show ?thesis
        using Cons None decode_char_invalid by simp
    next
      case (Some width)
      note bounds = lead_length_bounds[OF Some]
      show ?thesis
      proof (cases "width - 1 \<le> length rest")
        case short: False
        then show ?thesis
          using 1(2) Cons Some by (auto simp: greedy_cons)
      next
        case enough: True
        obtain chars' left' failed' where inner: "greedy (drop (width - 1) rest) = Greedy chars' left' failed'"
          by (cases "greedy (drop (width - 1) rest)")
        have result: "chars = head_char width lead rest # chars'" "left = left'" "failed' = True"
          using 1(2) Cons Some enough inner by (auto simp: greedy_cons)
        then obtain count' where count: "count = Suc count'" "length chars' < count'"
          using 1(3) by (cases count) auto
        have shorter: "length (drop (width - 1) rest) < length bytes"
          using Cons bounds by simp
        have "decode_chars count' (drop (width - 1) rest @ ys) = None"
          using 1(1) shorter inner result(3) count(2) by blast
        then show ?thesis
          using Cons count decode_char_head[OF Some enough, of ys] by simp
      qed
    qed
  qed
qed


subsection \<open>The fast loop and slow tail are the greedy decoder\<close>

definition unprocessed :: "read_state \<Rightarrow> byte list" where
  "unprocessed state = drop (offset state) (window state)"

definition pending_missing :: "byte list \<Rightarrow> nat" where
  "pending_missing left =
    (case lead_length (hd left) of Some width \<Rightarrow> width - length left | None \<Rightarrow> 0)"

lemma lead_cases:
  obtains (one) "lead_length lead = Some 1" "lead_top lead < 8"
  | (two) "lead_length lead = Some 2" "\<not> lead_top lead < 8" "lead_top lead = 12 \<or> lead_top lead = 13"
  | (three) "lead_length lead = Some 3" "\<not> lead_top lead < 8" "\<not> (lead_top lead = 12 \<or> lead_top lead = 13)"
      "lead_top lead = 14"
  | (invalid) "lead_length lead = None" "\<not> lead_top lead < 8"
      "\<not> (lead_top lead = 12 \<or> lead_top lead = 13)" "lead_top lead \<noteq> 14"
  unfolding lead_length_def Let_def by (auto split: if_splits)

lemma fast_decode_unfold:
  assumes "offset state + 2 < length (window state)"
  shows "fast_decode state =
    (case lead_length (window state ! offset state) of
      None \<Rightarrow> None
    | Some width \<Rightarrow>
        fast_decode (state\<lparr>decoded := decoded state
                              @ [head_char width (window state ! offset state)
                                   (drop (offset state + 1) (window state))],
                         offset := offset state + width\<rparr>))"
proof -
  let ?lead = "window state ! offset state"
  have next1: "drop (offset state + 1) (window state) ! 0 = window state ! (offset state + 1)"
    using assms by (simp add: nth_drop)
  have next2: "drop (offset state + 1) (window state) ! 1 = window state ! (offset state + 2)"
    using assms by (simp add: nth_drop)
  show ?thesis
    by (cases rule: lead_cases[of ?lead])
      (use fast_decode.simps[of state] assms in
        \<open>simp_all del: fast_decode.simps add: head_char_def next1 next2\<close>)
qed


definition apply_greedy :: "read_state \<Rightarrow> greedy_result \<Rightarrow> read_state option" where
  "apply_greedy state result =
    (case result of
      Greedy chars left failed \<Rightarrow>
        (if failed then None
         else
           Some (state\<lparr>decoded := decoded state @ chars,
                       offset := length (window state) - length left,
                       missing := (if left = [] then missing state else pending_missing left)\<rparr>)))"

lemma unprocessed_cons:
  assumes "offset state < length (window state)"
  shows "unprocessed state = window state ! offset state # drop (Suc (offset state)) (window state)"
  using assms unfolding unprocessed_def by (rule Cons_nth_drop_Suc[symmetric])

lemma slow_tail_empty:
  assumes "length (window state) = offset state"
  shows "slow_decode 0 (length (window state) - offset state) state
    = apply_greedy state (greedy (unprocessed state))"
proof -
  have "unprocessed state = []"
    using assms by (simp add: unprocessed_def)
  then show ?thesis
    using assms by (simp add: apply_greedy_def slow_decode.simps greedy.simps)
qed

lemma slow_tail_one:
  assumes "length (window state) = offset state + 1"
  shows "slow_decode 0 (length (window state) - offset state) state
    = apply_greedy state (greedy (unprocessed state))"
proof -
  have un: "unprocessed state = [window state ! offset state]"
    using unprocessed_cons[of state] assms by simp
  show ?thesis
    by (cases rule: lead_cases[of "window state ! offset state"])
      (simp_all add: un apply_greedy_def slow_decode.simps greedy_cons head_char_def pending_missing_def
        assms)
qed


lemma slow_tail_two:
  assumes "length (window state) = offset state + 2" "missing state = 0"
  shows "slow_decode 0 (length (window state) - offset state) state
    = apply_greedy state (greedy (unprocessed state))"
proof -
  have un: "unprocessed state = [window state ! offset state, window state ! (offset state + 1)]"
  proof -
    have "drop (Suc (offset state)) (window state) = [window state ! (offset state + 1)]"
      using assms Cons_nth_drop_Suc[of "offset state + 1" "window state"] by simp
    then show ?thesis
      using unprocessed_cons[of state] assms by simp
  qed
  show ?thesis
    by (cases rule: lead_cases[of "window state ! offset state"];
        cases rule: lead_cases[of "window state ! (offset state + 1)"])
      (simp_all add: un apply_greedy_def slow_decode.simps greedy_cons head_char_def
        pending_missing_def assms)
qed

lemma slow_tail:
  assumes "offset state \<le> length (window state)" "length (window state) - offset state \<le> 2"
    "missing state = 0"
  shows "slow_decode 0 (length (window state) - offset state) state
    = apply_greedy state (greedy (unprocessed state))"
proof -
  consider "length (window state) = offset state" | "length (window state) = offset state + 1"
    | "length (window state) = offset state + 2"
    using assms(1,2) by linarith
  then show ?thesis
  proof cases
    case 1
    then show ?thesis
      by (rule slow_tail_empty)
  next
    case 2
    then show ?thesis
      by (rule slow_tail_one)
  next
    case 3
    then show ?thesis
      using assms(3) by (rule slow_tail_two)
  qed
qed


theorem decode_buffer_greedy:
  assumes "offset state \<le> length (window state)" "missing state = 0"
  shows "decode_buffer state = apply_greedy state (greedy (unprocessed state))"
  using assms
proof (induction "length (window state) - offset state" arbitrary: state rule: less_induct)
  case less
  show ?case
  proof (cases "offset state + 2 < length (window state)")
    case small: False
    then have "fast_decode state = Some state"
      by (simp add: fast_decode.simps)
    then show ?thesis
      using small less.prems slow_tail by (simp add: decode_buffer_def)
  next
    case large: True
    let ?lead = "window state ! offset state"
    let ?rest = "drop (offset state + 1) (window state)"
    have un: "unprocessed state = ?lead # ?rest"
      using large unprocessed_cons[of state] by simp
    show ?thesis
    proof (cases "lead_length ?lead")
      case None
      have "fast_decode state = None"
        by (subst fast_decode_unfold[OF large]) (simp add: None)
      then show ?thesis
        using un None by (simp add: decode_buffer_def apply_greedy_def greedy_cons)
    next
      case (Some width)
      note bounds = lead_length_bounds[OF Some]
      let ?next = "state\<lparr>decoded := decoded state @ [head_char width ?lead ?rest],
                         offset := offset state + width\<rparr>"
      have enough: "width - 1 \<le> length ?rest"
        using large bounds by (simp only: length_drop) arith
      have index: "offset state + width = (width - 1) + (offset state + 1)"
        using bounds by arith
      have next_un: "unprocessed ?next = drop (width - 1) ?rest"
        by (simp add: unprocessed_def drop_drop index)
      have valid: "offset ?next \<le> length (window ?next)"
        using large bounds by simp
      have smaller: "length (window ?next) - offset ?next < length (window state) - offset state"
        using large bounds by simp arith
      have IH: "decode_buffer ?next = apply_greedy ?next (greedy (unprocessed ?next))"
        using less.hyps[OF smaller valid] less.prems(2) by simp
      have "fast_decode state = fast_decode ?next"
        by (subst fast_decode_unfold[OF large]) (simp add: Some)
      then have "decode_buffer state = decode_buffer ?next"
        by (simp add: decode_buffer_def)
      then show ?thesis
        using IH next_un Some enough un
        by (cases "greedy (drop (width - 1) ?rest)")
          (simp add: apply_greedy_def greedy_cons)
    qed
  qed
qed


section \<open>The invariant of the outer loop\<close>

subsection \<open>Lower bounds on the bytes the character-by-character decoder needs\<close>

lemma decode_char_some:
  assumes "decode_char (lead # tail) = Some (char, after)"
  shows "\<exists>width. lead_length lead = Some width \<and> width - 1 \<le> length tail \<and> after = drop (width - 1) tail"
proof (cases rule: lead_cases[of lead])
  case one
  with assms show ?thesis
    by (auto simp: lead_top_def)
next
  case two
  with assms show ?thesis
    by (cases tail) (auto simp: lead_top_def word_less_nat_alt)
next
  case three
  with assms show ?thesis
    by (cases tail; cases "tl tail") (auto simp: lead_top_def word_less_nat_alt)
next
  case invalid
  with assms show ?thesis
    using decode_char_invalid by simp
qed

lemma decode_chars_consumed:
  assumes "decode_chars count bytes = Some (chars, after)"
  shows "length chars = count \<and> length after + count \<le> length bytes"
  using assms
proof (induction count arbitrary: bytes chars after)
  case 0
  then show ?case
    by simp
next
  case (Suc count)
  then obtain lead tail where bytes: "bytes = lead # tail"
    by (cases bytes) auto
  then obtain char' after' where first: "decode_char (lead # tail) = Some (char', after')"
    using Suc.prems by (cases "decode_char (lead # tail)") auto
  from decode_char_some[OF first] obtain width
    where width: "lead_length lead = Some width" "width - 1 \<le> length tail" "after' = drop (width - 1) tail"
    by blast
  obtain chars' where rest: "decode_chars count after' = Some (chars', after)" "chars = char' # chars'"
    using Suc.prems bytes first by (cases "decode_chars count after'") auto
  have "length chars' = count" "length after + count \<le> length after'"
    using Suc.IH[OF rest(1)] by auto
  then show ?case
    using rest(2) width bytes lead_length_bounds[OF width(1)] by simp arith
qed

text \<open>
  If the first character takes \<open>width\<close> bytes, the whole decoding takes at least \<open>width\<close> bytes for it and
  one for each of the others.
\<close>

lemma decode_chars_consumed_first:
  assumes "decode_chars (Suc count) (lead # tail) = Some (chars, after)"
    "lead_length lead = Some width"
  shows "length after + width + count \<le> length tail + 1"
proof -
  obtain char' after' where first: "decode_char (lead # tail) = Some (char', after')"
    using assms(1) by (cases "decode_char (lead # tail)") auto
  from decode_char_some[OF first] assms(2)
  have width': "width - 1 \<le> length tail" "after' = drop (width - 1) tail"
    by auto
  obtain chars' where rest: "decode_chars count after' = Some (chars', after)"
    using assms(1) first by (cases "decode_chars count after'") auto
  have "length after + count \<le> length after'"
    using decode_chars_consumed[OF rest] by simp
  then show ?thesis
    using width' lead_length_bounds[OF assms(2)] by simp
qed


subsection \<open>The invariant\<close>

text \<open>
  At the start of each pass: no more characters than asked for have been decoded; what the
  character-by-character decoder would produce from the original bytes is what has been decoded so far,
  followed by what it would produce from the unprocessed bytes and the stream; at most two bytes are
  unprocessed (the real code copies only two to the front of the buffer); and if any bytes are
  unprocessed they are the start of a character that is not yet complete, \<open>missingFromPartial\<close> is
  the number of bytes it lacks, and that character is one of those still to decode.
\<close>

definition read_invariant :: "nat \<Rightarrow> byte list \<Rightarrow> read_state \<Rightarrow> bool" where
  "read_invariant char_count bytes state \<longleftrightarrow>
    length (decoded state) \<le> char_count
    \<and> decode_chars char_count bytes
        = map_option (\<lambda>(chars, after). (decoded state @ chars, after))
            (decode_chars (char_count - length (decoded state))
               (unprocessed state @ rest_of_stream state))
    \<and> offset state \<le> length (window state)
    \<and> length (unprocessed state) \<le> 2
    \<and> (case unprocessed state of
         [] \<Rightarrow> missing state = 0
       | lead # _ \<Rightarrow>
           (\<exists>width. lead_length lead = Some width \<and> length (unprocessed state) < width
                    \<and> missing state = width - length (unprocessed state))
           \<and> length (decoded state) < char_count)"

lemma read_invariant_initial:
  "read_invariant char_count bytes
    \<lparr>decoded = [], window = [], offset = 0, missing = 0, rest_of_stream = bytes\<rparr>"
  by (simp add: read_invariant_def unprocessed_def map_option_pair_id option.map_ident option.map_id)

text \<open>
  The bytes read in one pass hold no more characters than the string has left. This is why the loop
  never decodes past the end of the string and never reads beyond it.
\<close>

lemma count_bound:
  assumes "greedy (unprocessed_bytes @ fresh_bytes) = Greedy chars left failed" "1 \<le> remaining_chars"
    and "unprocessed_bytes = [] \<and> length fresh_bytes \<le> remaining_chars
      \<or> (\<exists>lead rest width. unprocessed_bytes = lead # rest \<and> lead_length lead = Some width
          \<and> length unprocessed_bytes < width
          \<and> length fresh_bytes \<le> (width - length unprocessed_bytes) + remaining_chars - 1)"
  shows "length chars + (if failed then 1 else if left = [] then 0 else 1) \<le> remaining_chars"
  using assms(3)
proof
  assume "unprocessed_bytes = [] \<and> length fresh_bytes \<le> remaining_chars"
  then show ?thesis
    using greedy_count[of "unprocessed_bytes @ fresh_bytes" chars left failed] assms(1) by simp
next
  assume "\<exists>lead rest width. unprocessed_bytes = lead # rest \<and> lead_length lead = Some width
      \<and> length unprocessed_bytes < width
      \<and> length fresh_bytes \<le> (width - length unprocessed_bytes) + remaining_chars - 1"
  then obtain lead rest width where partial: "unprocessed_bytes = lead # rest"
    "lead_length lead = Some width" "length unprocessed_bytes < width"
    "length fresh_bytes \<le> (width - length unprocessed_bytes) + remaining_chars - 1"
    by blast
  note bounds = lead_length_bounds[OF partial(2)]
  have combined: "unprocessed_bytes @ fresh_bytes = lead # (rest @ fresh_bytes)"
    using partial(1) by simp
  show ?thesis
  proof (cases "width - 1 \<le> length (rest @ fresh_bytes)")
    case short: False
    have whole: "greedy (lead # (rest @ fresh_bytes)) = Greedy chars left failed"
      using assms(1) by (simp only: combined)
    have "greedy (lead # (rest @ fresh_bytes)) = Greedy [] (lead # (rest @ fresh_bytes)) False"
      using partial(2) short by (simp add: greedy_cons)
    then have "Greedy chars left failed = Greedy [] (lead # (rest @ fresh_bytes)) False"
      using whole by simp
    then have "chars = []" "failed = False" "left \<noteq> []"
      by simp_all
    then show ?thesis
      using assms(2) by simp
  next
    case enough: True
    obtain chars' left' failed' where inner:
      "greedy (drop (width - 1) (rest @ fresh_bytes)) = Greedy chars' left' failed'"
      by (cases "greedy (drop (width - 1) (rest @ fresh_bytes))")
    have whole: "greedy (lead # (rest @ fresh_bytes)) = Greedy chars left failed"
      using assms(1) by (simp only: combined)
    have "greedy (lead # (rest @ fresh_bytes))
        = Greedy (head_char width lead (rest @ fresh_bytes) # chars') left' failed'"
      using partial(2) enough inner by (simp add: greedy_cons)
    then have "Greedy chars left failed
        = Greedy (head_char width lead (rest @ fresh_bytes) # chars') left' failed'"
      using whole by simp
    then have result: "chars = head_char width lead (rest @ fresh_bytes) # chars'" "left = left'"
      "failed = failed'"
      by simp_all
    have inner_count: "length chars' + (if failed' then 1 else if left' = [] then 0 else 1)
        \<le> length (drop (width - 1) (rest @ fresh_bytes))"
      using greedy_count[OF inner] .
    have "length (drop (width - 1) (rest @ fresh_bytes)) \<le> remaining_chars - 1"
      using partial enough by (simp add: length_drop)
    then show ?thesis
      using result inner_count assms(2)
      by (cases failed'; cases "left' = []"; simp only: if_True if_False length_Cons; arith)
  qed
qed


subsection \<open>What one pass reads\<close>

lemma min_remaining_bytes_positive:
  assumes "read_invariant char_count bytes state" "length (decoded state) < char_count"
  shows "1 \<le> min_remaining_bytes char_count state"
  using assms by (auto simp: min_remaining_bytes_def)

lemma bytes_to_read_le: "bytes_to_read char_count state \<le> min_remaining_bytes char_count state"
  unfolding bytes_to_read_def Let_def by (auto simp: min_def)

lemma bytes_to_read_positive:
  assumes "read_invariant char_count bytes state" "length (decoded state) < char_count"
  shows "1 \<le> bytes_to_read char_count state"
proof -
  have positive: "1 \<le> min_remaining_bytes char_count state"
    using min_remaining_bytes_positive[OF assms] .
  have small: "length (window state) - offset state \<le> 2"
    using assms(1) by (simp add: read_invariant_def unprocessed_def)
  have within: "offset state \<le> length (window state)"
    using assms(1) by (simp add: read_invariant_def)
  show ?thesis
  proof (cases "buffer_size - length (window state) < min_remaining_bytes char_count state")
    case full: True
    show ?thesis
    proof (cases "0 < offset state")
      case True
      then show ?thesis
        using full positive unfolding bytes_to_read_def Let_def by (auto simp: min_def)
    next
      case False
      then have "length (window state) \<le> 2"
        using small within by simp
      then show ?thesis
        using full False unfolding bytes_to_read_def Let_def buffer_size_def by simp
    qed
  next
    case room: False
    then show ?thesis
      using positive unfolding bytes_to_read_def Let_def by simp
  qed
qed

lemma refill_fields:
  assumes "offset state \<le> length (window state)"
  shows "unprocessed (refill char_count state)
      = unprocessed state @ take (bytes_to_read char_count state) (rest_of_stream state)"
    "offset (refill char_count state) \<le> length (window (refill char_count state))"
    "missing (refill char_count state) = 0"
    "decoded (refill char_count state) = decoded state"
    "rest_of_stream (refill char_count state)
      = drop (bytes_to_read char_count state) (rest_of_stream state)"
proof -
  show "unprocessed (refill char_count state)
      = unprocessed state @ take (bytes_to_read char_count state) (rest_of_stream state)"
    using assms by (cases "compacts char_count state") (simp_all add: refill_def unprocessed_def)
  show "offset (refill char_count state) \<le> length (window (refill char_count state))"
    using assms by (cases "compacts char_count state") (simp_all add: refill_def)
  show "missing (refill char_count state) = 0" "decoded (refill char_count state) = decoded state"
    "rest_of_stream (refill char_count state)
      = drop (bytes_to_read char_count state) (rest_of_stream state)"
    by (simp_all add: refill_def)
qed


subsection \<open>One pass preserves the invariant\<close>

text \<open>
  If a pass would read more bytes than the stream has, the character-by-character decoder fails as
  well: it needs at least as many bytes as the pass asked for.
\<close>

lemma read_eof_fails:
  assumes "read_invariant char_count bytes state" "length (decoded state) < char_count"
    "length (rest_of_stream state) < bytes_to_read char_count state"
  shows "decode_chars char_count bytes = None"
proof (rule ccontr)
  assume "decode_chars char_count bytes \<noteq> None"
  then obtain chars after where success:
    "decode_chars (char_count - length (decoded state)) (unprocessed state @ rest_of_stream state)
      = Some (chars, after)"
    using assms(1) unfolding read_invariant_def
    by (cases "decode_chars (char_count - length (decoded state))
        (unprocessed state @ rest_of_stream state)") auto
  obtain remaining where remaining: "char_count - length (decoded state) = Suc remaining"
    using assms(2) by (metis Suc_diff_Suc diff_Suc_Suc less_imp_Suc_add)
  have limit: "bytes_to_read char_count state \<le> min_remaining_bytes char_count state"
    by (rule bytes_to_read_le)
  show False
  proof (cases "unprocessed state")
    case Nil
    then have "missing state = 0"
      using assms(1) by (simp add: read_invariant_def)
    then have "min_remaining_bytes char_count state = Suc remaining"
      using remaining by (simp add: min_remaining_bytes_def)
    moreover have "length after + Suc remaining \<le> length (rest_of_stream state)"
      using decode_chars_consumed[OF success[unfolded remaining]] Nil by simp
    ultimately show False
      using assms(3) limit by simp
  next
    case (Cons lead tail)
    then obtain width where width: "lead_length lead = Some width"
      "length (unprocessed state) < width" "missing state = width - length (unprocessed state)"
      using assms(1) by (auto simp: read_invariant_def)
    have positive: "0 < missing state"
      using width by simp
    have "min_remaining_bytes char_count state = missing state + Suc remaining - 1"
      using positive remaining by (simp add: min_remaining_bytes_def)
    moreover have "length after + width + remaining \<le> length tail + length (rest_of_stream state) + 1"
      using decode_chars_consumed_first[of remaining lead "tail @ rest_of_stream state" chars after width]
        success[unfolded remaining] width(1) Cons by simp
    ultimately show False
      using assms(3) limit width Cons by simp
  qed
qed

lemma partial_or_empty:
  assumes "read_invariant char_count bytes state" "length (decoded state) < char_count"
  shows "unprocessed state = [] \<and> length (take (bytes_to_read char_count state) (rest_of_stream state))
        \<le> char_count - length (decoded state)
    \<or> (\<exists>lead rest width. unprocessed state = lead # rest \<and> lead_length lead = Some width
        \<and> length (unprocessed state) < width
        \<and> length (take (bytes_to_read char_count state) (rest_of_stream state))
            \<le> (width - length (unprocessed state)) + (char_count - length (decoded state)) - 1)"
proof (cases "unprocessed state")
  case Nil
  then have "missing state = 0"
    using assms(1) by (simp add: read_invariant_def)
  then have "min_remaining_bytes char_count state = char_count - length (decoded state)"
    by (simp add: min_remaining_bytes_def)
  then show ?thesis
    using Nil bytes_to_read_le[of char_count state] by (auto simp: min_def)
next
  case (Cons lead tail)
  then obtain width where width: "lead_length lead = Some width"
    "length (unprocessed state) < width" "missing state = width - length (unprocessed state)"
    using assms(1) by (auto simp: read_invariant_def)
  have "0 < missing state"
    using width by simp
  then have "min_remaining_bytes char_count state
      = (width - length (unprocessed state)) + (char_count - length (decoded state)) - 1"
    using width by (simp add: min_remaining_bytes_def)
  then show ?thesis
    using Cons width bytes_to_read_le[of char_count state] by auto
qed


lemma suffix_of_window:
  assumes "drop start window_bytes = prefix @ left" "start \<le> length window_bytes"
  shows "drop (length window_bytes - length left) window_bytes = left"
proof -
  have "length window_bytes - start = length prefix + length left"
    using assms by (metis length_append length_drop)
  then have "length window_bytes - length left = length prefix + start"
    using assms(2) by arith
  then have "drop (length window_bytes - length left) window_bytes
      = drop (length prefix) (drop start window_bytes)"
    by (simp add: drop_drop)
  also have "\<dots> = left"
    using assms(1) by simp
  finally show ?thesis .
qed

lemma greedy_failed_stops_spec:
  assumes inv: "read_invariant char_count bytes state" "length (decoded state) < char_count"
    and eof: "\<not> length (rest_of_stream state) < bytes_to_read char_count state"
    and failed: "greedy (unprocessed state @ take (bytes_to_read char_count state) (rest_of_stream state))
      = Greedy chars left True"
  shows "decode_chars char_count bytes = None"
proof -
  have bound: "length chars + 1 \<le> char_count - length (decoded state)"
    using count_bound[OF failed _ partial_or_empty[OF inv]] inv(2) by simp
  have whole: "unprocessed state @ rest_of_stream state
      = (unprocessed state @ take (bytes_to_read char_count state) (rest_of_stream state))
        @ drop (bytes_to_read char_count state) (rest_of_stream state)"
    by simp
  have spec_none: "decode_chars (char_count - length (decoded state))
      ((unprocessed state @ take (bytes_to_read char_count state) (rest_of_stream state))
        @ drop (bytes_to_read char_count state) (rest_of_stream state)) = None"
    by (rule greedy_failed_spec[OF failed]) (use bound in simp)
  have "decode_chars (char_count - length (decoded state)) (unprocessed state @ rest_of_stream state) = None"
    by (subst whole) (rule spec_none)
  then show ?thesis
    using inv(1) by (simp add: read_invariant_def)
qed


lemma read_step_success:
  assumes inv: "read_invariant char_count bytes state" "length (decoded state) < char_count"
    and eof: "\<not> length (rest_of_stream state) < bytes_to_read char_count state"
    and ok: "greedy (unprocessed state @ take (bytes_to_read char_count state) (rest_of_stream state))
      = Greedy chars left False"
  shows "read_invariant char_count bytes
      ((refill char_count state)\<lparr>decoded := decoded state @ chars,
          offset := length (window (refill char_count state)) - length left,
          missing := (if left = [] then 0 else pending_missing left)\<rparr>)
    \<and> length (rest_of_stream ((refill char_count state)\<lparr>decoded := decoded state @ chars,
          offset := length (window (refill char_count state)) - length left,
          missing := (if left = [] then 0 else pending_missing left)\<rparr>))
      < length (rest_of_stream state)"
proof -
  let ?refilled = "refill char_count state"
  let ?read = "take (bytes_to_read char_count state) (rest_of_stream state)"
  let ?after = "drop (bytes_to_read char_count state) (rest_of_stream state)"
  let ?remaining = "char_count - length (decoded state)"
  let ?new = "?refilled\<lparr>decoded := decoded state @ chars,
      offset := length (window ?refilled) - length left,
      missing := (if left = [] then 0 else pending_missing left)\<rparr>"
  have within: "offset state \<le> length (window state)"
    using inv(1) by (simp add: read_invariant_def)
  have remaining_positive: "1 \<le> ?remaining"
    using inv(2) by simp
  have count_ok: "length chars + (if left = [] then 0 else 1) \<le> ?remaining"
    using count_bound[OF ok remaining_positive partial_or_empty[OF inv]] by simp
  obtain prefix where prefix: "unprocessed state @ ?read = prefix @ left"
    and left_shape: "left \<noteq> [] \<Longrightarrow> \<exists>width. lead_length (hd left) = Some width \<and> length left < width"
    using greedy_left[OF ok] by blast
  have fields: "unprocessed ?refilled = unprocessed state @ ?read"
    "offset ?refilled \<le> length (window ?refilled)" "missing ?refilled = 0"
    "decoded ?refilled = decoded state" "rest_of_stream ?refilled = ?after"
    using refill_fields[OF within] by blast+
  have left_is_unprocessed: "unprocessed ?new = left"
  proof -
    have "drop (offset ?refilled) (window ?refilled) = prefix @ left"
      using fields(1) prefix by (simp add: unprocessed_def)
    then have "drop (length (window ?refilled) - length left) (window ?refilled) = left"
      by (rule suffix_of_window[OF _ fields(2)])
    moreover have "length (window ?refilled) - length left \<le> length (window ?refilled)"
      by simp
    ultimately show ?thesis
      by (simp add: unprocessed_def)
  qed
  have chars_le: "length chars \<le> ?remaining"
    using count_ok by simp
  have spec: "decode_chars ?remaining (unprocessed state @ rest_of_stream state)
      = map_option (\<lambda>(more, rest). (chars @ more, rest))
          (decode_chars (?remaining - length chars) (left @ ?after))"
  proof -
    have "unprocessed state @ rest_of_stream state = (unprocessed state @ ?read) @ ?after"
      by simp
    moreover have "decode_chars ?remaining ((unprocessed state @ ?read) @ ?after)
        = map_option (\<lambda>(more, rest). (chars @ more, rest))
            (decode_chars (?remaining - length chars) (left @ ?after))"
      using greedy_spec[OF ok chars_le] .
    ultimately show ?thesis
      by simp
  qed
  have remaining_after: "char_count - length (decoded state @ chars) = ?remaining - length chars"
    by simp
  have progress: "length ?after < length (rest_of_stream state)"
    using eof bytes_to_read_positive[OF inv] by simp
  have invariant: "read_invariant char_count bytes ?new"
    unfolding read_invariant_def
  proof (intro conjI)
    show "length (decoded ?new) \<le> char_count"
      using chars_le inv(2) by simp
    show "decode_chars char_count bytes
        = map_option (\<lambda>(chars', after'). (decoded ?new @ chars', after'))
            (decode_chars (char_count - length (decoded ?new)) (unprocessed ?new @ rest_of_stream ?new))"
    proof -
      have "decode_chars char_count bytes
          = map_option (\<lambda>(chars', after'). (decoded state @ chars', after'))
              (decode_chars ?remaining (unprocessed state @ rest_of_stream state))"
        using inv(1) by (simp add: read_invariant_def)
      then show ?thesis
        using spec left_is_unprocessed fields remaining_after
        by (cases "decode_chars (?remaining - length chars) (left @ ?after)")
          (auto split: prod.splits)
    qed
    show "offset ?new \<le> length (window ?new)"
      by simp
    show "length (unprocessed ?new) \<le> 2"
      using left_is_unprocessed left_shape lead_length_bounds by (cases "left = []") fastforce+
    show "case unprocessed ?new of
        [] \<Rightarrow> missing ?new = 0
      | lead # _ \<Rightarrow>
          (\<exists>width. lead_length lead = Some width \<and> length (unprocessed ?new) < width
                   \<and> missing ?new = width - length (unprocessed ?new))
          \<and> length (decoded ?new) < char_count"
    proof (cases "left = []")
      case True
      then show ?thesis
        using left_is_unprocessed by simp
    next
      case False
      then obtain width where width: "lead_length (hd left) = Some width" "length left < width"
        using left_shape by blast
      obtain lead rest where left: "left = lead # rest"
        using False by (cases left) auto
      have "length chars + 1 \<le> ?remaining"
        using count_ok False by simp
      then show ?thesis
        using left_is_unprocessed left width False
        by (simp add: pending_missing_def)
    qed
  qed
  show ?thesis
    using invariant progress fields(5) by simp
qed


lemma read_iteration_step:
  assumes inv: "read_invariant char_count bytes state" "length (decoded state) < char_count"
  shows "read_iteration char_count state = None \<Longrightarrow> decode_chars char_count bytes = None"
    "read_iteration char_count state = Some state' \<Longrightarrow>
      read_invariant char_count bytes state' \<and> length (rest_of_stream state') < length (rest_of_stream state)"
proof -
  have within: "offset state \<le> length (window state)"
    using inv(1) by (simp add: read_invariant_def)
  have fields: "unprocessed (refill char_count state)
        = unprocessed state @ take (bytes_to_read char_count state) (rest_of_stream state)"
    "offset (refill char_count state) \<le> length (window (refill char_count state))"
    "missing (refill char_count state) = 0" "decoded (refill char_count state) = decoded state"
    using refill_fields[OF within] by blast+
  show "read_iteration char_count state = None \<Longrightarrow> decode_chars char_count bytes = None"
  proof -
    assume none: "read_iteration char_count state = None"
    show ?thesis
    proof (cases "length (rest_of_stream state) < bytes_to_read char_count state")
      case True
      then show ?thesis
        using read_eof_fails[OF inv] by blast
    next
      case False
      obtain chars left failed where greedy:
        "greedy (unprocessed state @ take (bytes_to_read char_count state) (rest_of_stream state))
          = Greedy chars left failed"
        by (cases "greedy (unprocessed state @ take (bytes_to_read char_count state) (rest_of_stream state))")
      have decoded: "read_iteration char_count state
          = apply_greedy (refill char_count state) (greedy (unprocessed (refill char_count state)))"
        using False fields decode_buffer_greedy[OF fields(2) fields(3)] by (simp add: read_iteration_def)
      show ?thesis
      proof (cases failed)
        case True
        then have "greedy (unprocessed state @ take (bytes_to_read char_count state) (rest_of_stream state))
            = Greedy chars left True"
          using greedy by simp
        then show ?thesis
          by (rule greedy_failed_stops_spec[OF inv False])
      next
        case not_failed: False
        then show ?thesis
          using none decoded greedy fields(1) by (simp add: apply_greedy_def)
      qed
    qed
  qed
  show "read_iteration char_count state = Some state' \<Longrightarrow>
      read_invariant char_count bytes state' \<and> length (rest_of_stream state') < length (rest_of_stream state)"
  proof -
    assume some: "read_iteration char_count state = Some state'"
    have eof: "\<not> length (rest_of_stream state) < bytes_to_read char_count state"
      using some by (auto simp: read_iteration_def)
    obtain chars left failed where greedy:
      "greedy (unprocessed state @ take (bytes_to_read char_count state) (rest_of_stream state))
        = Greedy chars left failed"
      by (cases "greedy (unprocessed state @ take (bytes_to_read char_count state) (rest_of_stream state))")
    have decoded: "read_iteration char_count state
        = apply_greedy (refill char_count state) (greedy (unprocessed (refill char_count state)))"
      using eof fields decode_buffer_greedy[OF fields(2) fields(3)] by (simp add: read_iteration_def)
    have not_failed: "failed = False"
      using some decoded greedy fields(1) by (auto simp: apply_greedy_def split: if_splits)
    have applied: "apply_greedy (refill char_count state) (Greedy chars left False) = Some state'"
      using some decoded greedy fields(1) not_failed by simp
    have direct: "apply_greedy (refill char_count state) (Greedy chars left False)
        = Some ((refill char_count state)\<lparr>decoded := decoded state @ chars,
            offset := length (window (refill char_count state)) - length left,
            missing := (if left = [] then 0 else pending_missing left)\<rparr>)"
      by (simp add: apply_greedy_def fields(3) fields(4))
    have "state' = (refill char_count state)\<lparr>decoded := decoded state @ chars,
          offset := length (window (refill char_count state)) - length left,
          missing := (if left = [] then 0 else pending_missing left)\<rparr>"
      by (metis applied direct option.inject)
    then show ?thesis
      using read_step_success[OF inv eof] greedy not_failed by simp
  qed
qed


subsection \<open>The loop\<close>

text \<open>
  What the character-by-character decoder gives, as a result of the loop.
\<close>

definition spec_result :: "nat \<Rightarrow> byte list \<Rightarrow> read_string_result" where
  "spec_result char_count bytes =
    (case decode_chars char_count bytes of None \<Rightarrow> Failed | Some (chars, after) \<Rightarrow> Done chars after)"

lemma loop_finished:
  assumes "read_invariant char_count bytes state" "\<not> length (decoded state) < char_count"
  shows "Done (take char_count (decoded state)) (rest_of_stream state) = spec_result char_count bytes"
proof -
  have exact: "length (decoded state) = char_count"
    using assms by (auto simp: read_invariant_def)
  have empty: "unprocessed state = []"
    using assms by (cases "unprocessed state") (auto simp: read_invariant_def)
  have "decode_chars char_count bytes = Some (decoded state, rest_of_stream state)"
    using assms exact empty by (simp add: read_invariant_def)
  then show ?thesis
    using exact by (simp add: spec_result_def)
qed

text \<open>
  The loop agrees with the character-by-character decoder from any state satisfying the invariant,
  given enough fuel. Each pass reads at least one byte of the stream, so more fuel than there are bytes
  left is enough.
\<close>

lemma read_string_loop_correct:
  assumes "read_invariant char_count bytes state" "length (rest_of_stream state) < fuel"
  shows "read_string_loop fuel char_count state = spec_result char_count bytes"
  using assms
proof (induction fuel arbitrary: state)
  case 0
  then show ?case
    by simp
next
  case (Suc fuel)
  show ?case
  proof (cases "length (decoded state) < char_count")
    case unfinished: True
    show ?thesis
    proof (cases "read_iteration char_count state")
      case None
      then have "decode_chars char_count bytes = None"
        using read_iteration_step(1)[OF Suc.prems(1) unfinished] by blast
      then show ?thesis
        using None unfinished by (simp add: spec_result_def)
    next
      case (Some state')
      then have "read_invariant char_count bytes state'"
        "length (rest_of_stream state') < length (rest_of_stream state)"
        using read_iteration_step(2)[OF Suc.prems(1) unfinished] by blast+
      then have "read_string_loop fuel char_count state' = spec_result char_count bytes"
        using Suc.IH[of state'] Suc.prems(2) by simp
      then show ?thesis
        using Some unfinished by simp
    qed
  next
    case finished: False
    then show ?thesis
      using loop_finished[OF Suc.prems(1)] by simp
  qed
qed

text \<open>
  The theorem: with more fuel than there are bytes in the stream, \<open>doReadString\<close> returns exactly what
  the character-by-character decoder returns, whatever the bytes are: the same characters and the same
  stream position when the decoder succeeds, and a failure when it fails. In particular it never reads
  past the end of the string and never decodes a character that is not there.
\<close>

theorem do_read_string_correct:
  assumes "length bytes < fuel"
  shows "do_read_string fuel char_count bytes = spec_result char_count bytes"
  unfolding do_read_string_def
  by (rule read_string_loop_correct[OF read_invariant_initial]) (use assms in simp)


subsection \<open>readString with the exact loop\<close>

text \<open>
  \<open>readString\<close> as in \<open>Stream_Roundtrip\<close> (the length through \<open>readArraySize\<close>, then the characters), but
  with the characters read by the buffer-refilling loop.
\<close>

definition read_string_exact :: "nat \<Rightarrow> byte list \<Rightarrow> (java_string \<times> byte list) option" where
  "read_string_exact max_array_length bytes =
    (case base_read_vint bytes of
      None \<Rightarrow> None
    | Some (count, rest) \<Rightarrow>
        (if 2 ^ 31 \<le> unat count \<or> max_array_length < unat count \<or> length rest < unat count
         then None
         else
           (case do_read_string (length rest + 1) (unat count) rest of
             Done chars after \<Rightarrow> Some (chars, after)
           | _ \<Rightarrow> None)))"

theorem read_string_exact: "read_string_exact max_array_length bytes = read_string max_array_length bytes"
proof (cases "base_read_vint bytes")
  case None
  then show ?thesis
    by (simp add: read_string_exact_def read_string_def)
next
  case (Some result)
  obtain count rest where result: "result = (count, rest)"
    by (cases result)
  have "do_read_string (length rest + 1) (unat count) rest = spec_result (unat count) rest"
    by (rule do_read_string_correct) simp
  then show ?thesis
    using Some result
    by (cases "decode_chars (unat count) rest")
      (auto simp: read_string_exact_def read_string_def spec_result_def split: prod.splits)
qed

theorem read_string_exact_roundtrip:
  assumes "length str \<le> max_array_length" "max_array_length < 2 ^ 31"
  shows "read_string_exact max_array_length (string_bytes str @ rest) = Some (str, rest)"
  using assms by (simp add: read_string_exact read_string_roundtrip)

end
