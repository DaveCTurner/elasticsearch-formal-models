theory Stream_Input
  imports Stream_Output_Helper
begin

unbundle bit_operations_syntax

section \<open>Decoders\<close>

text \<open>
  As on the output side, we treat each read operation as a pure function, here from the bytes
  remaining in the stream to the value read and the bytes still remaining. \<open>None\<close> is a thrown
  exception (end of stream, or a malformed value).
\<close>

type_synonym 'a decoder = "byte list \<Rightarrow> ('a \<times> byte list) option"

fun read_byte :: "byte decoder" where
  "read_byte [] = None"
| "read_byte (byte # rest) = Some (byte, rest)"

definition low_seven :: "byte \<Rightarrow> 'a::len word" where
  "low_seven byte = ucast (byte AND 0x7F)"

definition continues :: "byte \<Rightarrow> bool" where
  "continues byte \<longleftrightarrow> byte AND 0x80 \<noteq> 0"

subsection \<open>readVInt\<close>

text \<open>
  \<open>StreamInput.readVIntSlow\<close>, which is what every implementation that does not override \<open>readVInt\<close>
  uses (including \<open>ByteArrayStreamInput\<close>, and the checksum stream, which calls it explicitly). It
  rejects a fifth byte with its top bit set and otherwise keeps the low seven bits shifted by 28,
  dropping the high three of them.
\<close>

definition base_read_vint :: "int32 decoder" where
  "base_read_vint bytes =
    (case bytes of
      [] \<Rightarrow> None
    | b0 # r0 \<Rightarrow>
        (if \<not> continues b0 then Some (low_seven b0, r0)
         else
           (case r0 of
             [] \<Rightarrow> None
           | b1 # r1 \<Rightarrow>
               (let acc1 = low_seven b0 OR push_bit 7 (low_seven b1) in
                if \<not> continues b1 then Some (acc1, r1)
                else
                  (case r1 of
                    [] \<Rightarrow> None
                  | b2 # r2 \<Rightarrow>
                      (let acc2 = acc1 OR push_bit 14 (low_seven b2) in
                       if \<not> continues b2 then Some (acc2, r2)
                       else
                         (case r2 of
                           [] \<Rightarrow> None
                         | b3 # r3 \<Rightarrow>
                             (let acc3 = acc2 OR push_bit 21 (low_seven b3) in
                              if \<not> continues b3 then Some (acc3, r3)
                              else
                                (case r3 of
                                  [] \<Rightarrow> None
                                | b4 # r4 \<Rightarrow>
                                    (if continues b4 then None
                                     else Some (acc3 OR push_bit 28 (low_seven b4), r4)))))))))))"

text \<open>
  \<open>ByteBufferStreamInput.readVInt(ByteBuffer)\<close>, used by \<open>ByteBufferStreamInput\<close> and by
  \<open>BytesReferenceStreamInput\<close> whenever five bytes remain in the current slice. It differs only in
  the fifth byte: it keeps just its low four bits (the only ones that fit) and rejects a byte with
  any of the high four set, whereas the base decoder rejects only if the top bit is set.
\<close>

definition buffer_read_vint :: "int32 decoder" where
  "buffer_read_vint bytes =
    (case bytes of
      [] \<Rightarrow> None
    | b0 # r0 \<Rightarrow>
        (if \<not> continues b0 then Some (low_seven b0, r0)
         else
           (case r0 of
             [] \<Rightarrow> None
           | b1 # r1 \<Rightarrow>
               (let acc1 = low_seven b0 OR push_bit 7 (low_seven b1) in
                if \<not> continues b1 then Some (acc1, r1)
                else
                  (case r1 of
                    [] \<Rightarrow> None
                  | b2 # r2 \<Rightarrow>
                      (let acc2 = acc1 OR push_bit 14 (low_seven b2) in
                       if \<not> continues b2 then Some (acc2, r2)
                       else
                         (case r2 of
                           [] \<Rightarrow> None
                         | b3 # r3 \<Rightarrow>
                             (let acc3 = acc2 OR push_bit 21 (low_seven b3) in
                              if \<not> continues b3 then Some (acc3, r3)
                              else
                                (case r3 of
                                  [] \<Rightarrow> None
                                | b4 # r4 \<Rightarrow>
                                    (if b4 AND 0xF0 \<noteq> 0 then None
                                     else Some (acc3 OR push_bit 28 (ucast (b4 AND 0x0F)), r4)))))))))))"

text \<open>
  A byte is a fifth vInt byte that the base decoder accepts and the \<open>ByteBuffer\<close> one rejects when
  its top bit is clear but one of the next three is set. No \<open>writeVInt\<close> produces such a byte, since
  the top group of a 32-bit value has only four bits, so this concerns only corrupt or foreign
  input, where the two implementations fail differently.
\<close>

text \<open>These two facts about bytes are decided by evaluating all 256 of them.\<close>

lemma nibble_and: "\<forall>byte :: byte. byte AND 0xF0 = 0 \<longrightarrow> byte AND 0x7F = byte AND 0x0F"
  by eval

lemma continues_high_nibble: "\<forall>byte :: byte. byte AND 0x80 \<noteq> 0 \<longrightarrow> byte AND 0xF0 \<noteq> 0"
  by eval

lemma low_seven_nibble:
  "byte AND 0xF0 = 0 \<Longrightarrow> low_seven byte = ucast (byte AND 0x0F)"
  using nibble_and by (auto simp: low_seven_def)

lemma continues_high_nibble': "continues byte \<Longrightarrow> byte AND 0xF0 \<noteq> 0"
  using continues_high_nibble by (auto simp: continues_def)

definition overlong_final_byte :: "byte \<Rightarrow> bool" where
  "overlong_final_byte byte \<longleftrightarrow> \<not> continues byte \<and> byte AND 0xF0 \<noteq> 0"

theorem read_vint_decoders_agree_except_overlong:
  "base_read_vint bytes = buffer_read_vint bytes
    \<or> (\<exists>b0 b1 b2 b3 b4 rest.
        bytes = b0 # b1 # b2 # b3 # b4 # rest
        \<and> continues b0 \<and> continues b1 \<and> continues b2 \<and> continues b3
        \<and> overlong_final_byte b4
        \<and> base_read_vint bytes \<noteq> None \<and> buffer_read_vint bytes = None)"
proof (cases "\<exists>b0 b1 b2 b3 b4 rest. bytes = b0 # b1 # b2 # b3 # b4 # rest
      \<and> continues b0 \<and> continues b1 \<and> continues b2 \<and> continues b3")
  case True
  then obtain b0 b1 b2 b3 b4 rest where
    bytes: "bytes = b0 # b1 # b2 # b3 # b4 # rest"
    and continuing: "continues b0" "continues b1" "continues b2" "continues b3"
    by blast
  show ?thesis
  proof (cases "overlong_final_byte b4")
    case True
    with bytes continuing show ?thesis
      by (auto simp: base_read_vint_def buffer_read_vint_def overlong_final_byte_def Let_def)
  next
    case False
    with bytes continuing show ?thesis
      by (auto simp: base_read_vint_def buffer_read_vint_def overlong_final_byte_def Let_def
          low_seven_nibble continues_high_nibble')
  qed
next
  case False
  then show ?thesis
    by (cases bytes; auto simp: base_read_vint_def buffer_read_vint_def Let_def
        split: list.splits)
qed

subsection \<open>readString\<close>

text \<open>
  \<open>ByteArrayStreamInput\<close>, \<open>ByteBufferStreamInput\<close> and \<open>BytesReferenceStreamInput\<close> override
  \<open>readString\<close> with a fast path (\<open>tryReadStringFromBytes\<close>) that, for strings that are not pure
  ASCII, hands the bytes to the JDK's UTF-8 decoder (\<open>new String(bytes, UTF_8)\<close>), and falls back to
  the base class's \<open>doReadString\<close>, which decodes each unit by hand, only if it sees a high surrogate.

  This describes \<open>StreamInput\<close> before commit 46127b72a905 ("Fix \<open>tryReadUtf8StringFromBytes\<close>
  fast-path"), which since widened the check to every surrogate (see \<open>Stream_Input_Fast_Path\<close> for the scan before and after). The writer encodes every UTF-16 unit
  on its own, so an unpaired low surrogate U+DC00 is written as
  the three bytes ED B0 80. The JDK decoder does not accept those as UTF-8 and returns U+FFFD
  (checked against JDK 21 with \<open>new String(bytes, UTF_8)\<close>). The fast path's \<open>maybeHighSurrogate\<close> test
  only looks for high surrogates, so it does not divert this string, and the fast path
  returns U+FFFD instead of the string that was written. The formal content here is just the
  bytes: the rest of the argument is in the notes.
\<close>

lemma lone_low_surrogate_bytes: "string_bytes [0xDC00] = [1, 0xED, 0xB0, 0x80]"
  by eval

end
