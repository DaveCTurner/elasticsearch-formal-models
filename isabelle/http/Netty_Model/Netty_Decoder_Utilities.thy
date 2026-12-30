theory Netty_Decoder_Utilities
  imports "HTTP_Spec.Request_Model"
begin

section \<open>Netty's byte-level decoder utilities\<close>

text \<open>
  This theory is a hand transcription of the byte-level helpers that Netty 4.1.142.Final (tag
  @{verbatim \<open>netty-4.1.142.Final\<close>}, module @{verbatim \<open>codec-http\<close>}) uses inside @{verbatim \<open>HttpObjectDecoder\<close>} and
  @{verbatim \<open>HttpRequestDecoder\<close>} to turn octets into a request line, header fields and chunk sizes:
  the @{verbatim \<open>HeaderParser\<close>} / @{verbatim \<open>LineParser\<close>} line splitters, @{verbatim \<open>splitInitialLine\<close>} and @{verbatim \<open>splitHeader\<close>},
  the header name and value validators, the @{verbatim \<open>HttpUtil\<close>} content-length and transfer-encoding helpers,
  @{verbatim \<open>HttpMethod\<close>} / @{verbatim \<open>HttpVersion\<close>} parsing, @{verbatim \<open>getChunkSize\<close>} and the chunk-extension checker.
  It contains no decoder state machine: that is theory @{text Netty_Http_Object_Decoder}.

  \<^bold>\<open>Faithfulness.\<close> Every definition is preceded by the verbatim Java it transcribes, quoted with file name and
  line numbers of the tag (the quotes are checked mechanically against the source). Each Java method is one
  definition, named after it in snake case with the prefix @{text netty_}. The control flow of the Java is kept.
  Java values are modelled as follows.
  \<^item> A Java @{verbatim \<open>byte\<close>} is an @{typ int} in the range @{text \<open>-128..127\<close>}. An octet (@{typ octet}) @{text \<open>>= 0x80\<close>} is negative
    (@{text netty_byte_of_octet}); @{verbatim \<open>b & 0xFF\<close>} is @{text \<open>b mod 256\<close>}. All @{verbatim \<open>sb[c + 128]\<close>} table lookups are
    transcribed as table lookups, so that the quirks of the tables (for example that @{verbatim \<open>DEL\<close>} is not in
    @{verbatim \<open>ISO_CONTROL_OR_WHITESPACE\<close>}, because the loop stops at @{verbatim \<open>Byte.MAX_VALUE\<close>} exclusive) are preserved.
  \<^item> A @{verbatim \<open>byte[]\<close>} or the readable bytes of a @{verbatim \<open>ByteBuf\<close>} is an @{typ \<open>int list\<close>}; the reader index is always 0, so
    @{verbatim \<open>buffer.readerIndex(i)\<close>} is @{const drop}. A Java @{verbatim \<open>String\<close>} obtained from Latin-1 bytes (@{verbatim \<open>langAsciiString\<close>})
    is an octet @{typ string}; an @{verbatim \<open>AsciiString\<close>} (header names) stays an @{typ \<open>int list\<close>} of signed bytes.
  \<^item> Java @{verbatim \<open>int\<close>} indices are @{typ nat}; the places where Java arithmetic could go negative are commented.
    Java @{verbatim \<open>long\<close>} is an unbounded @{typ int} with explicit range checks where the Java relies on the range.
  \<^item> A method that can throw returns @{text \<open>'a netty_result\<close>}; Java exceptions are the datatype @{text netty_exception}.
    Exception messages are shortened to the constant part (the dynamic text carries no behaviour).
  \<^item> Operations of the JDK and of @{verbatim \<open>ByteBuf\<close>} that the decoder relies on (@{verbatim \<open>indexOf\<close>}, @{verbatim \<open>forEachByte\<close>},
    @{verbatim \<open>String.trim\<close>}, @{verbatim \<open>Long.parseLong\<close>}, @{verbatim \<open>BitSet.get\<close>}) are modelled by short helper definitions.

  \<^bold>\<open>One decoder, a few named assumed fixes.\<close> The definitions transcribe Netty as shipped. The only deviations are the
  assumed fixes of @{verbatim \<open>docs/ASSUMED_FIXES.md\<close>}, each a separately named definition with the suffix
  @{verbatim \<open>_assumed_fix_af_NN\<close>} (its AF identifier) that is selected by one field of the record @{text netty_assumed_fixes}.
  With @{text netty_no_assumed_fixes} (all fields @{term False}) the functions are Netty as shipped. The fixes handled in this theory are
  AF-06 (HTTP version), AF-07 (legacy WebSocket content length), AF-08 (chunk extensions) and AF-24 (quote-aware
  split of @{verbatim \<open>Transfer-Encoding\<close>}); the others are in theory @{text Netty_Http_Object_Decoder}.
  @{verbatim \<open>NETTY_DIFFS.md\<close>} lists them with Java line and effect.

  \<^bold>\<open>Use by the decoder.\<close> The decoder keeps the state of @{verbatim \<open>HttpObjectDecoder\<close>} (current state, the
  line and header parser sizes, the pending header name and value, the headers, the decoded version and method) and
  repeatedly calls these functions on the remaining bytes:
  \<^enum> @{text netty_line_parser_parse} for @{verbatim \<open>READ_INITIAL\<close>}, @{text netty_header_parser_parse} for @{verbatim \<open>READ_HEADER\<close>}
    and trailers (the parsers return the remaining buffer and the updated size, or throw).
  \<^enum> @{text netty_split_initial_line} and @{text netty_create_request_message} (version, then method, then URI) on the line.
  \<^enum> @{text netty_split_header}, @{text netty_append_continuation_line} and @{text netty_headers_add} for header lines.
  \<^enum> After the headers: @{text netty_headers_get_all}, @{text netty_normalize_and_get_content_length},
    @{text netty_is_transfer_encoding_chunked}, @{text netty_is_last_transfer_encoding_chunked} and
    @{text netty_get_web_socket_content_length}.
  \<^enum> For chunked bodies: @{text netty_get_chunk_size} and @{text netty_check_chunk_extensions}.
  The decoder configuration (maximum line and header lengths, strict line parsing, duplicate content lengths) is the
  record @{text netty_decoder_config}.
\<close>

section \<open>Java primitives\<close>

subsection \<open>Bytes, octets and strings\<close>

type_synonym netty_byte = int
type_synonym netty_header_name = \<open>int list\<close>
type_synonym netty_header_value = string
type_synonym netty_headers = \<open>(netty_header_name \<times> netty_header_value) list\<close>

definition netty_byte_of_octet :: \<open>octet \<Rightarrow> int\<close> where
  \<open>netty_byte_of_octet c = (if octet_code c < 128 then int (octet_code c) else int (octet_code c) - 256)\<close>

definition netty_octet_of_byte :: \<open>int \<Rightarrow> octet\<close> where
  \<open>netty_octet_of_byte b = char_of (nat (b mod 256))\<close>

definition netty_bytes_of_string :: \<open>string \<Rightarrow> int list\<close> where
  \<open>netty_bytes_of_string s = map netty_byte_of_octet s\<close>

text \<open>
  @{verbatim \<open>langAsciiString\<close>} builds a @{verbatim \<open>String\<close>} with the deprecated constructor @{verbatim \<open>new String(bytes, hibyte = 0, ...)\<close>}:
  every char is the byte masked with @{verbatim \<open>0xFF\<close>}. The three branches only differ in which intrinsic the JIT uses.

  [HttpObjectDecoder.java:1163-1175]
  @{verbatim \<open>    private static String langAsciiString(final byte[] asciiContent, int start, int length) {
        if (length == 0) {
            return StringUtil.EMPTY_STRING;
        }
        // DON'T REMOVE: it helps JIT to use a simpler intrinsic stub for System::arrayCopy based on the call-site
        if (start == 0) {
            if (length == asciiContent.length) {
                return new String(asciiContent, 0, 0, asciiContent.length);
            }
            return new String(asciiContent, 0, 0, length);
        }
        return new String(asciiContent, 0, start, length);
    }\<close>}
\<close>

definition netty_lang_ascii_string :: \<open>int list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> string\<close> where
  \<open>netty_lang_ascii_string ascii_content start len =
    (if len = 0 then []
     else map netty_octet_of_byte (take len (drop start ascii_content)))\<close>

subsection \<open>Searching\<close>

text \<open>
  The index of the first element satisfying a predicate, as used to model @{verbatim \<open>ByteBuf.indexOf\<close>} and
  @{verbatim \<open>ByteBuf.forEachByte\<close>} (which return @{verbatim \<open>-1\<close>}, here @{term None}, if there is no such byte).
\<close>

definition netty_first_index :: \<open>('a \<Rightarrow> bool) \<Rightarrow> 'a list \<Rightarrow> nat option\<close> where
  \<open>netty_first_index p xs =
    (if \<exists>x \<in> set xs. p x then Some (length (takeWhile (\<lambda>x. \<not> p x) xs)) else None)\<close>

text \<open>@{verbatim \<open>buffer.indexOf(fromIndex, toIndex, value)\<close>}, searching the bytes @{text \<open>[fromIndex, toIndex)\<close>}.\<close>

definition netty_buffer_index_of :: \<open>int list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> int \<Rightarrow> nat option\<close> where
  \<open>netty_buffer_index_of buffer from_index to_index value =
    (case netty_first_index (\<lambda>b. b = value) (take (to_index - from_index) (drop from_index buffer)) of
       None \<Rightarrow> None
     | Some i \<Rightarrow> Some (from_index + i))\<close>

text \<open>
  @{verbatim \<open>buffer.forEachByte(readerIndex, length, processor)\<close>}: the index of the first byte among the first @{text n} on which
  the processor returns @{verbatim \<open>false\<close>} ("aborts").
\<close>

definition netty_for_each_byte :: \<open>(int \<Rightarrow> bool) \<Rightarrow> int list \<Rightarrow> nat \<Rightarrow> nat option\<close> where
  \<open>netty_for_each_byte process buffer n = netty_first_index (\<lambda>b. \<not> process b) (take n buffer)\<close>

subsection \<open>Java characters and the byte tables\<close>

text \<open>
  The @{verbatim \<open>Character\<close>} predicates, for the code points 0..255 that can occur (negative arguments, as passed for
  signed bytes, give @{term False}). @{verbatim \<open>Character.isWhitespace\<close>} is true for 9..13 and 28..32 in this range
  (in particular not for U+0085 and U+00A0); @{verbatim \<open>Character.isISOControl\<close>} for 0..0x1F and 0x7F..0x9F.
\<close>

definition netty_character_is_whitespace :: \<open>int \<Rightarrow> bool\<close> where
  \<open>netty_character_is_whitespace c = ((9 \<le> c \<and> c \<le> 13) \<or> (28 \<le> c \<and> c \<le> 32))\<close>

definition netty_character_is_iso_control :: \<open>int \<Rightarrow> bool\<close> where
  \<open>netty_character_is_iso_control c = ((0 \<le> c \<and> c \<le> 31) \<or> (127 \<le> c \<and> c \<le> 159))\<close>

definition netty_character_is_digit :: \<open>octet \<Rightarrow> bool\<close> where
  \<open>netty_character_is_digit c = (48 \<le> octet_code c \<and> octet_code c \<le> 57)\<close>

text \<open>
  [HttpObjectDecoder.java:1255-1271]
  @{verbatim \<open>    private static final boolean[] SP_LENIENT_BYTES;
    private static final boolean[] LATIN_WHITESPACE;

    static {
        // See https://tools.ietf.org/html/rfc7230#section-3.5
        SP_LENIENT_BYTES = new boolean[256];
        SP_LENIENT_BYTES[128 + ' '] = true;
        SP_LENIENT_BYTES[128 + 0x09] = true;
        SP_LENIENT_BYTES[128 + 0x0B] = true;
        SP_LENIENT_BYTES[128 + 0x0C] = true;
        SP_LENIENT_BYTES[128 + 0x0D] = true;
        // TO SAVE PERFORMING Character::isWhitespace ceremony
        LATIN_WHITESPACE = new boolean[256];
        for (byte b = Byte.MIN_VALUE; b < Byte.MAX_VALUE; b++) {
            LATIN_WHITESPACE[128 + b] = Character.isWhitespace(b);
        }
    }\<close>}

  The index @{text i} of a table stands for the byte @{text \<open>i - 128\<close>}. Note that the loop stops before @{verbatim \<open>127\<close>}, so the
  entry for @{verbatim \<open>127\<close>} (index 255) stays @{verbatim \<open>false\<close>}.
\<close>

definition netty_sp_lenient_bytes :: \<open>bool list\<close> where
  \<open>netty_sp_lenient_bytes =
    map (\<lambda>i. i = 128 + 32 \<or> i = 128 + 9 \<or> i = 128 + 11 \<or> i = 128 + 12 \<or> i = 128 + 13) [0..<256]\<close>

definition netty_latin_whitespace :: \<open>bool list\<close> where
  \<open>netty_latin_whitespace =
    map (\<lambda>i. i < 255 \<and> netty_character_is_whitespace (int i - 128)) [0..<256]\<close>

text \<open>
  [HttpObjectDecoder.java:1428-1435]
  @{verbatim \<open>    private static final boolean[] ISO_CONTROL_OR_WHITESPACE;

    static {
        ISO_CONTROL_OR_WHITESPACE = new boolean[256];
        for (byte b = Byte.MIN_VALUE; b < Byte.MAX_VALUE; b++) {
            ISO_CONTROL_OR_WHITESPACE[128 + b] = Character.isISOControl(b) || isWhitespace(b);
        }
    }\<close>}
\<close>

definition netty_iso_control_or_whitespace :: \<open>bool list\<close> where
  \<open>netty_iso_control_or_whitespace =
    map (\<lambda>i. i < 255 \<and> (netty_character_is_iso_control (int i - 128) \<or> netty_latin_whitespace ! i)) [0..<256]\<close>

definition netty_table_get :: \<open>bool list \<Rightarrow> int \<Rightarrow> bool\<close> where
  \<open>netty_table_get table b = table ! nat (b + 128)\<close>

text \<open>
  [HttpObjectDecoder.java:1273-1276]
  @{verbatim \<open>    private static boolean isSPLenient(byte c) {
        // See https://tools.ietf.org/html/rfc7230#section-3.5
        return SP_LENIENT_BYTES[c + 128];
    }\<close>}
\<close>

definition netty_is_sp_lenient :: \<open>int \<Rightarrow> bool\<close> where
  \<open>netty_is_sp_lenient c = netty_table_get netty_sp_lenient_bytes c\<close>

text \<open>
  [HttpObjectDecoder.java:1278-1280]
  @{verbatim \<open>    private static boolean isWhitespace(byte b) {
        return LATIN_WHITESPACE[b + 128];
    }\<close>}
\<close>

definition netty_is_whitespace :: \<open>int \<Rightarrow> bool\<close> where
  \<open>netty_is_whitespace b = netty_table_get netty_latin_whitespace b\<close>

text \<open>
  [HttpObjectDecoder.java:1305-1307]
  @{verbatim \<open>    private static boolean isOWS(byte ch) {
        return ch == ' ' || ch == 0x09;
    }\<close>}
\<close>

definition netty_is_ows :: \<open>int \<Rightarrow> bool\<close> where
  \<open>netty_is_ows ch = (ch = 32 \<or> ch = 9)\<close>

text \<open>
  [HttpObjectDecoder.java:1437-1442]
  @{verbatim \<open>    private static final ByteProcessor SKIP_CONTROL_CHARS_BYTES = new ByteProcessor() {
        @Override
        public boolean process(byte value) {
            return ISO_CONTROL_OR_WHITESPACE[128 + value];
        }
    };\<close>}
\<close>

definition netty_skip_control_chars_bytes :: \<open>int \<Rightarrow> bool\<close> where
  \<open>netty_skip_control_chars_bytes value = netty_table_get netty_iso_control_or_whitespace value\<close>

text \<open>
  [HttpObjectDecoder.java:1444-1446]
  @{verbatim \<open>    private static boolean isControlOrWhitespaceAsciiChar(byte b) {
        return ISO_CONTROL_OR_WHITESPACE[128 + b];
    }\<close>}
\<close>

definition netty_is_control_or_whitespace_ascii_char :: \<open>int \<Rightarrow> bool\<close> where
  \<open>netty_is_control_or_whitespace_ascii_char b = netty_table_get netty_iso_control_or_whitespace b\<close>

text \<open>
  [ByteProcessor.java:116-121]
  @{verbatim \<open>    ByteProcessor FIND_NON_CRLF = new ByteProcessor() {
        @Override
        public boolean process(byte value) {
            return value == CARRIAGE_RETURN || value == LINE_FEED;
        }
    };\<close>}
\<close>

definition netty_find_non_crlf :: \<open>int \<Rightarrow> bool\<close> where
  \<open>netty_find_non_crlf value = (value = 13 \<or> value = 10)\<close>

subsection \<open>ASCII case folding and trimming\<close>

text \<open>
  @{verbatim \<open>AsciiString\<close>} case-insensitive comparison folds only @{verbatim \<open>A-Z\<close>} (@{verbatim \<open>AsciiString.toLowerCase(char)\<close>}).
  @{verbatim \<open>String.trim()\<close>} and @{verbatim \<open>AsciiString.trim(CharSequence)\<close>} drop all chars @{verbatim \<open><= ' '\<close>} at both ends.
\<close>

definition netty_to_lower_byte :: \<open>int \<Rightarrow> int\<close> where
  \<open>netty_to_lower_byte b = (if 65 \<le> b \<and> b \<le> 90 then b + 32 else b)\<close>

definition netty_to_lower_octet :: \<open>octet \<Rightarrow> octet\<close> where
  \<open>netty_to_lower_octet c = (if 65 \<le> octet_code c \<and> octet_code c \<le> 90 then char_of (octet_code c + 32) else c)\<close>

definition netty_ascii_string_equals_ignore_case :: \<open>int list \<Rightarrow> int list \<Rightarrow> bool\<close> where
  \<open>netty_ascii_string_equals_ignore_case a b = (map netty_to_lower_byte a = map netty_to_lower_byte b)\<close>

definition netty_content_equals_ignore_case :: \<open>string \<Rightarrow> string \<Rightarrow> bool\<close> where
  \<open>netty_content_equals_ignore_case a b = (map netty_to_lower_octet a = map netty_to_lower_octet b)\<close>

definition netty_string_trim :: \<open>string \<Rightarrow> string\<close> where
  \<open>netty_string_trim s =
    (let not_space = (\<lambda>c. octet_code c \<le> 32) in rev (dropWhile not_space (rev (dropWhile not_space s))))\<close>

text \<open>@{verbatim \<open>String.split(",", -1)\<close>}: all comma-separated pieces, keeping empty ones (so @{verbatim \<open>""\<close>} gives one piece).\<close>

fun netty_split_at_comma :: \<open>string \<Rightarrow> string list\<close> where
  \<open>netty_split_at_comma [] = [[]]\<close>
| \<open>netty_split_at_comma (c # cs) =
    (case netty_split_at_comma cs of
       [] \<Rightarrow> []
     | p # ps \<Rightarrow> (if c = CHR 0x2C then [] # p # ps else (c # p) # ps))\<close>

subsection \<open>Exceptions and results\<close>

text \<open>
  The Java exceptions that the utilities can throw. The last four constructors
  (@{verbatim \<open>TransferEncodingNotAllowedException\<close>}, @{verbatim \<open>ContentLengthNotAllowedException\<close>},
  @{verbatim \<open>InvalidChunkTerminationException\<close>}, @{verbatim \<open>PrematureChannelClosureException\<close>}) are Netty exceptions that only
  the state machine of the decoder (theory @{text Netty_Http_Object_Decoder}) throws. The assumed fixes throw
  @{text Illegal_argument_exception} with a message that names the fix.
\<close>

datatype netty_exception =
    Too_long_http_line_exception
  | Too_long_http_header_exception
  | Invalid_line_separator_exception
  | Invalid_chunk_extension_exception
  | Illegal_argument_exception string
  | Number_format_exception string
  | Index_out_of_bounds_exception
  | Transfer_encoding_not_allowed_exception
  | Content_length_not_allowed_exception
  | Invalid_chunk_termination_exception
  | Premature_channel_closure_exception

datatype 'a netty_result = Netty_returns 'a | Netty_throws netty_exception

definition netty_bind :: \<open>'a netty_result \<Rightarrow> ('a \<Rightarrow> 'b netty_result) \<Rightarrow> 'b netty_result\<close> where
  \<open>netty_bind m f = (case m of Netty_returns x \<Rightarrow> f x | Netty_throws e \<Rightarrow> Netty_throws e)\<close>

definition netty_throws_illegal_argument :: \<open>'a netty_result \<Rightarrow> bool\<close> where
  \<open>netty_throws_illegal_argument r = (case r of Netty_throws (Illegal_argument_exception _) \<Rightarrow> True | _ \<Rightarrow> False)\<close>

definition netty_throws_number_format :: \<open>'a netty_result \<Rightarrow> bool\<close> where
  \<open>netty_throws_number_format r = (case r of Netty_throws (Number_format_exception _) \<Rightarrow> True | _ \<Rightarrow> False)\<close>

subsection \<open>Decoder configuration\<close>

text \<open>
  The part of @{verbatim \<open>HttpDecoderConfig\<close>} that the utilities consult. @{text netty_config_strict_line_parsing} decides
  whether the @{verbatim \<open>strictCRLFCheck\<close>} runnable is installed.

  [HttpObjectDecoder.java:168-173]
  @{verbatim \<open>    private static final Runnable THROW_INVALID_LINE_SEPARATOR = new Runnable() {
        @Override
        public void run() {
            throw new InvalidLineSeparatorException();
        }
    };\<close>}

  [HttpObjectDecoder.java:348]
  @{verbatim \<open>        defaultStrictCRLFCheck = config.isStrictLineParsing() ? THROW_INVALID_LINE_SEPARATOR : null;\<close>}

  The runnable is modelled by @{typ \<open>netty_exception option\<close>}: @{term None} is @{verbatim \<open>null\<close>}, @{term \<open>Some e\<close>} is a runnable
  that throws @{term e}.
\<close>

record netty_decoder_config =
  netty_config_max_initial_line_length :: nat
  netty_config_max_header_size :: nat
  netty_config_max_chunk_size :: nat
  netty_config_allow_duplicate_content_lengths :: bool
  netty_config_strict_line_parsing :: bool
  netty_config_use_rfc9112_transfer_encoding :: bool
  netty_config_chunked_supported :: bool
  netty_config_allow_partial_chunks :: bool

definition netty_default_decoder_config :: netty_decoder_config where
  \<open>netty_default_decoder_config =
    \<lparr> netty_config_max_initial_line_length = 4096, netty_config_max_header_size = 8192,
      netty_config_max_chunk_size = 8192, netty_config_allow_duplicate_content_lengths = False,
      netty_config_strict_line_parsing = True, netty_config_use_rfc9112_transfer_encoding = True,
      netty_config_chunked_supported = True, netty_config_allow_partial_chunks = True \<rparr>\<close>

definition netty_elasticsearch_decoder_config :: netty_decoder_config where
  \<open>netty_elasticsearch_decoder_config = netty_default_decoder_config\<lparr> netty_config_max_header_size := 16384 \<rparr>\<close>

definition netty_default_strict_crlf_check :: \<open>netty_decoder_config \<Rightarrow> netty_exception option\<close> where
  \<open>netty_default_strict_crlf_check config =
    (if netty_config_strict_line_parsing config then Some Invalid_line_separator_exception else None)\<close>

text \<open>
  The assumed fixes (the only deviations from Netty as shipped), one Boolean field each, named after the behaviour that is changed.
  A field that is @{term False} gives the Java behaviour. The decoder takes the record as the parameter @{text \<open>fixes\<close>}.
  \<^descr>[@{text netty_fix_request_target}] AF-03: the request-target must match the grammar @{term request_target} of RFC 9112 section 3.2.
  \<^descr>[@{text netty_fix_http_version}] AF-06: only exactly @{verbatim \<open>HTTP/1.0\<close>} and @{verbatim \<open>HTTP/1.1\<close>} are accepted.
  \<^descr>[@{text netty_fix_websocket_content_length}] AF-07: a request is not given the 8-byte body of the legacy WebSocket handshake.
  \<^descr>[@{text netty_fix_chunk_extension}] AF-08: chunk extensions are checked with the grammar of RFC 9112 section 7.1.1.
  \<^descr>[@{text netty_fix_trailer_validation}] AF-09: a trailer field that Netty drops (@{verbatim \<open>Content-Length\<close>}, @{verbatim \<open>Transfer-Encoding\<close>},
    @{verbatim \<open>Trailer\<close>}) is validated before it is dropped.
  \<^descr>[@{text netty_fix_cr_at_limit}] AF-18 (netty/netty#19194): @{verbatim \<open>HeaderParser.parse\<close>} does not throw when exactly one byte more than the
    budget is readable, there is no LF and that last byte is CR (the LF may follow). Copied into the parsers (@{text netty_hp_cr_at_limit_waits})
    when the decoder state is created.
  \<^descr>[@{text netty_fix_obs_fold_control_octets}] AF-19: a continuation line (obs-fold) that contains a control octet, or that is blank (trims to empty), is rejected, not trimmed or joined.
  \<^descr>[@{text netty_fix_trailer_obs_fold}] AF-22: a trailer line that starts with SP or HTAB (obs-fold) is rejected.
  \<^descr>[@{text netty_fix_quoted_transfer_coding}] AF-24: the pieces of a @{verbatim \<open>Transfer-Encoding\<close>} list are found with a quote-aware split.
  \<^descr>[@{text netty_fix_leading_empty_lines}] AF-25: only CR LF pairs are skipped before the request line.
  \<^descr>[@{text netty_fix_connect_with_body}] AF-26: a CONNECT request that declares a body (Content-Length above 0 or Transfer-Encoding) is rejected.
  \<^descr>[@{text netty_fix_transfer_encoding_chunked_parameters}] AF-31: a Transfer-Encoding list member whose coding name is @{verbatim \<open>chunked\<close>} (ignoring case) but that is not exactly @{verbatim \<open>chunked\<close>}, such as @{verbatim \<open>chunked;a=b\<close>}, is rejected.
\<close>

record netty_assumed_fixes =
  netty_fix_request_target :: bool
  netty_fix_http_version :: bool
  netty_fix_websocket_content_length :: bool
  netty_fix_chunk_extension :: bool
  netty_fix_trailer_validation :: bool
  netty_fix_cr_at_limit :: bool
  netty_fix_obs_fold_control_octets :: bool
  netty_fix_trailer_obs_fold :: bool
  netty_fix_quoted_transfer_coding :: bool
  netty_fix_leading_empty_lines :: bool
  netty_fix_connect_with_body :: bool
  netty_fix_transfer_encoding_chunked_parameters :: bool

definition netty_no_assumed_fixes :: netty_assumed_fixes where
  \<open>netty_no_assumed_fixes =
    \<lparr> netty_fix_request_target = False, netty_fix_http_version = False, netty_fix_websocket_content_length = False,
      netty_fix_chunk_extension = False, netty_fix_trailer_validation = False, netty_fix_cr_at_limit = False,
      netty_fix_obs_fold_control_octets = False, netty_fix_trailer_obs_fold = False,
      netty_fix_quoted_transfer_coding = False, netty_fix_leading_empty_lines = False,
      netty_fix_connect_with_body = False, netty_fix_transfer_encoding_chunked_parameters = False \<rparr>\<close>

definition netty_all_assumed_fixes :: netty_assumed_fixes where
  \<open>netty_all_assumed_fixes =
    \<lparr> netty_fix_request_target = True, netty_fix_http_version = True, netty_fix_websocket_content_length = True,
      netty_fix_chunk_extension = True, netty_fix_trailer_validation = True, netty_fix_cr_at_limit = True,
      netty_fix_obs_fold_control_octets = True, netty_fix_trailer_obs_fold = True,
      netty_fix_quoted_transfer_coding = True, netty_fix_leading_empty_lines = True,
      netty_fix_connect_with_body = True, netty_fix_transfer_encoding_chunked_parameters = True \<rparr>\<close>

section \<open>Line and header parsers\<close>

text \<open>
  The parsers work on the readable bytes of the buffer. @{text netty_header_parser} holds the two fields of
  @{verbatim \<open>HeaderParser\<close>} (@{verbatim \<open>maxLength\<close>}, @{verbatim \<open>size\<close>}; the shared @{verbatim \<open>seq\<close>} buffer is the returned line).
  A parse call returns the outcome (a line, "need more bytes" i.e. Java @{verbatim \<open>null\<close>}, or an exception), the
  remaining readable bytes and the updated parser. After an exception the buffer is as the Java left it (the decoder then
  discards it anyway). The virtual @{verbatim \<open>newException\<close>} is a parameter.

  [HttpObjectDecoder.java:1309-1375]
  @{verbatim \<open>    private static class HeaderParser {
        protected final ByteBuf seq;
        protected final int maxLength;
        int size;

        HeaderParser(ByteBuf seq, int maxLength) {
            this.seq = seq;
            this.maxLength = maxLength;
        }

        public ByteBuf parse(ByteBuf buffer, Runnable strictCRLFCheck) {
            final int readableBytes = buffer.readableBytes();
            final int readerIndex = buffer.readerIndex();
            final int maxBodySize = maxLength - size;
            assert maxBodySize >= 0;
            // adding 2 to account for both CR (if present) and LF
            // don't remove 2L: it's key to cover maxLength = Integer.MAX_VALUE
            final long maxBodySizeWithCRLF = maxBodySize + 2L;
            final int toProcess = (int) Math.min(maxBodySizeWithCRLF, readableBytes);
            final int toIndexExclusive = readerIndex + toProcess;
            assert toIndexExclusive >= readerIndex;
            final int indexOfLf = buffer.indexOf(readerIndex, toIndexExclusive, HttpConstants.LF);
            if (indexOfLf == -1) {
                if (readableBytes > maxBodySize) {
                    // TODO: Respond with Bad Request and discard the traffic
                    //    or close the connection.
                    //       No need to notify the upstream handlers - just log.
                    //       If decoding a response, just throw an exception.
                    throw newException(maxLength);
                }
                return null;
            }
            final int endOfSeqIncluded;
            if (indexOfLf > readerIndex && buffer.getByte(indexOfLf - 1) == HttpConstants.CR) {
                // Drop CR if we had a CRLF pair
                endOfSeqIncluded = indexOfLf - 1;
            } else {
                if (strictCRLFCheck != null) {
                    strictCRLFCheck.run();
                }
                endOfSeqIncluded = indexOfLf;
            }
            final int newSize = endOfSeqIncluded - readerIndex;
            if (newSize == 0) {
                seq.clear();
                buffer.readerIndex(indexOfLf + 1);
                return seq;
            }
            int size = this.size + newSize;
            if (size > maxLength) {
                throw newException(maxLength);
            }
            this.size = size;
            seq.clear();
            seq.writeBytes(buffer, readerIndex, newSize);
            buffer.readerIndex(indexOfLf + 1);
            return seq;
        }

        public void reset() {
            size = 0;
        }

        protected TooLongFrameException newException(int maxLength) {
            return new TooLongHttpHeaderException("HTTP header is larger than " + maxLength + " bytes.");
        }
    }\<close>}

  @{text maxBodySize} is non-negative by the @{verbatim \<open>assert\<close>} (natural subtraction is then exact).

  \<^bold>\<open>AF-18 (netty/netty#19194).\<close> The proposed change (switch @{text netty_fix_cr_at_limit}, copied to @{text netty_hp_cr_at_limit_waits}) replaces the condition
  of the throw in the Java above (@{verbatim \<open>HttpObjectDecoder.java:1332\<close>}) by

  @{verbatim \<open>                // If right at the limit, and the last readable byte is a CR,
                // then the next byte is needed to determine the outcome.
                if (readableBytes > maxBodySize &&
                        !(readableBytes == maxBodySize + 1 &&
                                buffer.getByte(readerIndex + maxBodySize) == HttpConstants.CR)) {\<close>}
\<close>

record netty_header_parser =
  netty_hp_max_length :: nat
  netty_hp_size :: nat
  netty_hp_cr_at_limit_waits :: bool

datatype netty_parse_outcome =
    Netty_parse_incomplete
  | Netty_parse_line \<open>int list\<close>
  | Netty_parse_throws netty_exception

record netty_parse_result =
  netty_pr_outcome :: netty_parse_outcome
  netty_pr_remaining :: \<open>int list\<close>
  netty_pr_parser :: netty_header_parser

definition netty_header_parser_new_exception :: \<open>nat \<Rightarrow> netty_exception\<close> where
  \<open>netty_header_parser_new_exception max_length = Too_long_http_header_exception\<close>

definition netty_header_parser_reset :: \<open>netty_header_parser \<Rightarrow> netty_header_parser\<close> where
  \<open>netty_header_parser_reset parser = parser\<lparr> netty_hp_size := 0 \<rparr>\<close>

definition netty_header_parser_parse ::
  \<open>(nat \<Rightarrow> netty_exception) \<Rightarrow> netty_header_parser \<Rightarrow> int list \<Rightarrow> netty_exception option \<Rightarrow> netty_parse_result\<close>
where
  \<open>netty_header_parser_parse new_exception parser buffer strict_crlf_check =
    (let readable_bytes = length buffer;
         reader_index = 0;
         max_body_size = netty_hp_max_length parser - netty_hp_size parser;
         max_body_size_with_crlf = max_body_size + 2;
         to_process = min max_body_size_with_crlf readable_bytes;
         to_index_exclusive = reader_index + to_process;
         index_of_lf = netty_buffer_index_of buffer reader_index to_index_exclusive 10
     in (case index_of_lf of
           None \<Rightarrow>
             (if readable_bytes > max_body_size \<and>
                 \<not> (netty_hp_cr_at_limit_waits parser \<and> readable_bytes = max_body_size + 1 \<and> buffer ! max_body_size = 13)
              then \<lparr> netty_pr_outcome = Netty_parse_throws (new_exception (netty_hp_max_length parser)),
                     netty_pr_remaining = buffer, netty_pr_parser = parser \<rparr>
              else \<lparr> netty_pr_outcome = Netty_parse_incomplete, netty_pr_remaining = buffer, netty_pr_parser = parser \<rparr>)
         | Some index_of_lf \<Rightarrow>
             (let end_of_seq_included =
                    (if index_of_lf > reader_index \<and> buffer ! (index_of_lf - 1) = 13
                     then Netty_returns (index_of_lf - 1)
                     else (case strict_crlf_check of
                             Some e \<Rightarrow> Netty_throws e
                           | None \<Rightarrow> Netty_returns index_of_lf))
              in (case end_of_seq_included of
                    Netty_throws e \<Rightarrow>
                      \<lparr> netty_pr_outcome = Netty_parse_throws e, netty_pr_remaining = buffer, netty_pr_parser = parser \<rparr>
                  | Netty_returns end_of_seq_included \<Rightarrow>
                      (let new_size = end_of_seq_included - reader_index;
                           rest = drop (index_of_lf + 1) buffer
                       in if new_size = 0
                          then \<lparr> netty_pr_outcome = Netty_parse_line [], netty_pr_remaining = rest, netty_pr_parser = parser \<rparr>
                          else
                            (let new_total_size = netty_hp_size parser + new_size
                             in if new_total_size > netty_hp_max_length parser
                                then \<lparr> netty_pr_outcome = Netty_parse_throws (new_exception (netty_hp_max_length parser)),
                                       netty_pr_remaining = buffer, netty_pr_parser = parser \<rparr>
                                else \<lparr> netty_pr_outcome = Netty_parse_line (take new_size (drop reader_index buffer)),
                                       netty_pr_remaining = rest,
                                       netty_pr_parser = parser\<lparr> netty_hp_size := new_total_size \<rparr> \<rparr>))))))\<close>

text \<open>
  @{verbatim \<open>LineParser\<close>} (the parser of the request line). It reads the decoder's @{verbatim \<open>currentState\<close>} and writes it
  (@{verbatim \<open>SKIP_INITIAL_LINE_CHARS\<close>} to @{verbatim \<open>READ_INITIAL\<close>}); the model passes in and returns the Boolean
  @{text \<open>currentState = SKIP_INITIAL_LINE_CHARS\<close>}. @{text netty_line_parser_skip_line_chars} returns what the Java
  returns (@{text Netty_skip_buffer_exhausted} for @{verbatim \<open>true\<close>}, @{text Netty_skip_done} for @{verbatim \<open>false\<close>}, or an
  exception) together with the bytes left in the buffer; as in the Java, bytes are consumed before the exceptions of
  the "all skipped" branch but not before the strict check of the first non-CRLF byte.

  [HttpObjectDecoder.java:1377-1426]
  @{verbatim \<open>    private final class LineParser extends HeaderParser {

        LineParser(ByteBuf seq, int maxLength) {
            super(seq, maxLength);
        }

        @Override
        public ByteBuf parse(ByteBuf buffer, Runnable strictCRLFCheck) {
            // Suppress a warning because HeaderParser.reset() is supposed to be called
            reset();
            final int readableBytes = buffer.readableBytes();
            if (readableBytes == 0) {
                return null;
            }
            if (currentState == State.SKIP_INITIAL_LINE_CHARS &&
                    skipLineChars(buffer, readableBytes, buffer.readerIndex(), strictCRLFCheck)) {
                return null;
            }
            return super.parse(buffer, strictCRLFCheck);
        }

        private boolean skipLineChars(ByteBuf buffer, int readableBytes, int readerIndex, Runnable strictCRLFCheck) {
            assert currentState == State.SKIP_INITIAL_LINE_CHARS;
            final int maxToSkip = Math.min(maxLength, readableBytes);
            final int firstNonLineIndex = buffer.forEachByte(readerIndex, maxToSkip,
                    strictCRLFCheck == null ? SKIP_CONTROL_CHARS_BYTES : ByteProcessor.FIND_NON_CRLF);
            if (firstNonLineIndex == -1) {
                buffer.skipBytes(maxToSkip);
                if (readableBytes > maxLength) {
                    throw newException(maxLength);
                }
                return true;
            }
            if (strictCRLFCheck != null) {
                final int b = buffer.getByte(firstNonLineIndex) & 0xFF;
                if (Character.isISOControl(b)) {
                    strictCRLFCheck.run();
                }
            }
            // from now on we don't care about control chars
            buffer.readerIndex(firstNonLineIndex);
            currentState = State.READ_INITIAL;
            return false;
        }

        @Override
        protected TooLongFrameException newException(int maxLength) {
            return new TooLongHttpLineException("An HTTP line is larger than " + maxLength + " bytes.");
        }
    }\<close>}
\<close>

datatype netty_skip_outcome =
    Netty_skip_buffer_exhausted
  | Netty_skip_done
  | Netty_skip_throws netty_exception

record netty_line_parse_result =
  netty_lpr_parse :: netty_parse_result
  netty_lpr_skipping :: bool

definition netty_line_parser_new_exception :: \<open>nat \<Rightarrow> netty_exception\<close> where
  \<open>netty_line_parser_new_exception max_length = Too_long_http_line_exception\<close>

definition netty_line_parser_skip_line_chars ::
  \<open>netty_header_parser \<Rightarrow> int list \<Rightarrow> netty_exception option \<Rightarrow> netty_skip_outcome \<times> int list\<close>
where
  \<open>netty_line_parser_skip_line_chars parser buffer strict_crlf_check =
    (let readable_bytes = length buffer;
         max_to_skip = min (netty_hp_max_length parser) readable_bytes;
         first_non_line_index =
           netty_for_each_byte
             (case strict_crlf_check of None \<Rightarrow> netty_skip_control_chars_bytes | Some _ \<Rightarrow> netty_find_non_crlf)
             buffer max_to_skip
     in (case first_non_line_index of
           None \<Rightarrow>
             (if readable_bytes > netty_hp_max_length parser
              then (Netty_skip_throws (netty_line_parser_new_exception (netty_hp_max_length parser)), drop max_to_skip buffer)
              else (Netty_skip_buffer_exhausted, drop max_to_skip buffer))
         | Some first_non_line_index \<Rightarrow>
             (case strict_crlf_check of
                Some e \<Rightarrow>
                  (if netty_character_is_iso_control (buffer ! first_non_line_index mod 256)
                   then (Netty_skip_throws e, buffer)
                   else (Netty_skip_done, drop first_non_line_index buffer))
              | None \<Rightarrow> (Netty_skip_done, drop first_non_line_index buffer))))\<close>

definition netty_line_parser_parse ::
  \<open>netty_header_parser \<Rightarrow> bool \<Rightarrow> int list \<Rightarrow> netty_exception option \<Rightarrow> netty_line_parse_result\<close>
where
  \<open>netty_line_parser_parse parser0 skipping buffer strict_crlf_check =
    (let parser = netty_header_parser_reset parser0;
         readable_bytes = length buffer
     in if readable_bytes = 0
        then \<lparr> netty_lpr_parse = \<lparr> netty_pr_outcome = Netty_parse_incomplete, netty_pr_remaining = buffer,
                                 netty_pr_parser = parser \<rparr>,
               netty_lpr_skipping = skipping \<rparr>
        else if skipping
        then (case netty_line_parser_skip_line_chars parser buffer strict_crlf_check of
                (Netty_skip_buffer_exhausted, rest) \<Rightarrow>
                  \<lparr> netty_lpr_parse = \<lparr> netty_pr_outcome = Netty_parse_incomplete, netty_pr_remaining = rest,
                                       netty_pr_parser = parser \<rparr>,
                    netty_lpr_skipping = True \<rparr>
              | (Netty_skip_throws e, rest) \<Rightarrow>
                  \<lparr> netty_lpr_parse = \<lparr> netty_pr_outcome = Netty_parse_throws e, netty_pr_remaining = rest,
                                       netty_pr_parser = parser \<rparr>,
                    netty_lpr_skipping = True \<rparr>
              | (Netty_skip_done, rest) \<Rightarrow>
                  \<lparr> netty_lpr_parse = netty_header_parser_parse netty_line_parser_new_exception parser rest strict_crlf_check,
                    netty_lpr_skipping = False \<rparr>)
        else \<lparr> netty_lpr_parse = netty_header_parser_parse netty_line_parser_new_exception parser buffer strict_crlf_check,
               netty_lpr_skipping = False \<rparr>)\<close>

section \<open>Splitting the initial line and header lines\<close>

text \<open>
  The helpers of @{verbatim \<open>splitInitialLine\<close>} and @{verbatim \<open>splitHeader\<close>}. The Java @{verbatim \<open>for\<close>} loops are tail-recursive
  functions over the index (@{text limit} is the Java @{verbatim \<open>end\<close>}).

  [HttpObjectDecoder.java:1230-1244]
  @{verbatim \<open>    private static int findNonSPLenient(byte[] sb, int offset, int end) {
        for (int result = offset; result < end; ++result) {
            byte c = sb[result];
            // See https://tools.ietf.org/html/rfc7230#section-3.5
            if (isSPLenient(c)) {
                continue;
            }
            if (isWhitespace(c)) {
                // Any other whitespace delimiter is invalid
                throw new IllegalArgumentException("Invalid separator");
            }
            return result;
        }
        return end;
    }\<close>}
\<close>

function netty_find_non_sp_lenient :: \<open>int list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat netty_result\<close> where
  \<open>netty_find_non_sp_lenient sb result limit =
    (if result < limit then
       (if netty_is_sp_lenient (sb ! result) then netty_find_non_sp_lenient sb (Suc result) limit
        else if netty_is_whitespace (sb ! result) then Netty_throws (Illegal_argument_exception ''Invalid separator'')
        else Netty_returns result)
     else Netty_returns limit)\<close>
  by pat_completeness auto
termination
  by (relation \<open>measure (\<lambda>(sb, result, limit). limit - result)\<close>) auto

text \<open>
  [HttpObjectDecoder.java:1246-1253]
  @{verbatim \<open>    private static int findSPLenient(byte[] sb, int offset, int end) {
        for (int result = offset; result < end; ++result) {
            if (isSPLenient(sb[result])) {
                return result;
            }
        }
        return end;
    }\<close>}
\<close>

function netty_find_sp_lenient :: \<open>int list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat\<close> where
  \<open>netty_find_sp_lenient sb result limit =
    (if result < limit then
       (if netty_is_sp_lenient (sb ! result) then result else netty_find_sp_lenient sb (Suc result) limit)
     else limit)\<close>
  by pat_completeness auto
termination
  by (relation \<open>measure (\<lambda>(sb, result, limit). limit - result)\<close>) auto

text \<open>
  Only OWS (SP, HTAB) is tolerated here; any other whitespace is an error. The message of the Java exception contains
  the offending byte, which is omitted.

  [HttpObjectDecoder.java:1282-1294]
  @{verbatim \<open>    private static int findNonWhitespace(byte[] sb, int offset, int end) {
        for (int result = offset; result < end; ++result) {
            byte c = sb[result];
            if (!isWhitespace(c)) {
                return result;
            } else if (!isOWS(c)) {
                // Only OWS is supported for whitespace
                throw new IllegalArgumentException("Invalid separator, only a single space or horizontal tab allowed," +
                        " but received a '" + c + "' (0x" + Integer.toHexString(c) + ")");
            }
        }
        return end;
    }\<close>}
\<close>

function netty_find_non_whitespace :: \<open>int list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat netty_result\<close> where
  \<open>netty_find_non_whitespace sb result limit =
    (if result < limit then
       (if \<not> netty_is_whitespace (sb ! result) then Netty_returns result
        else if \<not> netty_is_ows (sb ! result)
        then Netty_throws (Illegal_argument_exception ''Invalid separator, only a single space or horizontal tab allowed'')
        else netty_find_non_whitespace sb (Suc result) limit)
     else Netty_returns limit)\<close>
  by pat_completeness auto
termination
  by (relation \<open>measure (\<lambda>(sb, result, limit). limit - result)\<close>) auto

text \<open>
  Quirk: if no byte in @{text \<open>(start, end)\<close>} is a non-OWS byte, the result is 0, not @{text start}
  (the loop stops at @{verbatim \<open>result > start\<close>} and falls through to @{verbatim \<open>return 0\<close>}).
  The loop variable is a natural number counting down from @{text \<open>end - 1\<close>}; for @{text \<open>end = 0\<close>} the Java loop does
  not run either (the start value is -1).

  [HttpObjectDecoder.java:1296-1303]
  @{verbatim \<open>    private static int findEndOfString(byte[] sb, int start, int end) {
        for (int result = end - 1; result > start; --result) {
            if (!isOWS(sb[result])) {
                return result + 1;
            }
        }
        return 0;
    }\<close>}
\<close>

function netty_find_end_of_string_loop :: \<open>int list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat\<close> where
  \<open>netty_find_end_of_string_loop sb start result =
    (if start < result then
       (if \<not> netty_is_ows (sb ! result) then result + 1 else netty_find_end_of_string_loop sb start (result - 1))
     else 0)\<close>
  by pat_completeness auto
termination
  by (relation \<open>measure (\<lambda>(sb, start, result). result)\<close>) auto

definition netty_find_end_of_string :: \<open>int list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat\<close> where
  \<open>netty_find_end_of_string sb start limit = netty_find_end_of_string_loop sb start (limit - 1)\<close>

text \<open>
  The three words of the initial line. The hooks @{verbatim \<open>splitFirstWordInitialLine\<close>} etc. are overridden by
  nobody in @{verbatim \<open>HttpRequestDecoder\<close>}.

  [HttpObjectDecoder.java:1148-1158]
  @{verbatim \<open>    protected String splitFirstWordInitialLine(final byte[] asciiContent, int start, int length) {
        return langAsciiString(asciiContent, start, length);
    }

    protected String splitSecondWordInitialLine(final byte[] asciiContent, int start, int length) {
        return langAsciiString(asciiContent, start, length);
    }

    protected String splitThirdWordInitialLine(final byte[] asciiContent, int start, int length) {
        return langAsciiString(asciiContent, start, length);
    }\<close>}
\<close>

definition netty_split_first_word_initial_line :: \<open>int list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> string\<close> where
  \<open>netty_split_first_word_initial_line ascii_content start len = netty_lang_ascii_string ascii_content start len\<close>

definition netty_split_second_word_initial_line :: \<open>int list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> string\<close> where
  \<open>netty_split_second_word_initial_line ascii_content start len = netty_lang_ascii_string ascii_content start len\<close>

definition netty_split_third_word_initial_line :: \<open>int list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> string\<close> where
  \<open>netty_split_third_word_initial_line ascii_content start len = netty_lang_ascii_string ascii_content start len\<close>

text \<open>
  @{verbatim \<open>splitInitialLine\<close>} on the bytes of the line (@{verbatim \<open>asciiBuffer\<close>} with reader index and array offset 0). The
  first argument is @{verbatim \<open>isDecodingRequest()\<close>}. The line is non-empty in the decoder (leading CR/LF are skipped); for an
  empty line the Java reads @{verbatim \<open>asciiBytes[-1]\<close>} and the model throws @{text Index_out_of_bounds_exception}.
  The result is the triple of words (method, target, version for a request).
  The message of the exception contains the byte, which is omitted.

  [HttpObjectDecoder.java:1111-1146]
  @{verbatim \<open>    private String[] splitInitialLine(ByteBuf asciiBuffer) {
        final byte[] asciiBytes = asciiBuffer.array();

        final int arrayOffset = asciiBuffer.arrayOffset();

        final int startContent = arrayOffset + asciiBuffer.readerIndex();

        final int end = startContent + asciiBuffer.readableBytes();

        byte lastByte = asciiBytes[end - 1];
        if (isControlOrWhitespaceAsciiChar(lastByte)) {
            if (isDecodingRequest() || !isOWS(lastByte)) {
                // There should no extra control or whitespace char in case of a request.
                // In case of a response there might be a SP if there is no reason-phrase given.
                // See
                //  - https://datatracker.ietf.org/doc/html/rfc2616#section-5.1
                //  - https://datatracker.ietf.org/doc/html/rfc9112#name-status-line
                throw new IllegalArgumentException(
                        "Illegal character in request line: 0x" + Integer.toHexString(lastByte));
            }
        }

        final int aStart = findNonSPLenient(asciiBytes, startContent, end);
        final int aEnd = findSPLenient(asciiBytes, aStart, end);

        final int bStart = findNonSPLenient(asciiBytes, aEnd, end);
        final int bEnd = findSPLenient(asciiBytes, bStart, end);

        final int cStart = findNonSPLenient(asciiBytes, bEnd, end);
        final int cEnd = findEndOfString(asciiBytes, Math.max(cStart - 1, startContent), end);

        return new String[]{
                splitFirstWordInitialLine(asciiBytes, aStart, aEnd - aStart),
                splitSecondWordInitialLine(asciiBytes, bStart, bEnd - bStart),
                cStart < cEnd ? splitThirdWordInitialLine(asciiBytes, cStart, cEnd - cStart) : StringUtil.EMPTY_STRING};
    }\<close>}
\<close>

definition netty_split_initial_line_words ::
  \<open>int list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> string \<times> string \<times> string\<close> where
  \<open>netty_split_initial_line_words ascii_bytes start_content limit a_start a_end b_start b_end c_start =
    (let c_end = netty_find_end_of_string ascii_bytes (max (c_start - 1) start_content) limit
     in (netty_split_first_word_initial_line ascii_bytes a_start (a_end - a_start),
         netty_split_second_word_initial_line ascii_bytes b_start (b_end - b_start),
         if c_start < c_end then netty_split_third_word_initial_line ascii_bytes c_start (c_end - c_start) else []))\<close>

definition netty_split_initial_line :: \<open>bool \<Rightarrow> int list \<Rightarrow> (string \<times> string \<times> string) netty_result\<close> where
  \<open>netty_split_initial_line is_decoding_request ascii_bytes =
    (if ascii_bytes = [] then Netty_throws Index_out_of_bounds_exception
     else if netty_is_control_or_whitespace_ascii_char (last ascii_bytes)
             \<and> (is_decoding_request \<or> \<not> netty_is_ows (last ascii_bytes))
     then Netty_throws (Illegal_argument_exception ''Illegal character in request line'')
     else
       netty_bind (netty_find_non_sp_lenient ascii_bytes 0 (length ascii_bytes)) (\<lambda>a_start.
         let a_end = netty_find_sp_lenient ascii_bytes a_start (length ascii_bytes)
         in netty_bind (netty_find_non_sp_lenient ascii_bytes a_end (length ascii_bytes)) (\<lambda>b_start.
              let b_end = netty_find_sp_lenient ascii_bytes b_start (length ascii_bytes)
              in netty_bind (netty_find_non_sp_lenient ascii_bytes b_end (length ascii_bytes)) (\<lambda>c_start.
                   Netty_returns
                     (netty_split_initial_line_words ascii_bytes 0 (length ascii_bytes) a_start a_end b_start b_end
                        c_start)))))\<close>

text \<open>
  @{verbatim \<open>splitHeader\<close>} on the bytes of a header line. It returns the name (@{verbatim \<open>splitHeaderName\<close>}, an
  @{verbatim \<open>AsciiString\<close>} copy of the bytes, signed) and the value (the decoder's fields @{verbatim \<open>name\<close>} and @{verbatim \<open>value\<close>}).
  For a request, the name is not stopped at whitespace: @{verbatim \<open>"Transfer-Encoding : chunked"\<close>} has the name
  @{verbatim \<open>"Transfer-Encoding "\<close>}, which the name validator then rejects (@{text testWhitespace}).

  [HttpObjectDecoder.java:1226-1228]
  @{verbatim \<open>    protected AsciiString splitHeaderName(byte[] sb, int start, int length) {
        return new AsciiString(sb, start, length, true);
    }\<close>}
\<close>

definition netty_split_header_name :: \<open>int list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> netty_header_name\<close> where
  \<open>netty_split_header_name sb start len = take len (drop start sb)\<close>

text \<open>
  The two scanning loops of @{verbatim \<open>splitHeader\<close>}, as functions of the loop variable (result: the value of the variable
  when the loop ends).

  [HttpObjectDecoder.java:1177-1224]
  @{verbatim \<open>    private void splitHeader(byte[] line, int start, int length) {
        final int end = start + length;
        int nameEnd;
        final int nameStart = start;
        // hoist this load out of the loop, because it won't change!
        final boolean isDecodingRequest = isDecodingRequest();
        for (nameEnd = nameStart; nameEnd < end; nameEnd ++) {
            byte ch = line[nameEnd];
            // https://tools.ietf.org/html/rfc7230#section-3.2.4
            //
            // No whitespace is allowed between the header field-name and colon. In
            // the past, differences in the handling of such whitespace have led to
            // security vulnerabilities in request routing and response handling. A
            // server MUST reject any received request message that contains
            // whitespace between a header field-name and colon with a response code
            // of 400 (Bad Request). A proxy MUST remove any such whitespace from a
            // response message before forwarding the message downstream.
            if (ch == ':' ||
                    // In case of decoding a request we will just continue processing and header validation
                    // is done in the DefaultHttpHeaders implementation.
                    //
                    // In the case of decoding a response we will "skip" the whitespace.
                    (!isDecodingRequest && isOWS(ch))) {
                break;
            }
        }

        if (nameEnd == end) {
            // There was no colon present at all.
            throw new IllegalArgumentException("No colon found");
        }
        int colonEnd;
        for (colonEnd = nameEnd; colonEnd < end; colonEnd ++) {
            if (line[colonEnd] == ':') {
                colonEnd ++;
                break;
            }
        }
        name = splitHeaderName(line, nameStart, nameEnd - nameStart);
        final int valueStart = findNonWhitespace(line, colonEnd, end);
        if (valueStart == end) {
            value = StringUtil.EMPTY_STRING;
        } else {
            final int valueEnd = findEndOfString(line, start, end);
            // no need to make uses of the ByteBuf's toString ASCII method here, and risk to get JIT confused
            value = langAsciiString(line, valueStart, valueEnd - valueStart);
        }
    }\<close>}
\<close>

function netty_split_header_name_end :: \<open>bool \<Rightarrow> int list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat\<close> where
  \<open>netty_split_header_name_end is_decoding_request line name_end limit =
    (if name_end < limit then
       (if line ! name_end = 58 \<or> (\<not> is_decoding_request \<and> netty_is_ows (line ! name_end)) then name_end
        else netty_split_header_name_end is_decoding_request line (Suc name_end) limit)
     else name_end)\<close>
  by pat_completeness auto
termination
  by (relation \<open>measure (\<lambda>(is_decoding_request, line, name_end, limit). limit - name_end)\<close>) auto

function netty_split_header_colon_end :: \<open>int list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat\<close> where
  \<open>netty_split_header_colon_end line colon_end limit =
    (if colon_end < limit then
       (if line ! colon_end = 58 then Suc colon_end else netty_split_header_colon_end line (Suc colon_end) limit)
     else colon_end)\<close>
  by pat_completeness auto
termination
  by (relation \<open>measure (\<lambda>(line, colon_end, limit). limit - colon_end)\<close>) auto

definition netty_split_header :: \<open>bool \<Rightarrow> int list \<Rightarrow> (netty_header_name \<times> netty_header_value) netty_result\<close> where
  \<open>netty_split_header is_decoding_request line =
    (let start = 0;
         limit = start + length line;
         name_start = start;
         name_end = netty_split_header_name_end is_decoding_request line name_start limit
     in if name_end = limit then Netty_throws (Illegal_argument_exception ''No colon found'')
        else
          (let colon_end = netty_split_header_colon_end line name_end limit;
               name = netty_split_header_name line name_start (name_end - name_start)
           in netty_bind (netty_find_non_whitespace line colon_end limit) (\<lambda>value_start.
                if value_start = limit then Netty_returns (name, [])
                else
                  (let value_end = netty_find_end_of_string line start limit
                   in Netty_returns (name, netty_lang_ascii_string line value_start (value_end - value_start))))))\<close>

text \<open>
  The continuation (obs-fold) branch of @{verbatim \<open>readHeaders\<close>}: a line that starts with SP or HTAB while a header name is
  pending is appended to the pending value, trimmed and preceded by a single SP. @{text netty_is_continuation_line}
  is the condition (first argument: @{verbatim \<open>name != null\<close>}), @{text netty_append_continuation_line} the body (the line is
  the whole line content, @{verbatim \<open>startLine\<close>} is 0).

  [HttpObjectDecoder.java:795-800]
  @{verbatim \<open>            if (name != null && (firstChar == ' ' || firstChar == '\t')) {
                //please do not make one line from below code
                //as it breaks +XX:OptimizeStringConcat optimization
                String trimmedLine = langAsciiString(lineContent, startLine, lineLength).trim();
                String valueStr = value;
                value = valueStr + ' ' + trimmedLine;\<close>}
\<close>

definition netty_is_continuation_line :: \<open>bool \<Rightarrow> int \<Rightarrow> bool\<close> where
  \<open>netty_is_continuation_line name_is_set first_char = (name_is_set \<and> (first_char = 32 \<or> first_char = 9))\<close>

definition netty_append_continuation_line :: \<open>netty_header_value \<Rightarrow> int list \<Rightarrow> netty_header_value\<close> where
  \<open>netty_append_continuation_line value line_content =
    (let trimmed_line = netty_string_trim (netty_lang_ascii_string line_content 0 (length line_content));
         value_str = value
     in value_str @ CHR 0x20 # trimmed_line)\<close>

section \<open>Header validators and the header collection\<close>

text \<open>
  The token characters. The two 64-bit masks of @{verbatim \<open>HttpUtil\<close>} are transcribed in decimal
  (@{verbatim \<open>0x57ffffffc7fffffeL\<close>} = 6341068274398134270, @{verbatim \<open>0x3ff6cfa00000000L\<close>} = 288068722172624896; both are positive
  as @{verbatim \<open>long\<close>}); bit @{text n} of a mask is @{text \<open>(mask div 2^n) mod 2\<close>}. A negative (signed) byte is never a token
  character.

  [HttpUtil.java:833-844]
  @{verbatim \<open>    private static final long TOKEN_CHARS_HIGH = 0x57ffffffc7fffffeL;
    private static final long TOKEN_CHARS_LOW = 0x3ff6cfa00000000L;

    static boolean isValidTokenChar(byte octet) {
        if (octet < 0) {
            return false;
        }
        if (octet < 64) {
            return 0 != (TOKEN_CHARS_LOW & 1L << octet);
        }
        return 0 != (TOKEN_CHARS_HIGH & 1L << octet - 64);
    }\<close>}
\<close>

definition netty_token_chars_high :: int where
  \<open>netty_token_chars_high = 6341068274398134270\<close>

definition netty_token_chars_low :: int where
  \<open>netty_token_chars_low = 288068722172624896\<close>

definition netty_is_valid_token_char :: \<open>int \<Rightarrow> bool\<close> where
  \<open>netty_is_valid_token_char octet =
    (if octet < 0 then False
     else if octet < 64 then (netty_token_chars_low div 2 ^ nat octet) mod 2 \<noteq> 0
     else (netty_token_chars_high div 2 ^ nat (octet - 64)) mod 2 \<noteq> 0)\<close>

text \<open>
  Token validation of an @{verbatim \<open>AsciiString\<close>} (the header names produced by the decoder): the index of the first invalid
  byte, @{term None} for @{verbatim \<open>-1\<close>}.

  [HttpUtil.java:727-735]
  @{verbatim \<open>    private static int validateAsciiStringToken(AsciiString token) {
        byte[] array = token.array();
        for (int i = token.arrayOffset(), len = token.arrayOffset() + token.length(); i < len; i++) {
            if (!isValidTokenChar(array[i])) {
                return i - token.arrayOffset();
            }
        }
        return -1;
    }\<close>}
\<close>

definition netty_validate_ascii_string_token :: \<open>int list \<Rightarrow> nat option\<close> where
  \<open>netty_validate_ascii_string_token tok = netty_first_index (\<lambda>b. \<not> netty_is_valid_token_char b) tok\<close>

text \<open>
  Token validation of a @{verbatim \<open>String\<close>} (the HTTP method). A char above 0xFF is invalid; the others are tested as a
  signed byte.

  [HttpUtil.java:743-753]
  @{verbatim \<open>    private static int validateCharSequenceToken(CharSequence token) {
        for (int i = 0, len = token.length(); i < len; i++) {
            int value = token.charAt(i);
            // 1. Check for truncation (anything above 255)
            // 2. Check against the BitSet (isValidTokenChar handles 128-255 via bit < 0)
            if (value > 0xFF || !isValidTokenChar((byte) value)) {
                return i;
            }
        }
        return -1;
    }\<close>}
\<close>

definition netty_validate_char_sequence_token :: \<open>string \<Rightarrow> nat option\<close> where
  \<open>netty_validate_char_sequence_token tok =
    netty_first_index (\<lambda>c. \<not> netty_is_valid_token_char (netty_byte_of_octet c)) tok\<close>

text \<open>
  The header-value validation of a @{verbatim \<open>String\<close>} (the decoder's values are Java strings): the first char must be
  VCHAR or obs-text, the others VCHAR, obs-text, SP or HTAB.

  [HttpHeaderValidationUtil.java:104-113]
  @{verbatim \<open>    public static int validateValidHeaderValue(CharSequence value) {
        int length = value.length();
        if (length == 0) {
            return -1;
        }
        if (value instanceof AsciiString) {
            return verifyValidHeaderValueAsciiString((AsciiString) value);
        }
        return verifyValidHeaderValueCharSequence(value);
    }\<close>}

  [HttpHeaderValidationUtil.java:141-163]
  @{verbatim \<open>    private static int verifyValidHeaderValueCharSequence(CharSequence value) {
        // Validate value to field-content rule.
        //  field-content  = field-vchar [ 1*( SP / HTAB ) field-vchar ]
        //  field-vchar    = VCHAR / obs-text
        //  VCHAR          = %x21-7E ; visible (printing) characters
        //  obs-text       = %x80-FF
        //  SP             = %x20
        //  HTAB           = %x09 ; horizontal tab
        //  See: https://datatracker.ietf.org/doc/html/rfc7230#section-3.2
        //  And: https://datatracker.ietf.org/doc/html/rfc5234#appendix-B.1
        int b = value.charAt(0);
        if (b < 0x21 || b == 0x7F) {
            return 0;
        }
        int length = value.length();
        for (int i = 1; i < length; i++) {
            b = value.charAt(i);
            if (b < 0x20 && b != 0x09 || b == 0x7F) {
                return i;
            }
        }
        return -1;
    }\<close>}
\<close>

definition netty_verify_valid_header_value_char_sequence :: \<open>string \<Rightarrow> nat option\<close> where
  \<open>netty_verify_valid_header_value_char_sequence value =
    (let b = octet_code (hd value)
     in if b < 33 \<or> b = 127 then Some 0
        else
          (case netty_first_index (\<lambda>c. (octet_code c < 32 \<and> octet_code c \<noteq> 9) \<or> octet_code c = 127) (tl value) of
             None \<Rightarrow> None
           | Some i \<Rightarrow> Some (Suc i)))\<close>

definition netty_validate_valid_header_value :: \<open>string \<Rightarrow> nat option\<close> where
  \<open>netty_validate_valid_header_value value =
    (if length value = 0 then None else netty_verify_valid_header_value_char_sequence value)\<close>

text \<open>
  The name and value validators of the default headers factory (the messages' headers are created by
  @{verbatim \<open>DefaultHttpHeadersFactory.headersFactory()\<close>}, with validation on). The messages of the exceptions are omitted.

  [DefaultHttpHeadersFactory.java:30-43]
  @{verbatim \<open>    private static final NameValidator<CharSequence> DEFAULT_NAME_VALIDATOR = new NameValidator<CharSequence>() {
        @Override
        public void validateName(CharSequence name) {
            if (name == null || name.length() == 0) {
                throw new IllegalArgumentException("empty headers are not allowed [" + name + ']');
            }
            int index = HttpHeaderValidationUtil.validateToken(name);
            if (index != -1) {
                throw new IllegalArgumentException("a header name can only contain \"token\" characters, " +
                        "but found invalid character 0x" + Integer.toHexString(name.charAt(index)) +
                        " at index " + index + " of header '" + name + "'.");
            }
        }
    };\<close>}
\<close>

definition netty_default_name_validator :: \<open>netty_header_name \<Rightarrow> netty_exception option\<close> where
  \<open>netty_default_name_validator name =
    (if length name = 0 then Some (Illegal_argument_exception ''empty headers are not allowed'')
     else
       (case netty_validate_ascii_string_token name of
          Some _ \<Rightarrow> Some (Illegal_argument_exception ''a header name can only contain "token" characters'')
        | None \<Rightarrow> None))\<close>

text \<open>
  [DefaultHttpHeadersFactory.java:44-53]
  @{verbatim \<open>    private static final ValueValidator<CharSequence> DEFAULT_VALUE_VALIDATOR = new ValueValidator<CharSequence>() {
        @Override
        public void validate(CharSequence value) {
            int index = HttpHeaderValidationUtil.validateValidHeaderValue(value);
            if (index != -1) {
                throw new IllegalArgumentException("a header value contains prohibited character 0x" +
                        Integer.toHexString(value.charAt(index)) + " at index " + index + '.');
            }
        }
    };\<close>}
\<close>

definition netty_default_value_validator :: \<open>string \<Rightarrow> netty_exception option\<close> where
  \<open>netty_default_value_validator value =
    (case netty_validate_valid_header_value value of
       Some _ \<Rightarrow> Some (Illegal_argument_exception ''a header value contains prohibited character'')
     | None \<Rightarrow> None)\<close>

text \<open>
  The trailer name validator additionally rejects @{verbatim \<open>Content-Length\<close>}, @{verbatim \<open>Transfer-Encoding\<close>} and @{verbatim \<open>Trailer\<close>}
  (case-insensitively).

  [DefaultHttpHeadersFactory.java:54-65]
  @{verbatim \<open>    private static final NameValidator<CharSequence> DEFAULT_TRAILER_NAME_VALIDATOR =
            new NameValidator<CharSequence>() {
                @Override
                public void validateName(CharSequence name) {
                    DEFAULT_NAME_VALIDATOR.validateName(name);
                    if (HttpHeaderNames.CONTENT_LENGTH.contentEqualsIgnoreCase(name)
                            || HttpHeaderNames.TRANSFER_ENCODING.contentEqualsIgnoreCase(name)
                            || HttpHeaderNames.TRAILER.contentEqualsIgnoreCase(name)) {
                        throw new IllegalArgumentException("prohibited trailing header: " + name);
                    }
                }
            };\<close>}
\<close>

definition netty_header_name_content_length :: netty_header_name where
  \<open>netty_header_name_content_length = netty_bytes_of_string ''content-length''\<close>

definition netty_header_name_transfer_encoding :: netty_header_name where
  \<open>netty_header_name_transfer_encoding = netty_bytes_of_string ''transfer-encoding''\<close>

definition netty_header_name_trailer :: netty_header_name where
  \<open>netty_header_name_trailer = netty_bytes_of_string ''trailer''\<close>

definition netty_header_name_sec_websocket_key1 :: netty_header_name where
  \<open>netty_header_name_sec_websocket_key1 = netty_bytes_of_string ''sec-websocket-key1''\<close>

definition netty_header_name_sec_websocket_key2 :: netty_header_name where
  \<open>netty_header_name_sec_websocket_key2 = netty_bytes_of_string ''sec-websocket-key2''\<close>

definition netty_header_name_sec_websocket_origin :: netty_header_name where
  \<open>netty_header_name_sec_websocket_origin = netty_bytes_of_string ''sec-websocket-origin''\<close>

definition netty_header_name_sec_websocket_location :: netty_header_name where
  \<open>netty_header_name_sec_websocket_location = netty_bytes_of_string ''sec-websocket-location''\<close>

definition netty_header_value_chunked :: string where
  \<open>netty_header_value_chunked = ''chunked''\<close>

definition netty_default_trailer_name_validator :: \<open>netty_header_name \<Rightarrow> netty_exception option\<close> where
  \<open>netty_default_trailer_name_validator name =
    (case netty_default_name_validator name of
       Some e \<Rightarrow> Some e
     | None \<Rightarrow>
         (if netty_ascii_string_equals_ignore_case netty_header_name_content_length name
             \<or> netty_ascii_string_equals_ignore_case netty_header_name_transfer_encoding name
             \<or> netty_ascii_string_equals_ignore_case netty_header_name_trailer name
          then Some (Illegal_argument_exception ''prohibited trailing header'')
          else None))\<close>

text \<open>
  The header collection (@{verbatim \<open>DefaultHttpHeaders\<close>}): an insertion-ordered list of name/value pairs. @{verbatim \<open>add\<close>} runs the
  name validator, then the value validator, before inserting. Name lookups are case-insensitive
  (@{verbatim \<open>AsciiString.CASE_INSENSITIVE_HASHER\<close>}).

  [DefaultHeaders.java:328-336]
  @{verbatim \<open>    public T add(K name, V value) {
        validateName(nameValidator, true, name);
        validateValue(valueValidator, name, value);
        checkNotNull(value, "value");
        int h = hashingStrategy.hashCode(name);
        int i = index(h);
        add0(h, i, name, value);
        return thisT();
    }\<close>}
\<close>

definition netty_headers_add_with ::
  \<open>(netty_header_name \<Rightarrow> netty_exception option) \<Rightarrow> (string \<Rightarrow> netty_exception option) \<Rightarrow> netty_headers \<Rightarrow>
    netty_header_name \<Rightarrow> netty_header_value \<Rightarrow> netty_headers netty_result\<close> where
  \<open>netty_headers_add_with name_validator value_validator headers name value =
    (case name_validator name of
       Some e \<Rightarrow> Netty_throws e
     | None \<Rightarrow>
         (case value_validator value of
            Some e \<Rightarrow> Netty_throws e
          | None \<Rightarrow> Netty_returns (headers @ [(name, value)])))\<close>

definition netty_headers_add :: \<open>netty_headers \<Rightarrow> netty_header_name \<Rightarrow> netty_header_value \<Rightarrow> netty_headers netty_result\<close> where
  \<open>netty_headers_add = netty_headers_add_with netty_default_name_validator netty_default_value_validator\<close>

definition netty_trailers_add :: \<open>netty_headers \<Rightarrow> netty_header_name \<Rightarrow> netty_header_value \<Rightarrow> netty_headers netty_result\<close> where
  \<open>netty_trailers_add = netty_headers_add_with netty_default_trailer_name_validator netty_default_value_validator\<close>

definition netty_headers_get_all :: \<open>netty_headers \<Rightarrow> netty_header_name \<Rightarrow> netty_header_value list\<close> where
  \<open>netty_headers_get_all headers name =
    map snd (filter (\<lambda>nv. netty_ascii_string_equals_ignore_case (fst nv) name) headers)\<close>

definition netty_headers_contains :: \<open>netty_headers \<Rightarrow> netty_header_name \<Rightarrow> bool\<close> where
  \<open>netty_headers_contains headers name = (netty_headers_get_all headers name \<noteq> [])\<close>

text \<open>
  @{verbatim \<open>HttpHeaders.containsValue(name, value, ignoreCase)\<close>}. The Java scans each comma-separated element of each field
  value with @{verbatim \<open>containsCommaSeparatedTrimmed\<close>}: elements are trimmed with @{verbatim \<open>AsciiString.trim\<close>} (chars at most 0x20)
  and compared. The model tests every piece of @{term netty_split_at_comma}. This differs from the Java only for a trailing empty
  piece (@{verbatim \<open>begin < rawNext.length()\<close>} is false), which is skipped there; since the expected value is never empty in
  the uses below (@{verbatim \<open>chunked\<close>}), the result is the same.

  [HttpHeaders.java:1600-1608]
  @{verbatim \<open>    public boolean containsValue(CharSequence name, CharSequence value, boolean ignoreCase) {
        Iterator<? extends CharSequence> itr = valueCharSequenceIterator(name);
        while (itr.hasNext()) {
            if (containsCommaSeparatedTrimmed(itr.next(), value, ignoreCase)) {
                return true;
            }
        }
        return false;
    }\<close>}

  [HttpHeaders.java:1610-1654]
  @{verbatim \<open>    private static boolean containsCommaSeparatedTrimmed(CharSequence rawNext, CharSequence expected,
                                                         boolean ignoreCase) {
        int begin = 0;
        int end;
        if (ignoreCase) {
            if ((end = AsciiString.indexOf(rawNext, ',', begin)) == -1) {
                if (contentEqualsIgnoreCase(trim(rawNext), expected)) {
                    return true;
                }
            } else {
                do {
                    if (contentEqualsIgnoreCase(trim(rawNext.subSequence(begin, end)), expected)) {
                        return true;
                    }
                    begin = end + 1;
                } while ((end = AsciiString.indexOf(rawNext, ',', begin)) != -1);

                if (begin < rawNext.length()) {
                    if (contentEqualsIgnoreCase(trim(rawNext.subSequence(begin, rawNext.length())), expected)) {
                        return true;
                    }
                }
            }
        } else {
            if ((end = AsciiString.indexOf(rawNext, ',', begin)) == -1) {
                if (contentEquals(trim(rawNext), expected)) {
                    return true;
                }
            } else {
                do {
                    if (contentEquals(trim(rawNext.subSequence(begin, end)), expected)) {
                        return true;
                    }
                    begin = end + 1;
                } while ((end = AsciiString.indexOf(rawNext, ',', begin)) != -1);

                if (begin < rawNext.length()) {
                    if (contentEquals(trim(rawNext.subSequence(begin, rawNext.length())), expected)) {
                        return true;
                    }
                }
            }
        }
        return false;
    }\<close>}
\<close>

definition netty_content_equals :: \<open>bool \<Rightarrow> string \<Rightarrow> string \<Rightarrow> bool\<close> where
  \<open>netty_content_equals ignore_case a b = (if ignore_case then netty_content_equals_ignore_case a b else a = b)\<close>

definition netty_contains_comma_separated_trimmed :: \<open>string \<Rightarrow> string \<Rightarrow> bool \<Rightarrow> bool\<close> where
  \<open>netty_contains_comma_separated_trimmed raw_next expected ignore_case =
    (\<exists>piece \<in> set (netty_split_at_comma raw_next). netty_content_equals ignore_case (netty_string_trim piece) expected)\<close>

text \<open>
  AF-24 (assumed fix, no Java): the pieces of a list-valued field for the RFC 9110 section 5.6.1.2 list syntax, where a comma inside a quoted-string (with
  backslash escapes inside it) does not separate members. The state is (inside a quoted-string, previous character was a backslash in a quoted-string).
\<close>

primrec netty_split_quote_aware :: \<open>bool \<Rightarrow> bool \<Rightarrow> string \<Rightarrow> string \<Rightarrow> string list\<close> where
  \<open>netty_split_quote_aware quoted escaped current [] = [rev current]\<close>
| \<open>netty_split_quote_aware quoted escaped current (c # cs) =
    (if escaped then netty_split_quote_aware quoted False (c # current) cs
     else if quoted \<and> c = CHR 0x5C then netty_split_quote_aware quoted True (c # current) cs
     else if c = CHR 0x22 then netty_split_quote_aware (\<not> quoted) False (c # current) cs
     else if c = CHR 0x2C \<and> \<not> quoted then rev current # netty_split_quote_aware quoted False [] cs
     else netty_split_quote_aware quoted False (c # current) cs)\<close>

text \<open>The pieces of one field value: Netty's split at every comma, or (AF-24) the quote-aware split.\<close>

definition netty_te_split :: \<open>bool \<Rightarrow> string \<Rightarrow> string list\<close> where
  \<open>netty_te_split quote_aware value =
    (if quote_aware then netty_split_quote_aware False False [] value else netty_split_at_comma value)\<close>

definition netty_contains_comma_separated_trimmed_in :: \<open>bool \<Rightarrow> string \<Rightarrow> string \<Rightarrow> bool \<Rightarrow> bool\<close> where
  \<open>netty_contains_comma_separated_trimmed_in quote_aware raw_next expected ignore_case =
    (\<exists>piece \<in> set (netty_te_split quote_aware raw_next). netty_content_equals ignore_case (netty_string_trim piece) expected)\<close>

definition netty_headers_contains_value :: \<open>netty_headers \<Rightarrow> netty_header_name \<Rightarrow> string \<Rightarrow> bool \<Rightarrow> bool\<close> where
  \<open>netty_headers_contains_value headers name value ignore_case =
    (\<exists>raw_next \<in> set (netty_headers_get_all headers name). netty_contains_comma_separated_trimmed raw_next value ignore_case)\<close>

section \<open>Content-Length, Transfer-Encoding and WebSocket body length\<close>

text \<open>
  @{verbatim \<open>HttpUtil.isTransferEncodingChunked\<close>}.

  [HttpUtil.java:359-361]
  @{verbatim \<open>    public static boolean isTransferEncodingChunked(HttpMessage message) {
        return message.headers().containsValue(HttpHeaderNames.TRANSFER_ENCODING, HttpHeaderValues.CHUNKED, true);
    }\<close>}
\<close>

definition netty_is_transfer_encoding_chunked :: \<open>netty_headers \<Rightarrow> bool\<close> where
  \<open>netty_is_transfer_encoding_chunked headers =
    netty_headers_contains_value headers netty_header_name_transfer_encoding netty_header_value_chunked True\<close>

text \<open>
  @{text netty_is_transfer_encoding_chunked_in}: the same test with the pieces chosen by AF-24 (@{const netty_fix_quoted_transfer_coding}).
\<close>

definition netty_is_transfer_encoding_chunked_in :: \<open>netty_assumed_fixes \<Rightarrow> netty_headers \<Rightarrow> bool\<close> where
  \<open>netty_is_transfer_encoding_chunked_in fixes headers =
    (\<exists>raw_next \<in> set (netty_headers_get_all headers netty_header_name_transfer_encoding).
       netty_contains_comma_separated_trimmed_in (netty_fix_quoted_transfer_coding fixes) raw_next netty_header_value_chunked True)\<close>

text \<open>
  @{verbatim \<open>HttpObjectDecoder.isLastTransferEncodingChunked\<close>} on the list of @{verbatim \<open>Transfer-Encoding\<close>} field values. The
  elements of a field are trimmed of SP and HTAB only. The two nested loops become two primitive recursions: over the
  (already trimmed) pieces of one field, with the state @{verbatim \<open>chunkedSeen\<close>}, @{verbatim \<open>lastChunked\<close>} threaded through, and over the
  fields. The condition @{verbatim \<open>end - start == chunkedLength\<close>} together with @{verbatim \<open>regionMatches(true, ...)\<close>} is equality
  of the trimmed piece with @{verbatim \<open>chunked\<close>}, ignoring case.

  [HttpObjectDecoder.java:897-931]
  @{verbatim \<open>    private static boolean isLastTransferEncodingChunked(List<String> transferEncodingFields) {
        boolean chunkedSeen = false;
        boolean lastChunked = false;
        int chunkedLength = HttpHeaderValues.CHUNKED.length();
        for (int i = 0; i < transferEncodingFields.size(); ++i) {
            String value = transferEncodingFields.get(i);
            int start = 0;
            while (start <= value.length()) {
                int comma = value.indexOf(',', start);
                int end = comma == -1 ? value.length() : comma;
                while (start < end && (value.charAt(start) == ' ' || value.charAt(start) == '\t')) {
                    ++start;
                }
                while (end > start && (value.charAt(end - 1) == ' ' || value.charAt(end - 1) == '\t')) {
                    --end;
                }
                if (start < end) {
                    lastChunked = end - start == chunkedLength &&
                            HttpHeaderValues.CHUNKED.regionMatches(true, 0, value, start, chunkedLength);
                    if (lastChunked) {
                        if (chunkedSeen) {
                            throw new IllegalArgumentException(
                                    "chunked transfer coding must not be applied more than once");
                        }
                        chunkedSeen = true;
                    }
                }
                if (comma == -1) {
                    break;
                }
                start = comma + 1;
            }
        }
        return lastChunked;
    }\<close>}
\<close>

definition netty_trim_ows :: \<open>string \<Rightarrow> string\<close> where
  \<open>netty_trim_ows s =
    (let ows = (\<lambda>c. c = CHR 0x20 \<or> c = CHR 0x09) in rev (dropWhile ows (rev (dropWhile ows s))))\<close>

primrec netty_te_chunked_pieces :: \<open>string list \<Rightarrow> bool \<Rightarrow> bool \<Rightarrow> (bool \<times> bool) netty_result\<close> where
  \<open>netty_te_chunked_pieces [] chunked_seen last_chunked = Netty_returns (chunked_seen, last_chunked)\<close>
| \<open>netty_te_chunked_pieces (piece # pieces) chunked_seen last_chunked =
    (if piece = [] then netty_te_chunked_pieces pieces chunked_seen last_chunked
     else if netty_content_equals_ignore_case piece netty_header_value_chunked
     then
       (if chunked_seen
        then Netty_throws (Illegal_argument_exception ''chunked transfer coding must not be applied more than once'')
        else netty_te_chunked_pieces pieces True True)
     else netty_te_chunked_pieces pieces chunked_seen False)\<close>

primrec netty_te_chunked_fields :: \<open>bool \<Rightarrow> string list \<Rightarrow> bool \<Rightarrow> bool \<Rightarrow> bool netty_result\<close> where
  \<open>netty_te_chunked_fields quote_aware [] chunked_seen last_chunked = Netty_returns last_chunked\<close>
| \<open>netty_te_chunked_fields quote_aware (value # values) chunked_seen last_chunked =
    (case netty_te_chunked_pieces (map netty_trim_ows (netty_te_split quote_aware value)) chunked_seen last_chunked of
       Netty_throws e \<Rightarrow> Netty_throws e
     | Netty_returns state \<Rightarrow> netty_te_chunked_fields quote_aware values (fst state) (snd state))\<close>

text \<open>The first argument of these functions selects the AF-24 split; @{term False} is the Java.\<close>

definition netty_is_last_transfer_encoding_chunked_with :: \<open>bool \<Rightarrow> string list \<Rightarrow> bool netty_result\<close> where
  \<open>netty_is_last_transfer_encoding_chunked_with quote_aware transfer_encoding_fields =
    netty_te_chunked_fields quote_aware transfer_encoding_fields False False\<close>

abbreviation netty_is_last_transfer_encoding_chunked :: \<open>string list \<Rightarrow> bool netty_result\<close> where
  \<open>netty_is_last_transfer_encoding_chunked \<equiv> netty_is_last_transfer_encoding_chunked_with False\<close>

text \<open>
  AF-24 (assumed fix, no Java): the Java splits a @{verbatim \<open>Transfer-Encoding\<close>} value at every comma (@{verbatim \<open>isLastTransferEncodingChunked\<close>}
  above, @{verbatim \<open>containsCommaSeparatedTrimmed\<close>} for @{verbatim \<open>isTransferEncodingChunked\<close>}), whereas the list syntax of RFC 9110 section 5.6.1.2 does not
  split inside a quoted-string. A value whose parameter opens a quoted-string, such as @{verbatim \<open>x;p=\<close>}, a double quote, then @{verbatim \<open>a,chunked\<close>}, is one list member for the RFC (a coding @{verbatim \<open>x\<close>}, not chunked) and
  two pieces for Netty, the last of which is @{verbatim \<open>chunked\<close>}. The fix (the field @{text netty_fix_quoted_transfer_coding}) splits with @{const netty_split_quote_aware}
  in the two places that look at the pieces (@{const netty_is_transfer_encoding_chunked_in} and @{const netty_te_chunked_fields}).
\<close>

text \<open>
  AF-31 (assumed fix, no Java): @{verbatim \<open>isLastTransferEncodingChunked\<close>} and @{verbatim \<open>isTransferEncodingChunked\<close>} (HttpObjectDecoder.java L897-931, HttpUtil.java L359-361) compare a whole trimmed
  list member with @{verbatim \<open>chunked\<close>}. A member @{verbatim \<open>chunked;a=b\<close>} is therefore not chunked for Netty, while for the profile its coding name is @{verbatim \<open>chunked\<close>} (RFC 9112 section 7.1: the chunked coding
  has no parameters, R9112-7.1-04). @{verbatim \<open>Transfer-Encoding: chunked;a=b, chunked\<close>} is then one chunked coding for Netty and two for the profile. The fix rejects such a member.
  The coding name is the part up to the first SP, HTAB or semicolon, as @{text coding_name} of the profile.
\<close>

definition netty_chunked_with_parameters_piece :: \<open>string \<Rightarrow> bool\<close> where
  \<open>netty_chunked_with_parameters_piece piece =
    (let name = takeWhile (\<lambda>c. c \<noteq> CHR 0x3B \<and> c \<noteq> CHR 0x20 \<and> c \<noteq> CHR 0x09) piece
     in netty_content_equals True name netty_header_value_chunked \<and> length name < length piece)\<close>

definition netty_te_has_chunked_parameters :: \<open>netty_assumed_fixes \<Rightarrow> string list \<Rightarrow> bool\<close> where
  \<open>netty_te_has_chunked_parameters fixes te_fields =
    (netty_fix_transfer_encoding_chunked_parameters fixes \<and>
     (\<exists>value \<in> set te_fields. \<exists>piece \<in> set (netty_te_split (netty_fix_quoted_transfer_coding fixes) value).
        netty_chunked_with_parameters_piece (netty_string_trim piece)))\<close>

definition netty_is_last_transfer_encoding_chunked_in ::
  \<open>netty_assumed_fixes \<Rightarrow> string list \<Rightarrow> bool netty_result\<close> where
  \<open>netty_is_last_transfer_encoding_chunked_in fixes te_fields =
    netty_is_last_transfer_encoding_chunked_with (netty_fix_quoted_transfer_coding fixes) te_fields\<close>

text \<open>
  @{verbatim \<open>Long.parseLong(String)\<close>} for the chars 0..255: an optional sign, then one or more ASCII digits, the value in the
  range of a Java @{verbatim \<open>long\<close>}; otherwise a @{verbatim \<open>NumberFormatException\<close>}.
\<close>

definition netty_parse_long_digits :: \<open>string \<Rightarrow> bool \<Rightarrow> int netty_result\<close> where
  \<open>netty_parse_long_digits ds negative =
    (if ds = [] \<or> \<not> list_all netty_character_is_digit ds
     then Netty_throws (Number_format_exception ''For input string'')
     else
       (let n = foldl (\<lambda>acc c. acc * 10 + int (octet_code c - 48)) 0 ds;
            v = (if negative then - n else n)
        in if - (2 ^ 63) \<le> v \<and> v \<le> 2 ^ 63 - 1 then Netty_returns v
           else Netty_throws (Number_format_exception ''For input string'')))\<close>

definition netty_long_parse_long :: \<open>string \<Rightarrow> int netty_result\<close> where
  \<open>netty_long_parse_long s =
    (case s of
       [] \<Rightarrow> Netty_throws (Number_format_exception ''For input string'')
     | c # cs \<Rightarrow>
         (if c = CHR 0x2D then netty_parse_long_digits cs True
          else if c = CHR 0x2B then netty_parse_long_digits cs False
          else netty_parse_long_digits s False))\<close>

text \<open>
  The final steps of @{verbatim \<open>normalizeAndGetContentLength\<close>}, once the single field value is known. @{verbatim \<open>checkPositiveOrZero\<close>}
  throws @{verbatim \<open>IllegalArgumentException\<close>} for a negative value (impossible after the digit check, kept for fidelity).
  The messages of the exceptions contain the field values and are shortened.

  [HttpUtil.java:636-699]
  @{verbatim \<open>    public static long normalizeAndGetContentLength(
            List<? extends CharSequence> contentLengthFields, @SuppressWarnings("unused") boolean isHttp10OrEarlier,
            boolean allowDuplicateContentLengths) {
        if (contentLengthFields.isEmpty()) {
            return -1;
        }

        // Guard against multiple Content-Length headers as stated in
        // https://tools.ietf.org/html/rfc7230#section-3.3.2:
        //
        // If a message is received that has multiple Content-Length header
        //   fields with field-values consisting of the same decimal value, or a
        //   single Content-Length header field with a field value containing a
        //   list of identical decimal values (e.g., "Content-Length: 42, 42"),
        //   indicating that duplicate Content-Length header fields have been
        //   generated or combined by an upstream message processor, then the
        //   recipient MUST either reject the message as invalid or replace the
        //   duplicated field-values with a single valid Content-Length field
        //   containing that decimal value prior to determining the message body
        //   length or forwarding the message.
        String firstField = contentLengthFields.get(0).toString();
        boolean multipleContentLengths =
                contentLengthFields.size() > 1 || firstField.indexOf(COMMA) >= 0;

        if (multipleContentLengths) {
            if (allowDuplicateContentLengths) {
                // Find and enforce that all Content-Length values are the same
                String firstValue = null;
                for (CharSequence field : contentLengthFields) {
                    String[] tokens = field.toString().split(COMMA_STRING, -1);
                    for (String token : tokens) {
                        String trimmed = token.trim();
                        if (firstValue == null) {
                            firstValue = trimmed;
                        } else if (!trimmed.equals(firstValue)) {
                            throw new IllegalArgumentException(
                                    "Multiple Content-Length values found: " + contentLengthFields);
                        }
                    }
                }
                // Replace the duplicated field-values with a single valid Content-Length field
                firstField = firstValue;
            } else {
                // Reject the message as invalid
                throw new IllegalArgumentException(
                        "Multiple Content-Length values found: " + contentLengthFields);
            }
        }
        // Ensure we not allow sign as part of the content-length:
        // See https://github.com/squid-cache/squid/security/advisories/GHSA-qf3v-rc95-96j5
        if (firstField.isEmpty() || !Character.isDigit(firstField.charAt(0))) {
            // Reject the message as invalid
            throw new IllegalArgumentException(
                    "Content-Length value is not a number: " + firstField);
        }
        try {
            final long value = Long.parseLong(firstField);
            return checkPositiveOrZero(value, "Content-Length value");
        } catch (NumberFormatException e) {
            // Reject the message as invalid
            throw new IllegalArgumentException(
                    "Content-Length value is not a number: " + firstField, e);
        }
    }\<close>}
\<close>

definition netty_content_length_value_parse :: \<open>string \<Rightarrow> int netty_result\<close> where
  \<open>netty_content_length_value_parse first_field =
    (if first_field = [] \<or> \<not> netty_character_is_digit (hd first_field)
     then Netty_throws (Illegal_argument_exception ''Content-Length value is not a number'')
     else
       (case netty_long_parse_long first_field of
          Netty_throws _ \<Rightarrow> Netty_throws (Illegal_argument_exception ''Content-Length value is not a number'')
        | Netty_returns value \<Rightarrow>
            (if value < 0 then Netty_throws (Illegal_argument_exception ''Content-Length value must be >= 0'')
             else Netty_returns value)))\<close>

definition netty_normalize_and_get_content_length :: \<open>string list \<Rightarrow> bool \<Rightarrow> int netty_result\<close> where
  \<open>netty_normalize_and_get_content_length content_length_fields allow_duplicate_content_lengths =
    (if content_length_fields = [] then Netty_returns (- 1)
     else
       (let first_field = hd content_length_fields;
            multiple_content_lengths = (length content_length_fields > 1 \<or> CHR 0x2C \<in> set first_field);
            tokens = map netty_string_trim (concat (map netty_split_at_comma content_length_fields))
        in if multiple_content_lengths
           then
             (if allow_duplicate_content_lengths
              then
                (if list_all (\<lambda>trimmed. trimmed = hd tokens) tokens
                 then netty_content_length_value_parse (hd tokens)
                 else Netty_throws (Illegal_argument_exception ''Multiple Content-Length values found''))
              else Netty_throws (Illegal_argument_exception ''Multiple Content-Length values found''))
           else netty_content_length_value_parse first_field))\<close>

text \<open>
  The WebSocket (Hixie-76) body length. AF-07 removes the request branch: the assumed fix never derives a body length
  from @{verbatim \<open>Sec-WebSocket-Key1/2\<close>}. The kind of message is its start line: a request has a method name, a response has a
  status code.

  [HttpUtil.java:262-283]
  @{verbatim \<open>    static int getWebSocketContentLength(HttpMessage message) {
        // WebSocket messages have constant content-lengths.
        HttpHeaders h = message.headers();
        if (message instanceof HttpRequest) {
            HttpRequest req = (HttpRequest) message;
            if (HttpMethod.GET.equals(req.method()) &&
                    h.contains(HttpHeaderNames.SEC_WEBSOCKET_KEY1) &&
                    h.contains(HttpHeaderNames.SEC_WEBSOCKET_KEY2)) {
                return 8;
            }
        } else if (message instanceof HttpResponse) {
            HttpResponse res = (HttpResponse) message;
            if (res.status().code() == 101 &&
                    h.contains(HttpHeaderNames.SEC_WEBSOCKET_ORIGIN) &&
                    h.contains(HttpHeaderNames.SEC_WEBSOCKET_LOCATION)) {
                return 16;
            }
        }

        // Not a web socket message
        return -1;
    }\<close>}
\<close>

datatype netty_message_kind = Netty_request_message string | Netty_response_message nat

definition netty_get_web_socket_content_length :: \<open>netty_headers \<Rightarrow> netty_message_kind \<Rightarrow> int\<close> where
  \<open>netty_get_web_socket_content_length h message =
    (case message of
       Netty_request_message request_method \<Rightarrow>
         (if request_method = ''GET'' \<and> netty_headers_contains h netty_header_name_sec_websocket_key1
             \<and> netty_headers_contains h netty_header_name_sec_websocket_key2
          then 8 else - 1)
     | Netty_response_message code \<Rightarrow>
         (if code = 101 \<and> netty_headers_contains h netty_header_name_sec_websocket_origin
             \<and> netty_headers_contains h netty_header_name_sec_websocket_location
          then 16 else - 1))\<close>

definition netty_get_web_socket_content_length_assumed_fix_af_07 :: \<open>netty_headers \<Rightarrow> netty_message_kind \<Rightarrow> int\<close> where
  \<open>netty_get_web_socket_content_length_assumed_fix_af_07 h message =
    (case message of
       Netty_request_message _ \<Rightarrow> - 1
     | Netty_response_message _ \<Rightarrow> netty_get_web_socket_content_length h message)\<close>

definition netty_get_web_socket_content_length_in ::
  \<open>netty_assumed_fixes \<Rightarrow> netty_headers \<Rightarrow> netty_message_kind \<Rightarrow> int\<close> where
  \<open>netty_get_web_socket_content_length_in fixes h message =
    (if netty_fix_websocket_content_length fixes
     then netty_get_web_socket_content_length_assumed_fix_af_07 h message
     else netty_get_web_socket_content_length h message)\<close>

section \<open>Request line: method, URI and HTTP version\<close>

text \<open>
  @{verbatim \<open>HttpUtil.validateRequestLineTokens\<close>}, called by the @{verbatim \<open>DefaultHttpRequest\<close>} constructor. The decoder only creates
  plain @{verbatim \<open>HttpMethod\<close>} instances, so the first branch (for subclasses) is never taken and is omitted; only the URI
  is checked, for a char that is a control char, SP or DEL.

  [HttpUtil.java:78-91]
  @{verbatim \<open>    static void validateRequestLineTokens(HttpMethod method, String uri) {
        // The HttpVersion class does its own validation, and it's not possible for subclasses to circumvent it.
        // The HttpMethod class does its own validation, but subclasses might circumvent it.
        if (method.getClass() != HttpMethod.class) {
            if (!isEncodingSafeStartLineToken(method.asciiName())) {
                throw new IllegalArgumentException(
                        "The HTTP method name contain illegal characters: " + method.asciiName());
            }
        }

        if (!isEncodingSafeStartLineToken(uri)) {
            throw new IllegalArgumentException("The URI contain illegal characters: " + uri);
        }
    }\<close>}

  [HttpUtil.java:105-117]
  @{verbatim \<open>    public static boolean isEncodingSafeStartLineToken(CharSequence token) {
        int lenBytes = token.length();
        for (int i = 0; i < lenBytes; i++) {
            char ch = token.charAt(i);
            // Reject all control characters (0x00-0x1F), SP (0x20) and DEL (0x7F).
            // Lenient parsers may treat any of these (e.g. HTAB, VT, FF, bare CR) as separators in the start line,
            // and C-string based parsers will truncate at NUL.
            if (ch <= ' ' || ch == 0x7F) {
                return false;
            }
        }
        return true;
    }\<close>}
\<close>

definition netty_is_encoding_safe_start_line_token :: \<open>string \<Rightarrow> bool\<close> where
  \<open>netty_is_encoding_safe_start_line_token tok = list_all (\<lambda>ch. \<not> (octet_code ch \<le> 32 \<or> octet_code ch = 127)) tok\<close>

definition netty_validate_request_line_tokens :: \<open>string \<Rightarrow> string \<Rightarrow> netty_exception option\<close> where
  \<open>netty_validate_request_line_tokens request_method request_uri =
    (if netty_is_encoding_safe_start_line_token request_uri then None
     else Some (Illegal_argument_exception ''The URI contain illegal characters''))\<close>

text \<open>
  @{verbatim \<open>HttpMethod.valueOf\<close>}: a method is its name. The ten constants are returned as they are; any other name goes
  through the constructor, which requires a non-empty token.

  [HttpMethod.java:99-122]
  @{verbatim \<open>    public static HttpMethod valueOf(String name) {
        if (name.equals("GET")) {
            return HttpMethod.GET;
        } else if (name.equals("POST")) {
            return HttpMethod.POST;
        } else if (name.equals("PUT")) {
            return HttpMethod.PUT;
        } else if (name.equals("CONNECT")) {
            return HttpMethod.CONNECT;
        } else if (name.equals("OPTIONS")) {
            return HttpMethod.OPTIONS;
        } else if (name.equals("HEAD")) {
            return HttpMethod.HEAD;
        } else if (name.equals("PATCH")) {
            return HttpMethod.PATCH;
        } else if (name.equals("DELETE")) {
            return HttpMethod.DELETE;
        } else if (name.equals("TRACE")) {
            return HttpMethod.TRACE;
        } else if (name.equals("QUERY")) {
            return HttpMethod.QUERY;
        }
        return new HttpMethod(name);
    }\<close>}

  [HttpMethod.java:142-154]
  @{verbatim \<open>    public HttpMethod(String name) {
        checkNotNull(name, "name");
        // The name must be non-empty and contain only valid HTTP token characters.
        if (name.isEmpty()) {
            throw new IllegalArgumentException("name cannot be empty");
        }
        int index = HttpHeaderValidationUtil.validateToken(name);
        if (index != -1) {
            throw new IllegalArgumentException(
                    "Illegal character in HTTP Method: 0x" + Integer.toHexString(name.charAt(index)));
        }
        this.name = AsciiString.cached(name);
    }\<close>}
\<close>

type_synonym netty_http_method = string

definition netty_http_method_constants :: \<open>string list\<close> where
  \<open>netty_http_method_constants =
    [''GET'', ''POST'', ''PUT'', ''CONNECT'', ''OPTIONS'', ''HEAD'', ''PATCH'', ''DELETE'', ''TRACE'', ''QUERY'']\<close>

definition netty_http_method_new :: \<open>string \<Rightarrow> netty_http_method netty_result\<close> where
  \<open>netty_http_method_new name =
    (if name = [] then Netty_throws (Illegal_argument_exception ''name cannot be empty'')
     else
       (case netty_validate_char_sequence_token name of
          Some _ \<Rightarrow> Netty_throws (Illegal_argument_exception ''Illegal character in HTTP Method'')
        | None \<Rightarrow> Netty_returns name))\<close>

definition netty_http_method_value_of :: \<open>string \<Rightarrow> netty_http_method netty_result\<close> where
  \<open>netty_http_method_value_of name =
    (if name \<in> set netty_http_method_constants then Netty_returns name else netty_http_method_new name)\<close>

text \<open>
  @{verbatim \<open>HttpVersion\<close>}. Only the strict branch of the constructor is transcribed (the decoder passes @{verbatim \<open>strict = true\<close>}).
  The decoder (@{verbatim \<open>HOD:859\<close>}, @{verbatim \<open>HOD:884\<close>}) compares versions by reference with @{verbatim \<open>HttpVersion.HTTP_1_1\<close>}, so the model keeps
  whether a value is one of the two interned constants (@{text netty_hv_identity}). @{verbatim \<open>toUpperCase(Locale.US)\<close>} is
  approximated by upper-casing @{verbatim \<open>a-z\<close>}; the other chars that Java changes can never lead to acceptance.
  The message of the exceptions is shortened.

  [HttpVersion.java:189-195]
  @{verbatim \<open>    private static int toDecimal(final int value) {
        if (value < '0' || value > '9') {
            throw new IllegalArgumentException("Invalid version number, only 0-9 (0x30-0x39) allowed," +
                    " but received a '" + (char) value + "' (0x" + Integer.toHexString(value) + ")");
        }
        return value - '0';
    }\<close>}
\<close>

datatype netty_http_version_identity = Netty_http_1_0_constant | Netty_http_1_1_constant | Netty_fresh_version

record netty_http_version =
  netty_hv_protocol_name :: string
  netty_hv_major :: nat
  netty_hv_minor :: nat
  netty_hv_text :: string
  netty_hv_keep_alive_default :: bool
  netty_hv_identity :: netty_http_version_identity

definition netty_http_1_0 :: netty_http_version where
  \<open>netty_http_1_0 =
    \<lparr> netty_hv_protocol_name = ''HTTP'', netty_hv_major = 1, netty_hv_minor = 0, netty_hv_text = ''HTTP/1.0'',
      netty_hv_keep_alive_default = False, netty_hv_identity = Netty_http_1_0_constant \<rparr>\<close>

definition netty_http_1_1 :: netty_http_version where
  \<open>netty_http_1_1 =
    \<lparr> netty_hv_protocol_name = ''HTTP'', netty_hv_major = 1, netty_hv_minor = 1, netty_hv_text = ''HTTP/1.1'',
      netty_hv_keep_alive_default = True, netty_hv_identity = Netty_http_1_1_constant \<rparr>\<close>

definition netty_http_version_to_decimal :: \<open>octet \<Rightarrow> nat netty_result\<close> where
  \<open>netty_http_version_to_decimal value =
    (if octet_code value < 48 \<or> octet_code value > 57
     then Netty_throws (Illegal_argument_exception ''Invalid version number, only 0-9 (0x30-0x39) allowed'')
     else Netty_returns (octet_code value - 48))\<close>

definition netty_to_upper_octet :: \<open>octet \<Rightarrow> octet\<close> where
  \<open>netty_to_upper_octet c = (if 97 \<le> octet_code c \<and> octet_code c \<le> 122 then char_of (octet_code c - 32) else c)\<close>

text \<open>
  [HttpVersion.java:126-165] (the one non-ASCII char of a comment, the dotted capital I of U+0130, is written
  @{verbatim \<open>I-with-dot\<close>} to keep this file ASCII)
  @{verbatim \<open>    HttpVersion(String text, boolean strict, boolean keepAliveDefault) {
        // toUpperCase() without an explicit Locale uses the JVM default. In Turkish locale
        // (tr_TR) 'i' uppercases to 'I-with-dot' (U+0130), which would corrupt protocol strings such
        // as "icap/1.0" or any custom HTTP-derived scheme that contains a lowercase 'i'.
        // Control characters or whitespace at the token boundary must fail the checks below.
        ObjectUtil.checkNotNull(text, "text");
        if (text.isEmpty()) {
            throw new IllegalArgumentException("text must not be empty");
        }
        text = text.toUpperCase(Locale.US);

        if (strict) {
            // Only single digit major / minor version is allowed.
            // See
            //  - https://datatracker.ietf.org/doc/html/rfc7230#section-2.6
            //  - https://datatracker.ietf.org/doc/html/rfc9110#name-protocol-version
            if (text.length() != 8 || !text.startsWith("HTTP/") || text.charAt(6) != '.') {
                throw new IllegalArgumentException("invalid version format: " + text);
            }
            protocolName = "HTTP";
            majorVersion = toDecimal(text.charAt(5));
            minorVersion = toDecimal(text.charAt(7));
        } else {
            int slashIndex = text.indexOf('/');
            int dotIndex = text.indexOf('.', slashIndex + 1);

            if (slashIndex <= 0 || dotIndex <= slashIndex + 1
                    || dotIndex >= text.length() - 1 || hasControlOrWhitespace(text, slashIndex)) {
                throw new IllegalArgumentException("invalid version format: " + text);
            }

            protocolName = text.substring(0, slashIndex);
            majorVersion = parseInt(text, slashIndex + 1, dotIndex);
            minorVersion = parseInt(text, dotIndex + 1, text.length());
        }

        this.text = protocolName + '/' + majorVersion + '.' + minorVersion;
        this.keepAliveDefault = keepAliveDefault;
        bytes = null;
    }\<close>}
\<close>

definition netty_http_version_new_strict :: \<open>string \<Rightarrow> bool \<Rightarrow> netty_http_version netty_result\<close> where
  \<open>netty_http_version_new_strict version_text keep_alive_default =
    (if version_text = [] then Netty_throws (Illegal_argument_exception ''text must not be empty'')
     else
       (let upper_text = map netty_to_upper_octet version_text
        in if length upper_text \<noteq> 8 \<or> take 5 upper_text \<noteq> ''HTTP/'' \<or> upper_text ! 6 \<noteq> CHR 0x2E
           then Netty_throws (Illegal_argument_exception ''invalid version format'')
           else
             netty_bind (netty_http_version_to_decimal (upper_text ! 5)) (\<lambda>major_version.
               netty_bind (netty_http_version_to_decimal (upper_text ! 7)) (\<lambda>minor_version.
                 Netty_returns
                   \<lparr> netty_hv_protocol_name = ''HTTP'', netty_hv_major = major_version, netty_hv_minor = minor_version,
                     netty_hv_text = ''HTTP/'' @ [char_of (48 + major_version), CHR 0x2E, char_of (48 + minor_version)],
                     netty_hv_keep_alive_default = keep_alive_default, netty_hv_identity = Netty_fresh_version \<rparr>))))\<close>

text \<open>
  The decoder's text is never the interned @{verbatim \<open>HTTP_1_1_STRING\<close>} object, so the reference comparisons of the
  "super fast-path" are always false and omitted.

  [HttpVersion.java:64-92]
  @{verbatim \<open>    static HttpVersion valueOf(String text, boolean strict) {
        ObjectUtil.checkNotNull(text, "text");

        // super fast-path
        if (text == HTTP_1_1_STRING) {
            return HTTP_1_1;
        }
        if (text == HTTP_1_0_STRING) {
            return HTTP_1_0;
        }

        if (text.isEmpty()) {
            throw new IllegalArgumentException("text is empty (possibly HTTP/0.9)");
        }

        // Try to match without convert to uppercase first as this is what 99% of all clients
        // will send anyway. Also there is a change to the RFC to make it clear that it is
        // expected to be case-sensitive
        //
        // See:
        // * https://trac.tools.ietf.org/wg/httpbis/trac/ticket/1
        // * https://trac.tools.ietf.org/wg/httpbis/trac/wiki
        //
        HttpVersion version = version0(text);
        if (version == null) {
            version = new HttpVersion(text, strict, true);
        }
        return version;
    }\<close>}

  [HttpVersion.java:94-102]
  @{verbatim \<open>    private static HttpVersion version0(String text) {
        if (HTTP_1_1_STRING.equals(text)) {
            return HTTP_1_1;
        }
        if (HTTP_1_0_STRING.equals(text)) {
            return HTTP_1_0;
        }
        return null;
    }\<close>}
\<close>

definition netty_http_version_version0 :: \<open>string \<Rightarrow> netty_http_version option\<close> where
  \<open>netty_http_version_version0 version_text =
    (if version_text = ''HTTP/1.1'' then Some netty_http_1_1
     else if version_text = ''HTTP/1.0'' then Some netty_http_1_0
     else None)\<close>

definition netty_http_version_value_of_strict :: \<open>string \<Rightarrow> netty_http_version netty_result\<close> where
  \<open>netty_http_version_value_of_strict version_text =
    (if version_text = [] then Netty_throws (Illegal_argument_exception ''text is empty (possibly HTTP/0.9)'')
     else
       (case netty_http_version_version0 version_text of
          Some version \<Rightarrow> Netty_returns version
        | None \<Rightarrow> netty_http_version_new_strict version_text True))\<close>

text \<open>
  AF-06 (assumed fix, no Java): only exactly @{verbatim \<open>HTTP/1.0\<close>} and @{verbatim \<open>HTTP/1.1\<close>} (case-sensitive) are accepted, that is
  @{const netty_http_version_version0} without the fall-back to the constructor. Every other text (@{verbatim \<open>http/1.1\<close>},
  @{verbatim \<open>HTTP/1.2\<close>}, @{verbatim \<open>HTTP/2.0\<close>}, ...) is an @{const Illegal_argument_exception}.
\<close>

definition netty_http_version_value_of_assumed_fix_af_06 :: \<open>string \<Rightarrow> netty_http_version netty_result\<close> where
  \<open>netty_http_version_value_of_assumed_fix_af_06 version_text =
    (case netty_http_version_version0 version_text of
       Some version \<Rightarrow> Netty_returns version
     | None \<Rightarrow> Netty_throws (Illegal_argument_exception ''AF-06: HTTP version is not HTTP/1.0 or HTTP/1.1''))\<close>

definition netty_http_version_value_of ::
  \<open>netty_assumed_fixes \<Rightarrow> string \<Rightarrow> netty_http_version netty_result\<close> where
  \<open>netty_http_version_value_of fixes version_text =
    (if netty_fix_http_version fixes
     then netty_http_version_value_of_assumed_fix_af_06 version_text
     else netty_http_version_value_of_strict version_text)\<close>

text \<open>
  @{verbatim \<open>HttpRequestDecoder.createMessage\<close>}: the version is parsed first, then the method, then the request line is
  validated by the @{verbatim \<open>DefaultHttpRequest\<close>} constructor. The argument is the triple returned by
  @{term netty_split_initial_line}.

  [HttpRequestDecoder.java:217-223]
  @{verbatim \<open>    @Override
    protected HttpMessage createMessage(String[] initialLine) throws Exception {
        return new DefaultHttpRequest(
                // Do strict version checking
                HttpVersion.valueOf(initialLine[2], true),
                HttpMethod.valueOf(initialLine[0]), initialLine[1], headersFactory);
    }\<close>}

  [DefaultHttpRequest.java:78-99]
  @{verbatim \<open>    public DefaultHttpRequest(HttpVersion httpVersion, HttpMethod method, String uri, HttpHeaders headers) {
        this(httpVersion, method, uri, headers, true);
    }

    /**
     * Creates a new instance.
     *
     * @param httpVersion       the HTTP version of the request
     * @param method            the HTTP method of the request
     * @param uri               the URI or path of the request
     * @param headers           the Headers for this Request
     */
    public DefaultHttpRequest(HttpVersion httpVersion, HttpMethod method, String uri, HttpHeaders headers,
                              boolean validateRequestLine) {
        super(httpVersion, headers);
        this.method = checkNotNull(method, "method");
        this.uri = checkNotNull(uri, "uri");
        this.validateRequestLine = validateRequestLine;
        if (validateRequestLine) {
            HttpUtil.validateRequestLineTokens(method, uri);
        }
    }\<close>}
\<close>

record netty_request_line =
  netty_rl_method :: netty_http_method
  netty_rl_uri :: string
  netty_rl_version :: netty_http_version

definition netty_create_message ::
  \<open>netty_assumed_fixes \<Rightarrow> string \<times> string \<times> string \<Rightarrow> netty_request_line netty_result\<close> where
  \<open>netty_create_message fixes initial_line =
    (case initial_line of
       (word0, word1, word2) \<Rightarrow>
         netty_bind (netty_http_version_value_of fixes word2) (\<lambda>version.
           netty_bind (netty_http_method_value_of word0) (\<lambda>request_method.
             (case netty_validate_request_line_tokens request_method word1 of
                Some e \<Rightarrow> Netty_throws e
              | None \<Rightarrow>
                  Netty_returns
                    \<lparr> netty_rl_method = request_method, netty_rl_uri = word1, netty_rl_version = version \<rparr>))))\<close>

section \<open>Chunk size and chunk extensions\<close>

text \<open>
  @{verbatim \<open>StringUtil.decodeHexNibble(byte)\<close>}: the value of a hex digit, @{verbatim \<open>-1\<close>} for any other byte (the byte is
  taken as unsigned).

  [StringUtil.java:284-288]
  @{verbatim \<open>    public static int decodeHexNibble(final byte b) {
        // Character.digit() is not used here, as it addresses a larger
        // set of characters (both ASCII and full-width latin letters).
        return Hex2B.TABLE[b & 0xFF] - 1;
    }\<close>}
\<close>

definition netty_decode_hex_nibble :: \<open>int \<Rightarrow> int\<close> where
  \<open>netty_decode_hex_nibble b =
    (let u = b mod 256
     in if 48 \<le> u \<and> u \<le> 57 then u - 48
        else if 65 \<le> u \<and> u \<le> 70 then u - 55
        else if 97 \<le> u \<and> u \<le> 102 then u - 87
        else - 1)\<close>

text \<open>
  @{verbatim \<open>getChunkSize\<close>} on the bytes of the hex part of the chunk-size line (@{verbatim \<open>start = 0\<close>}). The inner loop that
  skips bad whitespace is @{text netty_get_chunk_size_skip_bws}, which returns the first byte that is not SP or HTAB
  (the Java variable @{verbatim \<open>b\<close>} after the loop). The result is the chunk size as an @{verbatim \<open>int\<close>}.

  [HttpObjectDecoder.java:1073-1109]
  @{verbatim \<open>    private static int getChunkSize(byte[] hex, int start, int length) {
        if (length == 0) { // Empty case - not allowed
            throw new NumberFormatException("Empty chunk size");
        }
        long result = 0;
        for (int i = 0; i < length; i++) {
            final int digit = StringUtil.decodeHexNibble(hex[start + i]);
            if (digit == -1) {
                // Uncommon path:
                // We must either hit the chunk header line (implicit CRLF from the header line parser),
                // or a ';' character for chunk-extensions, or the "bad whitespace" allowed to precede ';'.
                byte b = hex[start + i];
                int j = 0;
                while (b == HttpConstants.SP || b == HttpConstants.HT) { // Skip BWS
                    int index = i + (++j);
                    if (index >= length) {
                        throw new NumberFormatException("Invalid chunk size; expected extensions");
                    }
                    b = hex[start + index];
                }
                if (b == ';') {
                    if (i == 0) { // Empty case - not allowed
                        throw new NumberFormatException("Empty chunk size");
                    }
                    return (int) result;
                }
                // non-hex char fail-fast path
                throw new NumberFormatException("Invalid character in chunk size");
            }
            result *= 16;
            result += digit;
            if (result > Integer.MAX_VALUE) {
                throw new NumberFormatException("Chunk size overflow: " + result);
            }
        }
        return (int) result;
    }\<close>}
\<close>

function netty_get_chunk_size_skip_bws :: \<open>int list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> int netty_result\<close> where
  \<open>netty_get_chunk_size_skip_bws hex i j =
    (if hex ! (i + j) = 32 \<or> hex ! (i + j) = 9
     then
       (if i + (j + 1) \<ge> length hex
        then Netty_throws (Number_format_exception ''Invalid chunk size; expected extensions'')
        else netty_get_chunk_size_skip_bws hex i (j + 1))
     else Netty_returns (hex ! (i + j)))\<close>
  by pat_completeness auto
termination
  by (relation \<open>measure (\<lambda>(hex, i, j). length hex - (i + j))\<close>) auto

function netty_get_chunk_size_loop :: \<open>int list \<Rightarrow> nat \<Rightarrow> int \<Rightarrow> int netty_result\<close> where
  \<open>netty_get_chunk_size_loop hex i result =
    (if i < length hex
     then
       (if netty_decode_hex_nibble (hex ! i) = - 1
        then
          netty_bind (netty_get_chunk_size_skip_bws hex i 0) (\<lambda>b.
            if b = 59
            then
              (if i = 0 then Netty_throws (Number_format_exception ''Empty chunk size'')
               else Netty_returns result)
            else Netty_throws (Number_format_exception ''Invalid character in chunk size''))
        else if result * 16 + netty_decode_hex_nibble (hex ! i) > 2147483647
        then Netty_throws (Number_format_exception ''Chunk size overflow'')
        else netty_get_chunk_size_loop hex (Suc i) (result * 16 + netty_decode_hex_nibble (hex ! i)))
     else Netty_returns result)\<close>
  by pat_completeness auto
termination
  by (relation \<open>measure (\<lambda>(hex, i, result). length hex - i)\<close>) auto

definition netty_get_chunk_size :: \<open>int list \<Rightarrow> int netty_result\<close> where
  \<open>netty_get_chunk_size hex =
    (if length hex = 0 then Netty_throws (Number_format_exception ''Empty chunk size'')
     else netty_get_chunk_size_loop hex 0 0)\<close>

text \<open>
  The chunk extension checker as shipped (Netty 4.1.142.Final, before the AF-08 fix; the fixed checker follows below). @{verbatim \<open>State\<close>} is a datatype; each state has an ordered list of
  @{verbatim \<open>Match\<close>} bit sets with a target state. A @{verbatim \<open>Match\<close>} is a sequence of @{verbatim \<open>chars\<close>} / @{verbatim \<open>range\<close>} operations
  that set or clear bits; the model keeps it as the list of operations (each an interval with the value to assign) and
  evaluates it by applying them in order, so the last operation covering a byte wins (@{text netty_match_get}).

  [HttpChunkLineValidatingByteProcessor.java:56-62]
  @{verbatim \<open>    private static final int SIZE = 0;
    private static final int CHUNK_EXT_NAME = 1;
    private static final int CHUNK_EXT_VAL_START = 2;
    private static final int CHUNK_EXT_VAL_QUOTED = 3;
    private static final int CHUNK_EXT_VAL_QUOTED_ESCAPE = 4;
    private static final int CHUNK_EXT_VAL_QUOTED_END = 5;
    private static final int CHUNK_EXT_VAL_TOKEN = 6;\<close>}

  [HttpChunkLineValidatingByteProcessor.java:64-94]
  @{verbatim \<open>    static final class Match extends BitSet {
        private static final long serialVersionUID = 49522994383099834L;
        private final int then;

        Match(int then) {
            super(256);
            this.then = then;
        }

        Match chars(String chars) {
            return chars(chars, true);
        }

        Match chars(String chars, boolean value) {
            for (int i = 0, len = chars.length(); i < len; i++) {
                set(chars.charAt(i), value);
            }
            return this;
        }

        Match range(int from, int to) {
            return range(from, to, true);
        }

        Match range(int from, int to, boolean value) {
            for (int i = from; i <= to; i++) {
                set(i, value);
            }
            return this;
        }
    }\<close>}
\<close>

type_synonym netty_match_ops = \<open>(nat \<times> nat \<times> bool) list\<close>

definition netty_match_chars :: \<open>string \<Rightarrow> bool \<Rightarrow> netty_match_ops\<close> where
  \<open>netty_match_chars chars value = map (\<lambda>c. (octet_code c, octet_code c, value)) chars\<close>

definition netty_match_range :: \<open>nat \<Rightarrow> nat \<Rightarrow> bool \<Rightarrow> netty_match_ops\<close> where
  \<open>netty_match_range range_lo range_hi value = [(range_lo, range_hi, value)]\<close>

definition netty_match_get :: \<open>netty_match_ops \<Rightarrow> nat \<Rightarrow> bool\<close> where
  \<open>netty_match_get ops value
   = foldl (\<lambda>acc op. if fst op \<le> value \<and> value \<le> fst (snd op) then snd (snd op) else acc) False ops\<close>

datatype netty_chunk_state_as_shipped =
    Netty_shipped_chunk_size
  | Netty_shipped_chunk_ext_name
  | Netty_shipped_chunk_ext_val_start
  | Netty_shipped_chunk_ext_val_quoted
  | Netty_shipped_chunk_ext_val_quoted_escape
  | Netty_shipped_chunk_ext_val_quoted_end
  | Netty_shipped_chunk_ext_val_token

text \<open>
  The strings of the tables, written with explicit codes for the special characters: the set @{verbatim \<open>"(),/:<=>?@[\\]{}"\<close>}
  is @{text netty_chunk_delimiters} and @{text netty_chunk_delimiters_dquote} adds the double quote.
\<close>

definition netty_chunk_delimiters :: string where
  \<open>netty_chunk_delimiters = ''(),/:<=>?@['' @ [CHR 0x5C] @ '']{}''\<close>

definition netty_chunk_delimiters_dquote :: string where
  \<open>netty_chunk_delimiters_dquote = netty_chunk_delimiters @ [CHR 0x22]\<close>

definition netty_chunk_delimiters_semicolon :: string where
  \<open>netty_chunk_delimiters_semicolon = netty_chunk_delimiters @ '';''\<close>

text \<open>
  [HttpChunkLineValidatingByteProcessor.java:96-153]
  @{verbatim \<open>    private enum State {
        Size(
                new Match(SIZE).chars("0123456789abcdefABCDEF \t"),
                new Match(CHUNK_EXT_NAME).chars(";")),
        ChunkExtName(
                new Match(CHUNK_EXT_NAME)
                        .range(0x21, 0x7E)
                        .chars(" \t")
                        .chars("(),/:<=>?@[\\]{}", false),
                new Match(CHUNK_EXT_VAL_START).chars("=")),
        ChunkExtValStart(
                new Match(CHUNK_EXT_VAL_START).chars(" \t"),
                new Match(CHUNK_EXT_VAL_QUOTED).chars("\""),
                new Match(CHUNK_EXT_VAL_TOKEN)
                        .range(0x21, 0x7E)
                        .chars("(),/:<=>?@[\\]{}\"", false)),
        ChunkExtValQuoted(
                new Match(CHUNK_EXT_VAL_QUOTED_ESCAPE).chars("\\"),
                new Match(CHUNK_EXT_VAL_QUOTED_END).chars("\""),
                new Match(CHUNK_EXT_VAL_QUOTED)
                        .chars("\t !")
                        .range(0x23, 0x5B)
                        .range(0x5D, 0x7E)
                        .range(0x80, 0xFF)),
        ChunkExtValQuotedEscape(
                new Match(CHUNK_EXT_VAL_QUOTED)
                        .chars("\t ")
                        .range(0x21, 0x7E)
                        .range(0x80, 0xFF)),
        ChunkExtValQuotedEnd(
                new Match(CHUNK_EXT_VAL_QUOTED_END).chars("\t "),
                new Match(CHUNK_EXT_NAME).chars(";")),
        ChunkExtValToken(
                new Match(CHUNK_EXT_VAL_TOKEN)
                        .range(0x21, 0x7E, true)
                        .chars("(),/:<=>?@[\\]{};", false),
                new Match(CHUNK_EXT_NAME).chars(";")),
        ;

        private final Match[] matches;

        State(Match... matches) {
            this.matches = matches;
        }

        State match(byte value) {
            for (Match match : matches) {
                if (match.get(value)) {
                    return STATES_BY_ORDINAL[match.then];
                }
            }
            if (this == Size) {
                throw new NumberFormatException("Invalid chunk size");
            } else {
                throw new InvalidChunkExtensionException("Invalid chunk extension");
            }
        }
    }\<close>}
\<close>

definition netty_chunk_state_matches_as_shipped :: \<open>netty_chunk_state_as_shipped \<Rightarrow> (netty_match_ops \<times> netty_chunk_state_as_shipped) list\<close> where
  \<open>netty_chunk_state_matches_as_shipped state =
    (case state of
       Netty_shipped_chunk_size \<Rightarrow>
         [(netty_match_chars (''0123456789abcdefABCDEF'' @ [CHR 0x20, CHR 0x09]) True, Netty_shipped_chunk_size),
          (netty_match_chars '';'' True, Netty_shipped_chunk_ext_name)]
     | Netty_shipped_chunk_ext_name \<Rightarrow>
         [(netty_match_range 0x21 0x7E True @ netty_match_chars [CHR 0x20, CHR 0x09] True
             @ netty_match_chars netty_chunk_delimiters False, Netty_shipped_chunk_ext_name),
          (netty_match_chars ''='' True, Netty_shipped_chunk_ext_val_start)]
     | Netty_shipped_chunk_ext_val_start \<Rightarrow>
         [(netty_match_chars [CHR 0x20, CHR 0x09] True, Netty_shipped_chunk_ext_val_start),
          (netty_match_chars [CHR 0x22] True, Netty_shipped_chunk_ext_val_quoted),
          (netty_match_range 0x21 0x7E True @ netty_match_chars netty_chunk_delimiters_dquote False,
           Netty_shipped_chunk_ext_val_token)]
     | Netty_shipped_chunk_ext_val_quoted \<Rightarrow>
         [(netty_match_chars [CHR 0x5C] True, Netty_shipped_chunk_ext_val_quoted_escape),
          (netty_match_chars [CHR 0x22] True, Netty_shipped_chunk_ext_val_quoted_end),
          (netty_match_chars [CHR 0x09, CHR 0x20, CHR 0x21] True @ netty_match_range 0x23 0x5B True
             @ netty_match_range 0x5D 0x7E True @ netty_match_range 0x80 0xFF True, Netty_shipped_chunk_ext_val_quoted)]
     | Netty_shipped_chunk_ext_val_quoted_escape \<Rightarrow>
         [(netty_match_chars [CHR 0x09, CHR 0x20] True @ netty_match_range 0x21 0x7E True
             @ netty_match_range 0x80 0xFF True, Netty_shipped_chunk_ext_val_quoted)]
     | Netty_shipped_chunk_ext_val_quoted_end \<Rightarrow>
         [(netty_match_chars [CHR 0x09, CHR 0x20] True, Netty_shipped_chunk_ext_val_quoted_end),
          (netty_match_chars '';'' True, Netty_shipped_chunk_ext_name)]
     | Netty_shipped_chunk_ext_val_token \<Rightarrow>
         [(netty_match_range 0x21 0x7E True @ netty_match_chars netty_chunk_delimiters_semicolon False,
           Netty_shipped_chunk_ext_val_token),
          (netty_match_chars '';'' True, Netty_shipped_chunk_ext_name)])\<close>

text \<open>
  @{verbatim \<open>State.match(byte)\<close>}: the first @{verbatim \<open>Match\<close>} whose bit is set decides the next state. @{verbatim \<open>BitSet.get\<close>} with
  a negative index (a byte @{verbatim \<open>>= 0x80\<close>}) throws @{verbatim \<open>IndexOutOfBoundsException\<close>}: this is AF-08's
  "obs-text is dead code" finding. With no match, the @{verbatim \<open>Size\<close>} state throws a @{verbatim \<open>NumberFormatException\<close>}, the others
  @{verbatim \<open>InvalidChunkExtensionException\<close>}.
\<close>

fun netty_chunk_state_match_first_as_shipped :: \<open>(netty_match_ops \<times> netty_chunk_state_as_shipped) list \<Rightarrow> nat \<Rightarrow> netty_chunk_state_as_shipped option\<close> where
  \<open>netty_chunk_state_match_first_as_shipped [] value = None\<close>
| \<open>netty_chunk_state_match_first_as_shipped (m # ms) value =
    (if netty_match_get (fst m) value then Some (snd m) else netty_chunk_state_match_first_as_shipped ms value)\<close>

definition netty_chunk_state_match_as_shipped :: \<open>netty_chunk_state_as_shipped \<Rightarrow> int \<Rightarrow> netty_chunk_state_as_shipped netty_result\<close> where
  \<open>netty_chunk_state_match_as_shipped state value =
    (if value < 0 then Netty_throws Index_out_of_bounds_exception
     else
       (case netty_chunk_state_match_first_as_shipped (netty_chunk_state_matches_as_shipped state) (nat value) of
          Some next_state \<Rightarrow> Netty_returns next_state
        | None \<Rightarrow>
            (if state = Netty_shipped_chunk_size then Netty_throws (Number_format_exception ''Invalid chunk size'')
             else Netty_throws Invalid_chunk_extension_exception)))\<close>

text \<open>
  [HttpChunkLineValidatingByteProcessor.java:155-163]
  @{verbatim \<open>    private static final State[] STATES_BY_ORDINAL = State.values();

    private State state = State.Size;

    @Override
    public boolean process(byte value) {
        state = state.match(value);
        return true;
    }\<close>}

  [HttpChunkLineValidatingByteProcessor.java:165-177]
  @{verbatim \<open>    public void finish() {
        switch (state) {
            case ChunkExtValQuoted:
            case ChunkExtValQuotedEscape:
            case ChunkExtValStart:
                throw new InvalidChunkExtensionException("Invalid chunk extension");
        }
        // Exhaustiveness check
        assert state == State.Size ||
                state == State.ChunkExtName ||
                state == State.ChunkExtValQuotedEnd ||
                state == State.ChunkExtValToken;
    }\<close>}
\<close>

primrec netty_chunk_line_process_as_shipped :: \<open>int list \<Rightarrow> netty_chunk_state_as_shipped \<Rightarrow> netty_chunk_state_as_shipped netty_result\<close> where
  \<open>netty_chunk_line_process_as_shipped [] state = Netty_returns state\<close>
| \<open>netty_chunk_line_process_as_shipped (value # values) state =
    (case netty_chunk_state_match_as_shipped state value of
       Netty_throws e \<Rightarrow> Netty_throws e
     | Netty_returns next_state \<Rightarrow> netty_chunk_line_process_as_shipped values next_state)\<close>

definition netty_chunk_line_finish_as_shipped :: \<open>netty_chunk_state_as_shipped \<Rightarrow> unit netty_result\<close> where
  \<open>netty_chunk_line_finish_as_shipped state =
    (if state = Netty_shipped_chunk_ext_val_quoted
        \<or> state = Netty_shipped_chunk_ext_val_quoted_escape
        \<or> state = Netty_shipped_chunk_ext_val_start
     then Netty_throws Invalid_chunk_extension_exception
     else Netty_returns ())\<close>

text \<open>
  @{verbatim \<open>checkChunkExtensions\<close>}: the processor runs only if the line contains a semicolon (@{verbatim \<open>bytesBefore((byte) ';')\<close>}),
  on the whole line including the size.

  [HttpObjectDecoder.java:756-764]
  @{verbatim \<open>    private static void checkChunkExtensions(ByteBuf line) {
        int extensionsStart = line.bytesBefore((byte) ';');
        if (extensionsStart == -1) {
            return;
        }
        HttpChunkLineValidatingByteProcessor processor = new HttpChunkLineValidatingByteProcessor();
        line.forEachByte(processor);
        processor.finish();
    }\<close>}
\<close>

definition netty_check_chunk_extensions_as_shipped :: \<open>int list \<Rightarrow> unit netty_result\<close> where
  \<open>netty_check_chunk_extensions_as_shipped line =
    (if 59 \<notin> set line then Netty_returns ()
     else netty_bind (netty_chunk_line_process_as_shipped line Netty_shipped_chunk_size) netty_chunk_line_finish_as_shipped)\<close>

text \<open>
  The chunk extension checker with the AF-08 fix: the draft of @{verbatim \<open>HttpChunkLineValidatingByteProcessor\<close>} in the working tree @{verbatim \<open>netty-work\<close>}
  (commit @{verbatim \<open>9724188616\<close>}). It has the same structure as the shipped checker (the @{text netty_match_ops} tables and the first-match rule), with
  three differences: a state @{verbatim \<open>ChunkExtNameStart\<close>} requires a non-empty token after the semicolon, whitespace after a name or value moves to a
  state that is not accepting (@{verbatim \<open>BWS\<close>} belongs to the next item), and @{verbatim \<open>Match.get\<close>} is called with @{verbatim \<open>value & 0xff\<close>}, so a byte
  @{verbatim \<open>>= 0x80\<close>} is looked up as an unsigned octet.

  [HttpChunkLineValidatingByteProcessor.java:56-71]
  @{verbatim \<open>    private static final int SIZE = 0;
    private static final int CHUNK_EXT_NAME_START = 1;
    private static final int CHUNK_EXT_NAME = 2;
    private static final int CHUNK_EXT_NAME_END = 3;
    private static final int CHUNK_EXT_VAL_START = 4;
    private static final int CHUNK_EXT_VAL_QUOTED = 5;
    private static final int CHUNK_EXT_VAL_QUOTED_ESCAPE = 6;
    private static final int CHUNK_EXT_VAL_QUOTED_END = 7;
    private static final int CHUNK_EXT_VAL_TOKEN = 8;
    private static final int CHUNK_EXT_VAL_END = 9;

    private static Match tchar(Match match) {
        // tchar = "!" / "#" / "$" / "%" / "&" / "'" / "*" / "+" / "-" / "." / "^" / "_" / "`" / "|" / "~"
        //       / DIGIT / ALPHA
        return match.range(0x21, 0x7E).chars("\"(),/:;<=>?@[\\]{}", false);
    }\<close>}

  The @{verbatim \<open>Match\<close>} class [HttpChunkLineValidatingByteProcessor.java:73-103] is unchanged.

  [HttpChunkLineValidatingByteProcessor.java:105-171]
  @{verbatim \<open>    private enum State {
        Size(
                new Match(SIZE).chars("0123456789abcdefABCDEF \t"),
                new Match(CHUNK_EXT_NAME_START).chars(";")),
        // After ';' and optional whitespace, a non-empty token name is required.
        ChunkExtNameStart(
                new Match(CHUNK_EXT_NAME_START).chars(" \t"),
                tchar(new Match(CHUNK_EXT_NAME))),
        ChunkExtName(
                tchar(new Match(CHUNK_EXT_NAME)),
                new Match(CHUNK_EXT_NAME_END).chars(" \t"),
                new Match(CHUNK_EXT_VAL_START).chars("="),
                new Match(CHUNK_EXT_NAME_START).chars(";")),
        ChunkExtNameEnd(
                new Match(CHUNK_EXT_NAME_END).chars(" \t"),
                new Match(CHUNK_EXT_VAL_START).chars("="),
                new Match(CHUNK_EXT_NAME_START).chars(";")),
        ChunkExtValStart(
                new Match(CHUNK_EXT_VAL_START).chars(" \t"),
                new Match(CHUNK_EXT_VAL_QUOTED).chars("\""),
                tchar(new Match(CHUNK_EXT_VAL_TOKEN))),
        ChunkExtValQuoted(
                new Match(CHUNK_EXT_VAL_QUOTED_ESCAPE).chars("\\"),
                new Match(CHUNK_EXT_VAL_QUOTED_END).chars("\""),
                new Match(CHUNK_EXT_VAL_QUOTED)
                        .chars("\t !")
                        .range(0x23, 0x5B)
                        .range(0x5D, 0x7E)
                        .range(0x80, 0xFF)),
        ChunkExtValQuotedEscape(
                new Match(CHUNK_EXT_VAL_QUOTED)
                        .chars("\t ")
                        .range(0x21, 0x7E)
                        .range(0x80, 0xFF)),
        // Closing quote seen. BWS is only allowed if another extension follows.
        ChunkExtValQuotedEnd(
                new Match(CHUNK_EXT_VAL_END).chars("\t "),
                new Match(CHUNK_EXT_NAME_START).chars(";")),
        ChunkExtValToken(
                tchar(new Match(CHUNK_EXT_VAL_TOKEN)),
                new Match(CHUNK_EXT_VAL_END).chars("\t "),
                new Match(CHUNK_EXT_NAME_START).chars(";")),
        // BWS after a value: the next extension must follow, so this is not a valid end state.
        ChunkExtValEnd(
                new Match(CHUNK_EXT_VAL_END).chars("\t "),
                new Match(CHUNK_EXT_NAME_START).chars(";")),
        ;

        private final Match[] matches;

        State(Match... matches) {
            this.matches = matches;
        }

        State match(byte value) {
            for (Match match : matches) {
                if (match.get(value & 0xff)) {
                    return STATES_BY_ORDINAL[match.then];
                }
            }
            if (this == Size) {
                throw new NumberFormatException("Invalid chunk size");
            } else {
                throw new InvalidChunkExtensionException("Invalid chunk extension");
            }
        }
    }\<close>}

  [HttpChunkLineValidatingByteProcessor.java:173-198]
  @{verbatim \<open>    private static final State[] STATES_BY_ORDINAL = State.values();

    private State state = State.Size;

    @Override
    public boolean process(byte value) {
        state = state.match(value);
        return true;
    }

    public void finish() {
        switch (state) {
            case ChunkExtNameStart:
            case ChunkExtNameEnd:
            case ChunkExtValStart:
            case ChunkExtValQuoted:
            case ChunkExtValQuotedEscape:
            case ChunkExtValEnd:
                throw new InvalidChunkExtensionException("Invalid chunk extension");
        }
        // Exhaustiveness check
        assert state == State.Size ||
                state == State.ChunkExtName ||
                state == State.ChunkExtValQuotedEnd ||
                state == State.ChunkExtValToken;
    }\<close>}
\<close>

datatype netty_chunk_state =
    Netty_chunk_size
  | Netty_chunk_ext_name_start
  | Netty_chunk_ext_name
  | Netty_chunk_ext_name_end
  | Netty_chunk_ext_val_start
  | Netty_chunk_ext_val_quoted
  | Netty_chunk_ext_val_quoted_escape
  | Netty_chunk_ext_val_quoted_end
  | Netty_chunk_ext_val_token
  | Netty_chunk_ext_val_end

text \<open>
  @{verbatim \<open>tchar\<close>}: the printable octets 0x21-0x7E without the characters of the string @{verbatim \<open>"(),/:;<=>?@[\\]{}\<close>} (the order of the characters is immaterial).
  @{verbatim \<open>chars(" \t")\<close>} is the optional whitespace.
\<close>

definition netty_chunk_tchar :: netty_match_ops where
  \<open>netty_chunk_tchar = netty_match_range 0x21 0x7E True @ netty_match_chars (netty_chunk_delimiters_dquote @ '';'') False\<close>

definition netty_chunk_ows :: netty_match_ops where
  \<open>netty_chunk_ows = netty_match_chars [CHR 0x20, CHR 0x09] True\<close>

definition netty_chunk_state_matches :: \<open>netty_chunk_state \<Rightarrow> (netty_match_ops \<times> netty_chunk_state) list\<close> where
  \<open>netty_chunk_state_matches state =
    (case state of
       Netty_chunk_size \<Rightarrow>
         [(netty_match_chars (''0123456789abcdefABCDEF'' @ [CHR 0x20, CHR 0x09]) True, Netty_chunk_size),
          (netty_match_chars '';'' True, Netty_chunk_ext_name_start)]
     | Netty_chunk_ext_name_start \<Rightarrow>
         [(netty_chunk_ows, Netty_chunk_ext_name_start),
          (netty_chunk_tchar, Netty_chunk_ext_name)]
     | Netty_chunk_ext_name \<Rightarrow>
         [(netty_chunk_tchar, Netty_chunk_ext_name),
          (netty_chunk_ows, Netty_chunk_ext_name_end),
          (netty_match_chars ''='' True, Netty_chunk_ext_val_start),
          (netty_match_chars '';'' True, Netty_chunk_ext_name_start)]
     | Netty_chunk_ext_name_end \<Rightarrow>
         [(netty_chunk_ows, Netty_chunk_ext_name_end),
          (netty_match_chars ''='' True, Netty_chunk_ext_val_start),
          (netty_match_chars '';'' True, Netty_chunk_ext_name_start)]
     | Netty_chunk_ext_val_start \<Rightarrow>
         [(netty_chunk_ows, Netty_chunk_ext_val_start),
          (netty_match_chars [CHR 0x22] True, Netty_chunk_ext_val_quoted),
          (netty_chunk_tchar, Netty_chunk_ext_val_token)]
     | Netty_chunk_ext_val_quoted \<Rightarrow>
         [(netty_match_chars [CHR 0x5C] True, Netty_chunk_ext_val_quoted_escape),
          (netty_match_chars [CHR 0x22] True, Netty_chunk_ext_val_quoted_end),
          (netty_match_chars [CHR 0x09, CHR 0x20, CHR 0x21] True @ netty_match_range 0x23 0x5B True
             @ netty_match_range 0x5D 0x7E True @ netty_match_range 0x80 0xFF True, Netty_chunk_ext_val_quoted)]
     | Netty_chunk_ext_val_quoted_escape \<Rightarrow>
         [(netty_match_chars [CHR 0x09, CHR 0x20] True @ netty_match_range 0x21 0x7E True
             @ netty_match_range 0x80 0xFF True, Netty_chunk_ext_val_quoted)]
     | Netty_chunk_ext_val_quoted_end \<Rightarrow>
         [(netty_chunk_ows, Netty_chunk_ext_val_end),
          (netty_match_chars '';'' True, Netty_chunk_ext_name_start)]
     | Netty_chunk_ext_val_token \<Rightarrow>
         [(netty_chunk_tchar, Netty_chunk_ext_val_token),
          (netty_chunk_ows, Netty_chunk_ext_val_end),
          (netty_match_chars '';'' True, Netty_chunk_ext_name_start)]
     | Netty_chunk_ext_val_end \<Rightarrow>
         [(netty_chunk_ows, Netty_chunk_ext_val_end),
          (netty_match_chars '';'' True, Netty_chunk_ext_name_start)])\<close>

text \<open>
  @{verbatim \<open>State.match(byte)\<close>}: the first @{verbatim \<open>Match\<close>} whose bit is set for @{verbatim \<open>value & 0xff\<close>} decides the next state, which in the model is
  @{term \<open>nat (value mod 256)\<close>}. With no match, the @{verbatim \<open>Size\<close>} state throws a @{verbatim \<open>NumberFormatException\<close>}, the others
  @{verbatim \<open>InvalidChunkExtensionException\<close>}.
\<close>

fun netty_chunk_state_match_first :: \<open>(netty_match_ops \<times> netty_chunk_state) list \<Rightarrow> nat \<Rightarrow> netty_chunk_state option\<close> where
  \<open>netty_chunk_state_match_first [] value = None\<close>
| \<open>netty_chunk_state_match_first (m # ms) value =
    (if netty_match_get (fst m) value then Some (snd m) else netty_chunk_state_match_first ms value)\<close>

definition netty_chunk_state_match :: \<open>netty_chunk_state \<Rightarrow> int \<Rightarrow> netty_chunk_state netty_result\<close> where
  \<open>netty_chunk_state_match state value =
    (case netty_chunk_state_match_first (netty_chunk_state_matches state) (nat (value mod 256)) of
       Some next_state \<Rightarrow> Netty_returns next_state
     | None \<Rightarrow>
         (if state = Netty_chunk_size then Netty_throws (Number_format_exception ''Invalid chunk size'')
          else Netty_throws Invalid_chunk_extension_exception))\<close>

primrec netty_chunk_line_process :: \<open>int list \<Rightarrow> netty_chunk_state \<Rightarrow> netty_chunk_state netty_result\<close> where
  \<open>netty_chunk_line_process [] state = Netty_returns state\<close>
| \<open>netty_chunk_line_process (value # values) state =
    (case netty_chunk_state_match state value of
       Netty_throws e \<Rightarrow> Netty_throws e
     | Netty_returns next_state \<Rightarrow> netty_chunk_line_process values next_state)\<close>

text \<open>
  @{verbatim \<open>finish()\<close>}: the @{verbatim \<open>switch\<close>} throws in the states in which the line is incomplete or ends in whitespace that has to be followed by another item.
  The @{verbatim \<open>assert\<close>} lists the remaining states and has no effect on the result.
\<close>

definition netty_chunk_line_finish :: \<open>netty_chunk_state \<Rightarrow> unit netty_result\<close> where
  \<open>netty_chunk_line_finish state =
    (if state \<in> {Netty_chunk_ext_name_start, Netty_chunk_ext_name_end, Netty_chunk_ext_val_start,
          Netty_chunk_ext_val_quoted, Netty_chunk_ext_val_quoted_escape, Netty_chunk_ext_val_end}
     then Netty_throws Invalid_chunk_extension_exception
     else Netty_returns ())\<close>

text \<open>
  @{verbatim \<open>checkChunkExtensions\<close>} [HttpObjectDecoder.java:755-763 in netty-work]: unchanged from the shipped version (above), with the fixed processor.
\<close>

definition netty_check_chunk_extensions :: \<open>int list \<Rightarrow> unit netty_result\<close> where
  \<open>netty_check_chunk_extensions line =
    (if 59 \<notin> set line then Netty_returns ()
     else netty_bind (netty_chunk_line_process line Netty_chunk_size) netty_chunk_line_finish)\<close>


text \<open>
  AF-08: the assumed fix accepts a line that has a semicolon exactly when it matches
  @{verbatim \<open>chunk-size [ *( BWS ";" BWS chunk-ext-name [ BWS "=" BWS ( token / quoted-string ) ] ) ]\<close>}
  (RFC 9112 section 7.1.1) with @{verbatim \<open>obs-text\<close>} allowed in a quoted string. It is a deterministic automaton on the
  unsigned bytes; the empty chunk-ext-name is rejected. Whitespace is accepted only when a @{verbatim \<open>;\<close>} or @{verbatim \<open>=\<close>} follows it
  (@{verbatim \<open>BWS\<close>} is part of the next item, not a trailer): the states @{text Netty_ext_name_end} and @{text Netty_ext_value_end}, entered after whitespace, are not accepting.
  (A first version accepted trailing whitespace after an extension, which the grammar does not allow; found when relating the automaton to @{const chunk_ext}.)
\<close>

datatype netty_chunk_ext_state =
    Netty_ext_size
  | Netty_ext_semi
  | Netty_ext_name
  | Netty_ext_name_end
  | Netty_ext_eq
  | Netty_ext_token
  | Netty_ext_quoted
  | Netty_ext_escape
  | Netty_ext_quoted_end
  | Netty_ext_value_end

definition netty_chunk_ext_step :: \<open>netty_chunk_ext_state \<Rightarrow> int \<Rightarrow> netty_chunk_ext_state option\<close> where
  \<open>netty_chunk_ext_step state value =
    (let b = value mod 256;
         ows = (b = 32 \<or> b = 9);
         tchar = netty_is_valid_token_char b
     in case state of
          Netty_ext_size \<Rightarrow>
            (if netty_decode_hex_nibble b \<noteq> - 1 \<or> ows then Some Netty_ext_size
             else if b = 59 then Some Netty_ext_semi else None)
        | Netty_ext_semi \<Rightarrow>
            (if ows then Some Netty_ext_semi else if tchar then Some Netty_ext_name else None)
        | Netty_ext_name \<Rightarrow>
            (if tchar then Some Netty_ext_name else if ows then Some Netty_ext_name_end
             else if b = 61 then Some Netty_ext_eq else if b = 59 then Some Netty_ext_semi else None)
        | Netty_ext_name_end \<Rightarrow>
            (if ows then Some Netty_ext_name_end else if b = 61 then Some Netty_ext_eq
             else if b = 59 then Some Netty_ext_semi else None)
        | Netty_ext_eq \<Rightarrow>
            (if ows then Some Netty_ext_eq else if tchar then Some Netty_ext_token
             else if b = 34 then Some Netty_ext_quoted else None)
        | Netty_ext_token \<Rightarrow>
            (if tchar then Some Netty_ext_token else if ows then Some Netty_ext_value_end
             else if b = 59 then Some Netty_ext_semi else None)
        | Netty_ext_quoted \<Rightarrow>
            (if b = 9 \<or> b = 32 \<or> b = 33 \<or> (35 \<le> b \<and> b \<le> 91) \<or> (93 \<le> b \<and> b \<le> 126) \<or> b \<ge> 128
             then Some Netty_ext_quoted
             else if b = 92 then Some Netty_ext_escape else if b = 34 then Some Netty_ext_quoted_end else None)
        | Netty_ext_escape \<Rightarrow>
            (if b = 9 \<or> b = 32 \<or> (33 \<le> b \<and> b \<le> 126) \<or> b \<ge> 128 then Some Netty_ext_quoted else None)
        | Netty_ext_quoted_end \<Rightarrow>
            (if ows then Some Netty_ext_value_end else if b = 59 then Some Netty_ext_semi else None)
        | Netty_ext_value_end \<Rightarrow>
            (if ows then Some Netty_ext_value_end else if b = 59 then Some Netty_ext_semi else None))\<close>

primrec netty_chunk_ext_run :: \<open>int list \<Rightarrow> netty_chunk_ext_state \<Rightarrow> netty_chunk_ext_state option\<close> where
  \<open>netty_chunk_ext_run [] state = Some state\<close>
| \<open>netty_chunk_ext_run (value # values) state =
    (case netty_chunk_ext_step state value of
       None \<Rightarrow> None
     | Some next_state \<Rightarrow> netty_chunk_ext_run values next_state)\<close>

definition netty_chunk_ext_accepting :: \<open>netty_chunk_ext_state \<Rightarrow> bool\<close> where
  \<open>netty_chunk_ext_accepting state =
    (state \<in> {Netty_ext_size, Netty_ext_name, Netty_ext_token, Netty_ext_quoted_end})\<close>

definition netty_check_chunk_extensions_assumed_fix_af_08 :: \<open>int list \<Rightarrow> unit netty_result\<close> where
  \<open>netty_check_chunk_extensions_assumed_fix_af_08 line =
    (if 59 \<notin> set line then Netty_returns ()
     else
       (case netty_chunk_ext_run line Netty_ext_size of
          Some state \<Rightarrow>
            (if netty_chunk_ext_accepting state then Netty_returns () else Netty_throws Invalid_chunk_extension_exception)
        | None \<Rightarrow> Netty_throws Invalid_chunk_extension_exception))\<close>


subsection \<open>The fixed checker is the AF-08 automaton\<close>

text \<open>
  The Java transcription (@{const netty_check_chunk_extensions}) is related to the grammar-level automaton (@{const netty_chunk_ext_run}, proved equal to
  @{const chunk_ext} in @{verbatim \<open>Chunk_Extension_Line.thy\<close>}): each state of the transcription corresponds to one state of the automaton, and the two take the
  same transition on every byte. The check of all 256 octets in every state is done by evaluation.
\<close>

definition netty_chunk_state_ext :: \<open>netty_chunk_state \<Rightarrow> netty_chunk_ext_state\<close> where
  \<open>netty_chunk_state_ext state =
    (case state of
       Netty_chunk_size \<Rightarrow> Netty_ext_size
     | Netty_chunk_ext_name_start \<Rightarrow> Netty_ext_semi
     | Netty_chunk_ext_name \<Rightarrow> Netty_ext_name
     | Netty_chunk_ext_name_end \<Rightarrow> Netty_ext_name_end
     | Netty_chunk_ext_val_start \<Rightarrow> Netty_ext_eq
     | Netty_chunk_ext_val_quoted \<Rightarrow> Netty_ext_quoted
     | Netty_chunk_ext_val_quoted_escape \<Rightarrow> Netty_ext_escape
     | Netty_chunk_ext_val_quoted_end \<Rightarrow> Netty_ext_quoted_end
     | Netty_chunk_ext_val_token \<Rightarrow> Netty_ext_token
     | Netty_chunk_ext_val_end \<Rightarrow> Netty_ext_value_end)\<close>

definition netty_chunk_match_agrees :: \<open>netty_chunk_state \<Rightarrow> nat \<Rightarrow> bool\<close> where
  \<open>netty_chunk_match_agrees state octet =
    (case netty_chunk_state_match_first (netty_chunk_state_matches state) octet of
       Some next_state \<Rightarrow> netty_chunk_ext_step (netty_chunk_state_ext state) (int octet) = Some (netty_chunk_state_ext next_state)
     | None \<Rightarrow> netty_chunk_ext_step (netty_chunk_state_ext state) (int octet) = None)\<close>

lemma netty_chunk_match_agrees_all:
  assumes \<open>octet < 256\<close>
  shows \<open>netty_chunk_match_agrees state octet\<close>
proof -
  have all_states: \<open>list_all (\<lambda>s. list_all (netty_chunk_match_agrees s) [0..<256])
      [Netty_chunk_size, Netty_chunk_ext_name_start, Netty_chunk_ext_name, Netty_chunk_ext_name_end, Netty_chunk_ext_val_start,
       Netty_chunk_ext_val_quoted, Netty_chunk_ext_val_quoted_escape, Netty_chunk_ext_val_quoted_end, Netty_chunk_ext_val_token,
       Netty_chunk_ext_val_end]\<close>
    by eval
  have \<open>state \<in> set [Netty_chunk_size, Netty_chunk_ext_name_start, Netty_chunk_ext_name, Netty_chunk_ext_name_end, Netty_chunk_ext_val_start,
       Netty_chunk_ext_val_quoted, Netty_chunk_ext_val_quoted_escape, Netty_chunk_ext_val_quoted_end, Netty_chunk_ext_val_token,
       Netty_chunk_ext_val_end]\<close>
    by (cases state) simp_all
  then show ?thesis using all_states assms by (auto simp: list_all_iff)
qed

lemma netty_chunk_ext_step_mod: \<open>netty_chunk_ext_step state value = netty_chunk_ext_step state (value mod 256)\<close>
  unfolding netty_chunk_ext_step_def by simp

lemma netty_chunk_state_match_returns_simulated:
  assumes \<open>netty_chunk_state_match state value = Netty_returns next_state\<close>
  shows \<open>netty_chunk_ext_step (netty_chunk_state_ext state) value = Some (netty_chunk_state_ext next_state)\<close>
proof -
  have octet: \<open>nat (value mod 256) < 256\<close> by (simp add: nat_less_iff)
  have eq: \<open>int (nat (value mod 256)) = value mod 256\<close> by simp
  have agrees: \<open>netty_chunk_match_agrees state (nat (value mod 256))\<close> by (rule netty_chunk_match_agrees_all[OF octet])
  have step: \<open>netty_chunk_ext_step (netty_chunk_state_ext state) value = netty_chunk_ext_step (netty_chunk_state_ext state) (int (nat (value mod 256)))\<close>
    by (simp only: eq) (rule netty_chunk_ext_step_mod)
  show ?thesis
    using agrees assms unfolding netty_chunk_state_match_def netty_chunk_match_agrees_def step by (auto split: option.splits if_splits)
qed

lemma netty_chunk_state_match_throws_simulated:
  assumes \<open>netty_chunk_state_match state value = Netty_throws e\<close>
  shows \<open>netty_chunk_ext_step (netty_chunk_state_ext state) value = None\<close>
proof -
  have octet: \<open>nat (value mod 256) < 256\<close> by (simp add: nat_less_iff)
  have eq: \<open>int (nat (value mod 256)) = value mod 256\<close> by simp
  have agrees: \<open>netty_chunk_match_agrees state (nat (value mod 256))\<close> by (rule netty_chunk_match_agrees_all[OF octet])
  have step: \<open>netty_chunk_ext_step (netty_chunk_state_ext state) value = netty_chunk_ext_step (netty_chunk_state_ext state) (int (nat (value mod 256)))\<close>
    by (simp only: eq) (rule netty_chunk_ext_step_mod)
  show ?thesis
    using agrees assms unfolding netty_chunk_state_match_def netty_chunk_match_agrees_def step by (auto split: option.splits if_splits)
qed

lemma netty_chunk_line_process_returns_simulated:
  \<open>netty_chunk_line_process vs state = Netty_returns end_state \<Longrightarrow>
     netty_chunk_ext_run vs (netty_chunk_state_ext state) = Some (netty_chunk_state_ext end_state)\<close>
proof (induction vs arbitrary: state)
  case Nil then show ?case by simp
next
  case (Cons byte vs)
  from Cons.prems obtain next_state where m: \<open>netty_chunk_state_match state byte = Netty_returns next_state\<close>
    and p: \<open>netty_chunk_line_process vs next_state = Netty_returns end_state\<close>
    by (auto split: netty_result.splits)
  show ?case using netty_chunk_state_match_returns_simulated[OF m] Cons.IH[OF p] by simp
qed

lemma netty_chunk_line_process_throws_simulated:
  \<open>netty_chunk_line_process vs state = Netty_throws e \<Longrightarrow> netty_chunk_ext_run vs (netty_chunk_state_ext state) = None\<close>
proof (induction vs arbitrary: state)
  case Nil then show ?case by simp
next
  case (Cons byte vs)
  from Cons.prems consider (here) \<open>netty_chunk_state_match state byte = Netty_throws e\<close>
    | (later) next_state where \<open>netty_chunk_state_match state byte = Netty_returns next_state\<close>
        \<open>netty_chunk_line_process vs next_state = Netty_throws e\<close>
    by (auto split: netty_result.splits)
  then show ?case
  proof cases
    case here then show ?thesis using netty_chunk_state_match_throws_simulated[OF here] by simp
  next
    case later then show ?thesis using netty_chunk_state_match_returns_simulated[OF later(1)] Cons.IH[OF later(2)] by simp
  qed
qed

lemma netty_chunk_line_finish_simulated:
  \<open>netty_chunk_line_finish state = Netty_returns () \<longleftrightarrow> netty_chunk_ext_accepting (netty_chunk_state_ext state)\<close>
  by (cases state) (simp_all add: netty_chunk_line_finish_def netty_chunk_ext_accepting_def netty_chunk_state_ext_def)

theorem netty_check_chunk_extensions_agrees_with_af_08:
  \<open>netty_check_chunk_extensions line = Netty_returns () \<longleftrightarrow> netty_check_chunk_extensions_assumed_fix_af_08 line = Netty_returns ()\<close>
proof (cases \<open>59 \<in> set line\<close>)
  case False then show ?thesis by (simp add: netty_check_chunk_extensions_def netty_check_chunk_extensions_assumed_fix_af_08_def)
next
  case True
  have start: \<open>netty_chunk_state_ext Netty_chunk_size = Netty_ext_size\<close> by (simp add: netty_chunk_state_ext_def)
  show ?thesis
  proof (cases \<open>netty_chunk_line_process line Netty_chunk_size\<close>)
    case (Netty_throws e)
    then have \<open>netty_chunk_ext_run line Netty_ext_size = None\<close> using netty_chunk_line_process_throws_simulated start by metis
    then show ?thesis using True Netty_throws by (simp add: netty_check_chunk_extensions_def netty_check_chunk_extensions_assumed_fix_af_08_def netty_bind_def)
  next
    case (Netty_returns end_state)
    then have \<open>netty_chunk_ext_run line Netty_ext_size = Some (netty_chunk_state_ext end_state)\<close>
      using netty_chunk_line_process_returns_simulated start by metis
    then show ?thesis using True Netty_returns netty_chunk_line_finish_simulated
      by (simp add: netty_check_chunk_extensions_def netty_check_chunk_extensions_assumed_fix_af_08_def netty_bind_def)
  qed
qed

definition netty_check_chunk_extensions_in :: \<open>netty_assumed_fixes \<Rightarrow> int list \<Rightarrow> unit netty_result\<close> where
  \<open>netty_check_chunk_extensions_in fixes line =
    (if netty_fix_chunk_extension fixes
     then netty_check_chunk_extensions line
     else netty_check_chunk_extensions_as_shipped line)\<close>

lemma netty_check_chunk_extensions_in_fixed:
  assumes \<open>netty_fix_chunk_extension fixes\<close>
  shows \<open>netty_check_chunk_extensions_in fixes line = Netty_returns () \<longleftrightarrow> netty_check_chunk_extensions_assumed_fix_af_08 line = Netty_returns ()\<close>
  using assms netty_check_chunk_extensions_agrees_with_af_08 by (simp add: netty_check_chunk_extensions_in_def)

end
