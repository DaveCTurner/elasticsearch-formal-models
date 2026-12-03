theory Stream_Output
  imports Stream_Encoding
begin

section \<open>What every StreamOutput must write\<close>

text \<open>
  \<open>StreamOutput\<close> has a large public interface, but only a handful of operations are overridden by
  any of its implementations. The others (\<open>writeBoolean\<close>, \<open>writeOptionalInt\<close>, \<open>writeFloat\<close>, ...) are
  defined once in the base class in terms of these, so they are compatible if these are. This
  datatype lists the operations that some implementation overrides or that the others are built
  on. The text-related and array-related overrides are not covered yet.
\<close>

datatype write_op =
    Write_Byte byte
  | Write_Bytes "byte list"
  | Write_Short char16
  | Write_Int int32
  | Write_Int_LE int32
  | Write_Long int64
  | Write_Long_LE int64
  | Write_VInt int32
  | Write_VLong int64
  | Write_ZLong int64
  | Write_String java_string
  | Write_Optional_String "java_string option"
  | Write_Generic_String java_string

text \<open>
  \<open>writeVLong\<close> throws on a negative value, so only non-negative ones reach \<open>writeVLongNoCheck\<close>, which is
  what the implementations override.
\<close>

fun valid_op :: "write_op \<Rightarrow> bool" where
  "valid_op (Write_VLong value) = (\<not> bit value 63)"
| "valid_op _ = True"

text \<open>The bytes that each operation puts on the wire. This is the specification.\<close>

fun spec_bytes :: "write_op \<Rightarrow> byte list" where
  "spec_bytes (Write_Byte byte) = [byte]"
| "spec_bytes (Write_Bytes bytes) = bytes"
| "spec_bytes (Write_Short value) = short_be value"
| "spec_bytes (Write_Int value) = int_be value"
| "spec_bytes (Write_Int_LE value) = int_le value"
| "spec_bytes (Write_Long value) = long_be value"
| "spec_bytes (Write_Long_LE value) = long_le value"
| "spec_bytes (Write_VInt value) = vint_bytes value"
| "spec_bytes (Write_VLong value) = vlong_bytes value"
| "spec_bytes (Write_ZLong value) = zlong_bytes value"
| "spec_bytes (Write_String str) = string_bytes str"
| "spec_bytes (Write_Optional_String None) = [0]"
| "spec_bytes (Write_Optional_String (Some str)) = 1 # string_bytes str"
| "spec_bytes (Write_Generic_String str) = 0 # string_bytes str"

fun is_string_op :: "write_op \<Rightarrow> bool" where
  "is_string_op (Write_String _) = True"
| "is_string_op (Write_Optional_String _) = True"
| "is_string_op (Write_Generic_String _) = True"
| "is_string_op _ = False"

end
