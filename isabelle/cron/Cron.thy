theory Cron
  imports Main "HOL-Library.Monad_Syntax" "HOL-Library.While_Combinator" "HOL-Library.Product_Lexorder"
begin

text \<open>
  A model of @{text \<open>org.elasticsearch.xpack.core.scheduler.Cron\<close>}
  (x-pack/plugin/core/.../scheduler/Cron.java) and of its helper
  @{text \<open>LocalDateTimeLegacyWrapper\<close>}.

  Conventions, for traceability:
  \<^item> every definition is tagged @{text \<open>(* Cron.java:A-B *)\<close>} with the Java lines it models;
  \<^item> one Java statement corresponds to one step of the model, in the same order;
  \<^item> Java exceptions are modelled by @{text \<open>Thrown line\<close>}, where @{text \<open>line\<close>} is the
    Java line of the throwing statement; implicit exceptions
    (@{text \<open>StringIndexOutOfBounds\<close>}, @{text \<open>NumberFormatException\<close>}, ...) are
    modelled in the same way;
  \<^item> non-termination of a Java loop is modelled by @{text \<open>Diverges\<close>};
  \<^item> Java @{text \<open>int\<close>} is modelled by Isabelle @{typ int}; the only 32-bit range check is the one of
    @{text \<open>Integer.parseInt\<close>}. (The @{text \<open>i += incr\<close>} of the loop in @{text \<open>addToSet\<close>} uses a Java
    @{text \<open>long\<close>} since commit d75be514, so it cannot overflow.)
  \<^item> Line tags refer to the numbering of the parent of Elasticsearch commit d75be514 ("Fix Cron bugs").
    In that commit, code in the file's upper part moved by +2 lines (from the @{text \<open>import\<close>} and
    @{text \<open>firstValidTime\<close>}), the rewritten @{text \<open>W\<close>} block (new lines 444-466) is tagged with
    new-line minus 2, and everything after it moved by -9 (so new line 1168 is tagged 1177).
  \<^item> Throws added by later commits (up to bd8a34e2) are tagged @{text \<open>Thrown (10000 + n)\<close>}, where @{text \<open>n\<close>}
    is the line in commit bd8a34e2; their parent-commit numbering would collide with the old tags.
\<close>

section \<open>Java primitives\<close>

datatype 'a outcome = Ok 'a | Thrown nat | Diverges

abbreviation jlen :: "string \<Rightarrow> int" where "jlen s \<equiv> int (length s)"

definition is_digit :: "char \<Rightarrow> bool" where
  "is_digit c \<longleftrightarrow> 48 \<le> (of_char c :: nat) \<and> (of_char c :: nat) \<le> 57"

definition digit_value :: "char \<Rightarrow> int" where
  "digit_value c = int (of_char c) - 48"

definition digits_value :: "string \<Rightarrow> int" where
  "digits_value ds = foldl (\<lambda>acc c. 10 * acc + digit_value c) 0 ds"

text \<open>@{text \<open>Integer.parseInt\<close>}: optional sign, one or more (ASCII) digits, 32-bit range.
  (Java also accepts non-ASCII Unicode digits; that is not modelled.)\<close>
definition parse_int :: "string \<Rightarrow> int option" where
  "parse_int s =
    (let (negative, ds) =
        (case s of c # rest \<Rightarrow>
           (if c = CHR ''-'' then (True, rest) else if c = CHR ''+'' then (False, rest) else (False, s))
         | [] \<Rightarrow> (False, s));
         n = (if negative then - digits_value ds else digits_value ds)
     in if ds \<noteq> [] \<and> list_all is_digit ds \<and> - (2 ^ 31) \<le> n \<and> n < 2 ^ 31 then Some n else None)"

fun nat_to_string :: "nat \<Rightarrow> string" where
  "nat_to_string n =
    (if n < 10 then [char_of (48 + n)] else nat_to_string (n div 10) @ [char_of (48 + n mod 10)])"

text \<open>@{text \<open>String.valueOf(int)\<close>}\<close>
definition int_to_string :: "int \<Rightarrow> string" where
  "int_to_string v = (if v < 0 then CHR ''-'' # nat_to_string (nat (- v)) else nat_to_string (nat v))"

text \<open>@{text \<open>s.charAt(i)\<close>}, throwing at the given Java line when out of range.\<close>
definition char_at :: "nat \<Rightarrow> string \<Rightarrow> int \<Rightarrow> char outcome" where
  "char_at line s i = (if 0 \<le> i \<and> i < jlen s then Ok (s ! nat i) else Thrown line)"

text \<open>@{text \<open>s.substring(i, j)\<close>}\<close>
definition substring :: "nat \<Rightarrow> string \<Rightarrow> int \<Rightarrow> int \<Rightarrow> string outcome" where
  "substring line s i j =
    (if 0 \<le> i \<and> i \<le> j \<and> j \<le> jlen s then Ok (take (nat (j - i)) (drop (nat i) s)) else Thrown line)"

text \<open>@{text \<open>s.substring(i)\<close>}\<close>
definition substring_from :: "nat \<Rightarrow> string \<Rightarrow> int \<Rightarrow> string outcome" where
  "substring_from line s i = substring line s i (jlen s)"

text \<open>@{text \<open>s.indexOf(c)\<close>} and @{text \<open>s.indexOf(c, from)\<close>}\<close>
definition index_of_from :: "string \<Rightarrow> char \<Rightarrow> int \<Rightarrow> int" where
  "index_of_from s c from =
    (case find (\<lambda>k. nat from \<le> k \<and> s ! k = c) [0 ..< length s] of Some k \<Rightarrow> int k | None \<Rightarrow> -1)"

definition index_of :: "string \<Rightarrow> char \<Rightarrow> int" where
  "index_of s c = index_of_from s c 0"

definition contains_char :: "string \<Rightarrow> char \<Rightarrow> bool" where
  "contains_char s c \<longleftrightarrow> c \<in> set s"

text \<open>@{text \<open>s.matches("^L-[0-9]+[W]?")\<close>} (the digits became mandatory in commit 6afe1bef or later)\<close>
definition matches_last_day_offset :: "string \<Rightarrow> bool" where
  "matches_last_day_offset s =
    (case s of
       CHR ''L'' # CHR ''-'' # rest \<Rightarrow>
         (let digits = (if rest \<noteq> [] \<and> last rest = CHR ''W'' then butlast rest else rest)
          in digits \<noteq> [] \<and> list_all is_digit digits)
     | _ \<Rightarrow> False)"

section \<open>Constants and white space (Cron.java:205-258, 1208-1223)\<close>

definition SECOND :: int where "SECOND = 0" (* Cron.java:207 *)
definition MINUTE :: int where "MINUTE = 1" (* Cron.java:208 *)
definition HOUR :: int where "HOUR = 2" (* Cron.java:209 *)
definition DAY_OF_MONTH :: int where "DAY_OF_MONTH = 3" (* Cron.java:210 *)
definition MONTH :: int where "MONTH = 4" (* Cron.java:211 *)
definition DAY_OF_WEEK :: int where "DAY_OF_WEEK = 5" (* Cron.java:212 *)
definition YEAR :: int where "YEAR = 6" (* Cron.java:213 *)
definition ALL_SPEC_INT :: int where "ALL_SPEC_INT = -2" (* Cron.java:216, since b55d1c01db3f (was 99) *)
definition NO_SPEC_INT :: int where "NO_SPEC_INT = -3" (* Cron.java:217, since b55d1c01db3f (was 98) *)

definition SPACE :: char where "SPACE = CHR '' ''"
definition TAB :: char where "TAB = CHR 0x09"

text \<open>@{text \<open>MONTH_MAP\<close>} (Cron.java:220-233) and @{text \<open>DAY_MAP\<close>} (Cron.java:235).\<close>
definition month_map :: "string \<Rightarrow> int option" where
  "month_map name = map_of
     [(''JAN'', 0), (''FEB'', 1), (''MAR'', 2), (''APR'', 3), (''MAY'', 4), (''JUN'', 5),
      (''JUL'', 6), (''AUG'', 7), (''SEP'', 8), (''OCT'', 9), (''NOV'', 10), (''DEC'', 11)] name"

definition day_map :: "string \<Rightarrow> int option" where
  "day_map name = map_of
     [(''SUN'', 1), (''MON'', 2), (''TUE'', 3), (''WED'', 4), (''THU'', 5), (''FRI'', 6), (''SAT'', 7)] name"

(* Cron.java:1208-1214 *)
function skip_white_space :: "int \<Rightarrow> string \<Rightarrow> int" where
  "skip_white_space i s =
    (if i < jlen s \<and> (s ! nat i = SPACE \<or> s ! nat i = TAB) then skip_white_space (i + 1) s else i)"
  by pat_completeness auto
termination by (relation "measure (\<lambda>(i, s). nat (jlen s - i))") auto

text \<open>Cron.java:1216-1222. Note the Java condition @{text \<open>(c != ' ' || c != '\t')\<close>} is
  always true, so this skips to the end of the string; the model keeps that behaviour.\<close>
function find_next_white_space :: "int \<Rightarrow> string \<Rightarrow> int" where
  "find_next_white_space i s =
    (if i < jlen s \<and> (s ! nat i \<noteq> SPACE \<or> s ! nat i \<noteq> TAB) then find_next_white_space (i + 1) s else i)"
  by pat_completeness auto
termination by (relation "measure (\<lambda>(i, s). nat (jlen s - i))") auto

section \<open>Static helpers (Cron.java:1361-1441)\<close>

text \<open>The @{text \<open>ValueSet\<close>} class (Cron.java:1447-1450).\<close>
record value_set =
  vs_value :: int
  vs_pos :: int

text \<open>The scanning loop of @{text \<open>getValue\<close>} (Cron.java:1363-1371), assuming
  @{text \<open>0 \<le> i < s.length()\<close>}. Returns the final @{text \<open>i\<close>} and the accumulated digits.\<close>
function get_value_scan :: "string \<Rightarrow> int \<Rightarrow> string \<Rightarrow> int \<times> string" where
  "get_value_scan s i digits =
    (let c = s ! nat i in
      if is_digit c
      then (if i + 1 \<ge> jlen s then (i + 1, digits @ [c]) else get_value_scan s (i + 1) (digits @ [c]))
      else (i, digits))"
  by pat_completeness auto
termination by (relation "measure (\<lambda>(s, i, digits). nat (jlen s - i))") (auto simp: Let_def)

(* Cron.java:1361-1377 *)
definition get_value :: "int \<Rightarrow> string \<Rightarrow> int \<Rightarrow> value_set outcome" where
  "get_value v s i =
    (case char_at 1362 s i of
       Thrown l \<Rightarrow> Thrown l
     | Ok _ \<Rightarrow>
         (let (i', s1) = get_value_scan s i (int_to_string v)
          in case parse_int s1 of
               None \<Rightarrow> Thrown 1375
             | Some value \<Rightarrow> Ok \<lparr>vs_value = value, vs_pos = i'\<rparr>))"

(* Cron.java:1379-1383 *)
definition get_numeric_value :: "string \<Rightarrow> int \<Rightarrow> int outcome" where
  "get_numeric_value s i =
    (let end_of_val = find_next_white_space i s in
     case substring 1381 s i end_of_val of
       Thrown l \<Rightarrow> Thrown l
     | Ok v \<Rightarrow> (case parse_int v of None \<Rightarrow> Thrown 1382 | Some n \<Rightarrow> Ok n))"

(* Cron.java:1385-1393 *)
definition get_month_number :: "string \<Rightarrow> int" where
  "get_month_number s = (case month_map s of None \<Rightarrow> -1 | Some n \<Rightarrow> n)"

(* Cron.java:1395-1403 *)
definition get_day_of_week_number :: "string \<Rightarrow> int" where
  "get_day_of_week_number s = (case day_map s of None \<Rightarrow> -1 | Some n \<Rightarrow> n)"

(* Cron.java:1419-1421 *)
definition is_leap_year :: "int \<Rightarrow> bool" where
  "is_leap_year year \<longleftrightarrow> (year mod 4 = 0 \<and> year mod 100 \<noteq> 0) \<or> year mod 400 = 0"

(* Cron.java:1423-1441 *)
definition get_last_day_of_month :: "int \<Rightarrow> int \<Rightarrow> int outcome" where
  "get_last_day_of_month month_num year =
    (if month_num = 1 then Ok 31
     else if month_num = 2 then Ok (if is_leap_year year then 29 else 28)
     else if month_num = 3 then Ok 31
     else if month_num = 4 then Ok 30
     else if month_num = 5 then Ok 31
     else if month_num = 6 then Ok 30
     else if month_num = 7 then Ok 31
     else if month_num = 8 then Ok 31
     else if month_num = 9 then Ok 30
     else if month_num = 10 then Ok 31
     else if month_num = 11 then Ok 30
     else if month_num = 12 then Ok 31
     else Thrown 1437)"

section \<open>Parser state and monad\<close>

text \<open>The transient fields of @{text \<open>Cron\<close>} (Cron.java:240-253). A @{text \<open>TreeSet<Integer>\<close>}
  is modelled by an @{typ "int set"}; its @{text \<open>first()\<close>}, @{text \<open>last()\<close>} and
  @{text \<open>tailSet()\<close>} are modelled where they are used.\<close>
record cron_state =
  seconds :: "int set" (* Cron.java:240 *)
  minutes :: "int set" (* Cron.java:241 *)
  hours :: "int set" (* Cron.java:242 *)
  days_of_month :: "int set" (* Cron.java:243 *)
  months :: "int set" (* Cron.java:244 *)
  days_of_week :: "int set" (* Cron.java:245 *)
  years :: "int set" (* Cron.java:246 *)
  lastday_of_week :: bool (* Cron.java:248 *)
  nthday_of_week :: int (* Cron.java:249 *)
  lastday_of_month :: bool (* Cron.java:250 *)
  nearest_weekday :: bool (* Cron.java:251 *)
  lastday_offset :: int (* Cron.java:252 *)
  wildcard_fields :: "int set" (* Cron.java:238: the indices i with wildcardFields[i] = true *)

definition initial_state :: cron_state where
  "initial_state = \<lparr>seconds = {}, minutes = {}, hours = {}, days_of_month = {}, months = {},
    days_of_week = {}, years = {}, lastday_of_week = False, nthday_of_week = 0,
    lastday_of_month = False, nearest_weekday = False, lastday_offset = 0, wildcard_fields = {}\<rparr>"

text \<open>A computation that reads and updates the parser state and may throw.\<close>
type_synonym 'a cron_m = "cron_state \<Rightarrow> ('a \<times> cron_state) outcome"

definition return :: "'a \<Rightarrow> 'a cron_m" where
  "return a st = Ok (a, st)"

definition bind_m :: "'a cron_m \<Rightarrow> ('a \<Rightarrow> 'b cron_m) \<Rightarrow> 'b cron_m" where
  "bind_m m f st = (case m st of Ok (a, st') \<Rightarrow> f a st' | Thrown line \<Rightarrow> Thrown line | Diverges \<Rightarrow> Diverges)"

adhoc_overloading Monad_Syntax.bind \<rightleftharpoons> bind_m

definition throw :: "nat \<Rightarrow> 'a cron_m" where
  "throw line st = Thrown line"

definition lift :: "'a outcome \<Rightarrow> 'a cron_m" where
  "lift r st = (case r of Ok a \<Rightarrow> Ok (a, st) | Thrown line \<Rightarrow> Thrown line | Diverges \<Rightarrow> Diverges)"

definition get_state :: "cron_state cron_m" where
  "get_state st = Ok (st, st)"

definition modify :: "(cron_state \<Rightarrow> cron_state) \<Rightarrow> unit cron_m" where
  "modify f st = Ok ((), f st)"

definition when_m :: "bool \<Rightarrow> unit cron_m \<Rightarrow> unit cron_m" where
  "when_m c m = (if c then m else return ())"

(* Cron.java:1348-1358 *)
definition get_set :: "int \<Rightarrow> cron_state \<Rightarrow> int set option" where
  "get_set type st =
    (if type = SECOND then Some (seconds st)
     else if type = MINUTE then Some (minutes st)
     else if type = HOUR then Some (hours st)
     else if type = DAY_OF_MONTH then Some (days_of_month st)
     else if type = MONTH then Some (months st)
     else if type = DAY_OF_WEEK then Some (days_of_week st)
     else if type = YEAR then Some (years st)
     else None)"

text \<open>Replace the set returned by @{text \<open>getSet(type)\<close>}; models in-place mutation of that set.\<close>
definition put_set :: "int \<Rightarrow> int set \<Rightarrow> cron_state \<Rightarrow> cron_state" where
  "put_set type new st =
    (if type = SECOND then st\<lparr>seconds := new\<rparr>
     else if type = MINUTE then st\<lparr>minutes := new\<rparr>
     else if type = HOUR then st\<lparr>hours := new\<rparr>
     else if type = DAY_OF_MONTH then st\<lparr>days_of_month := new\<rparr>
     else if type = MONTH then st\<lparr>months := new\<rparr>
     else if type = DAY_OF_WEEK then st\<lparr>days_of_week := new\<rparr>
     else if type = YEAR then st\<lparr>years := new\<rparr>
     else st)"

text \<open>@{text \<open>getSet(type).add(v)\<close>}, throwing a @{text \<open>NullPointerException\<close>} at the given
  line for an unknown @{text \<open>type\<close>}.\<close>
definition set_add :: "nat \<Rightarrow> int \<Rightarrow> int \<Rightarrow> unit cron_m" where
  "set_add line type v st =
    (case get_set type st of
       None \<Rightarrow> Thrown line
     | Some tree_set \<Rightarrow> Ok ((), put_set type (insert v tree_set) st))"

definition java_rem :: "int \<Rightarrow> int \<Rightarrow> int" where
  "java_rem a b = sgn a * (\<bar>a\<bar> mod \<bar>b\<bar>)"

section \<open>java.time.LocalDateTime and LocalDateTimeLegacyWrapper\<close>

text \<open>A @{text \<open>LocalDateTime\<close>} (proleptic ISO calendar, no time zone). The nanosecond field is modelled
  with millisecond precision, which is all that @{text \<open>Cron\<close>} observes.\<close>
record ldt =
  ldt_year :: int
  ldt_month :: int
  ldt_day :: int
  ldt_hour :: int
  ldt_minute :: int
  ldt_second :: int
  ldt_milli :: int

definition ldt_key :: "ldt \<Rightarrow> int \<times> int \<times> int \<times> int \<times> int \<times> int \<times> int" where
  "ldt_key l = (ldt_year l, ldt_month l, ldt_day l, ldt_hour l, ldt_minute l, ldt_second l, ldt_milli l)"

text \<open>@{text \<open>LocalDateTime.isBefore\<close>} and @{text \<open>isAfter\<close>}: chronological (lexicographic) order.\<close>
definition ldt_is_before :: "ldt \<Rightarrow> ldt \<Rightarrow> bool" where
  "ldt_is_before a b \<longleftrightarrow> ldt_key a < ldt_key b"

definition ldt_is_after :: "ldt \<Rightarrow> ldt \<Rightarrow> bool" where
  "ldt_is_after a b \<longleftrightarrow> ldt_key b < ldt_key a"

text \<open>@{text \<open>Month.length(isLeap)\<close>}.\<close>
definition month_length :: "int \<Rightarrow> int \<Rightarrow> int" where
  "month_length m y = (if m = 2 then (if is_leap_year y then 29 else 28) else if m \<in> {4, 6, 9, 11} then 30 else 31)"

text \<open>A well-formed @{text \<open>LocalDateTime\<close>}; every value of type @{typ ldt} produced by the model is one.\<close>
definition valid_ldt :: "ldt \<Rightarrow> bool" where
  "valid_ldt l \<longleftrightarrow>
    1 \<le> ldt_month l \<and> ldt_month l \<le> 12 \<and>
    1 \<le> ldt_day l \<and> ldt_day l \<le> month_length (ldt_month l) (ldt_year l) \<and>
    0 \<le> ldt_hour l \<and> ldt_hour l \<le> 23 \<and> 0 \<le> ldt_minute l \<and> ldt_minute l \<le> 59 \<and>
    0 \<le> ldt_second l \<and> ldt_second l \<le> 59 \<and> 0 \<le> ldt_milli l \<and> ldt_milli l \<le> 999"

text \<open>The @{text \<open>with*\<close>} methods. They throw @{text \<open>DateTimeException\<close>} (modelled by @{term None})
  for out-of-range values; @{text \<open>withYear\<close>} and @{text \<open>withMonth\<close>} clamp the day of month.\<close>
definition ldt_with_year :: "int \<Rightarrow> ldt \<Rightarrow> ldt option" where
  "ldt_with_year y l =
    (if - 999999999 \<le> y \<and> y \<le> 999999999
     then Some (l\<lparr>ldt_year := y, ldt_day := min (ldt_day l) (month_length (ldt_month l) y)\<rparr>) else None)"

definition ldt_with_month :: "int \<Rightarrow> ldt \<Rightarrow> ldt option" where
  "ldt_with_month m l =
    (if 1 \<le> m \<and> m \<le> 12
     then Some (l\<lparr>ldt_month := m, ldt_day := min (ldt_day l) (month_length m (ldt_year l))\<rparr>) else None)"

definition ldt_with_day :: "int \<Rightarrow> ldt \<Rightarrow> ldt option" where
  "ldt_with_day d l =
    (if 1 \<le> d \<and> d \<le> month_length (ldt_month l) (ldt_year l) then Some (l\<lparr>ldt_day := d\<rparr>) else None)"

definition ldt_with_hour :: "int \<Rightarrow> ldt \<Rightarrow> ldt option" where
  "ldt_with_hour h l = (if 0 \<le> h \<and> h \<le> 23 then Some (l\<lparr>ldt_hour := h\<rparr>) else None)"

definition ldt_with_minute :: "int \<Rightarrow> ldt \<Rightarrow> ldt option" where
  "ldt_with_minute m l = (if 0 \<le> m \<and> m \<le> 59 then Some (l\<lparr>ldt_minute := m\<rparr>) else None)"

definition ldt_with_second :: "int \<Rightarrow> ldt \<Rightarrow> ldt option" where
  "ldt_with_second s l = (if 0 \<le> s \<and> s \<le> 59 then Some (l\<lparr>ldt_second := s\<rparr>) else None)"

definition next_day :: "ldt \<Rightarrow> ldt" where
  "next_day l =
    (if ldt_day l < month_length (ldt_month l) (ldt_year l) then l\<lparr>ldt_day := ldt_day l + 1\<rparr>
     else if ldt_month l < 12 then l\<lparr>ldt_month := ldt_month l + 1, ldt_day := 1\<rparr>
     else l\<lparr>ldt_year := ldt_year l + 1, ldt_month := 1, ldt_day := 1\<rparr>)"

definition prev_day :: "ldt \<Rightarrow> ldt" where
  "prev_day l =
    (if 1 < ldt_day l then l\<lparr>ldt_day := ldt_day l - 1\<rparr>
     else if 1 < ldt_month l
     then l\<lparr>ldt_month := ldt_month l - 1, ldt_day := month_length (ldt_month l - 1) (ldt_year l)\<rparr>
     else l\<lparr>ldt_year := ldt_year l - 1, ldt_month := 12, ldt_day := 31\<rparr>)"

text \<open>@{text \<open>plusDays\<close>}, by repeated application of the successor / predecessor day.\<close>
definition ldt_plus_days :: "int \<Rightarrow> ldt \<Rightarrow> ldt" where
  "ldt_plus_days n l = (if n \<ge> 0 then (next_day ^^ nat n) l else (prev_day ^^ nat (- n)) l)"

text \<open>@{text \<open>plusMonths\<close>}, with the day of month clamped to the length of the resulting month.\<close>
definition ldt_plus_months :: "int \<Rightarrow> ldt \<Rightarrow> ldt" where
  "ldt_plus_months n l =
    (let total = ldt_year l * 12 + (ldt_month l - 1) + n;
         y = total div 12; m = total mod 12 + 1
     in l\<lparr>ldt_year := y, ldt_month := m, ldt_day := min (ldt_day l) (month_length m y)\<rparr>)"

definition ldt_plus_years :: "int \<Rightarrow> ldt \<Rightarrow> ldt" where
  "ldt_plus_years n l =
    (let y = ldt_year l + n in l\<lparr>ldt_year := y, ldt_day := min (ldt_day l) (month_length (ldt_month l) y)\<rparr>)"

text \<open>@{text \<open>plusSeconds\<close>} carries into the date; @{text \<open>plusHours\<close>} and @{text \<open>plusMinutes\<close>} are
  special cases.\<close>
definition ldt_plus_seconds :: "int \<Rightarrow> ldt \<Rightarrow> ldt" where
  "ldt_plus_seconds n l =
    (let total = ldt_hour l * 3600 + ldt_minute l * 60 + ldt_second l + n;
         sod = total mod 86400
     in ldt_plus_days (total div 86400)
          (l\<lparr>ldt_hour := sod div 3600, ldt_minute := (sod mod 3600) div 60, ldt_second := sod mod 60\<rparr>))"

text \<open>@{text \<open>LocalDate.toEpochDay\<close>}.\<close>
definition epoch_day :: "ldt \<Rightarrow> int" where
  "epoch_day l =
    (let y = ldt_year l - 1;
         before_month = sum_list (map (\<lambda>m. month_length m (ldt_year l)) [1 .. ldt_month l - 1])
     in 365 * y + y div 4 - y div 100 + y div 400 + before_month + ldt_day l - 1 - 719162)"

text \<open>LocalDateTimeLegacyWrapper.java:19-130. The wrapper holds a mutable @{text \<open>LocalDateTime\<close>}; its
  mutators are modelled as partial functions on that value (@{term None} for an exception).
  Line numbers of each definition: getDayOfWeek 47-49, getMonth 51-53, setYear 55-57,
  setDayOfMonth 59-68, setMonth 70-79, setHour 81-89, setMinute 91-99, setSecond 101-109,
  plusYears 111-113.\<close>

definition wrapper_get_day_of_week :: "ldt \<Rightarrow> int" where
  "wrapper_get_day_of_week l = (((epoch_day l + 3) mod 7 + 1) mod 7) + 1"

definition wrapper_get_day_of_month :: "ldt \<Rightarrow> int" where
  "wrapper_get_day_of_month l = ldt_day l"

definition wrapper_get_hour :: "ldt \<Rightarrow> int" where
  "wrapper_get_hour l = ldt_hour l"

definition wrapper_get_minute :: "ldt \<Rightarrow> int" where
  "wrapper_get_minute l = ldt_minute l"

definition wrapper_get_second :: "ldt \<Rightarrow> int" where
  "wrapper_get_second l = ldt_second l"

definition wrapper_get_year :: "ldt \<Rightarrow> int" where
  "wrapper_get_year l = ldt_year l"

definition wrapper_get_month :: "ldt \<Rightarrow> int" where
  "wrapper_get_month l = ldt_month l - 1"

definition wrapper_set_year :: "int \<Rightarrow> ldt \<Rightarrow> ldt option" where
  "wrapper_set_year year l = ldt_with_year year l"

definition wrapper_set_day_of_month :: "int \<Rightarrow> ldt \<Rightarrow> ldt option" where
  "wrapper_set_day_of_month day_of_month l =
    (let length_of_month = month_length (ldt_month l) (ldt_year l) in
     if day_of_month \<le> length_of_month then ldt_with_day day_of_month l
     else ldt_with_day (day_of_month mod length_of_month)
            (ldt_plus_months (day_of_month div length_of_month) l))"

definition wrapper_set_month :: "int \<Rightarrow> ldt \<Rightarrow> ldt option" where
  "wrapper_set_month month l =
    (let month = month + 1 in
     if month \<le> 12 then ldt_with_month month l
     else ldt_with_month (month mod 12) (ldt_plus_years (month div 12) l))"

definition wrapper_set_hour :: "int \<Rightarrow> ldt \<Rightarrow> ldt option" where
  "wrapper_set_hour hour l =
    (if hour < 24 then ldt_with_hour hour l
     else ldt_with_hour (hour mod 24) (ldt_plus_days (hour div 24) l))"

definition wrapper_set_minute :: "int \<Rightarrow> ldt \<Rightarrow> ldt option" where
  "wrapper_set_minute minute l =
    (if minute < 60 then ldt_with_minute minute l
     else ldt_with_minute (minute mod 60) (ldt_plus_seconds (3600 * (minute div 60)) l))"

definition wrapper_set_second :: "int \<Rightarrow> ldt \<Rightarrow> ldt option" where
  "wrapper_set_second second l =
    (if second < 60 then ldt_with_second second l
     else ldt_with_second (second mod 60) (ldt_plus_seconds (60 * (second div 60)) l))"

definition wrapper_plus_years :: "int \<Rightarrow> ldt \<Rightarrow> ldt" where
  "wrapper_plus_years n l = ldt_plus_years n l"

section \<open>Control flow of getNextValidTimeAfter\<close>

text \<open>The body of the @{text \<open>while (gotOne == false)\<close>} loop (Cron.java:314-696) manipulates the mutable
  wrapper @{text \<open>cl\<close>}. It is modelled as a state monad over the wrapped @{typ ldt}, whose result type
  also represents the non-local exits @{text \<open>continue\<close>}, @{text \<open>return\<close>} and exceptions.\<close>
datatype 'a fres = Normal 'a ldt | Continue_loop ldt | Return_value int | Raised nat

type_synonym 'a flow = "ldt \<Rightarrow> 'a fres"

definition flow_return :: "'a \<Rightarrow> 'a flow" where
  "flow_return a cl = Normal a cl"

definition flow_bind :: "'a flow \<Rightarrow> ('a \<Rightarrow> 'b flow) \<Rightarrow> 'b flow" where
  "flow_bind m f cl =
    (case m cl of Normal a cl' \<Rightarrow> f a cl' | Continue_loop cl' \<Rightarrow> Continue_loop cl'
       | Return_value v \<Rightarrow> Return_value v | Raised line \<Rightarrow> Raised line)"

adhoc_overloading Monad_Syntax.bind \<rightleftharpoons> flow_bind

text \<open>@{text \<open>continue;\<close>}\<close>
definition flow_continue :: "'a flow" where
  "flow_continue cl = Continue_loop cl"

text \<open>@{text \<open>return v;\<close>}\<close>
definition flow_return_value :: "int \<Rightarrow> 'a flow" where
  "flow_return_value v cl = Return_value v"

definition flow_when :: "bool \<Rightarrow> unit flow \<Rightarrow> unit flow" where
  "flow_when b m = (if b then m else flow_return ())"

definition flow_get :: "ldt flow" where
  "flow_get cl = Normal cl cl"

text \<open>A call to one of the wrapper's mutators, throwing at the given Java line on failure.\<close>
definition flow_set :: "nat \<Rightarrow> (int \<Rightarrow> ldt \<Rightarrow> ldt option) \<Rightarrow> int \<Rightarrow> unit flow" where
  "flow_set line setter x cl = (case setter x cl of None \<Rightarrow> Raised line | Some cl' \<Rightarrow> Normal () cl')"

text \<open>@{text \<open>set.tailSet(x)\<close>} followed by the @{text \<open>st != null && st.size() != 0\<close>} test and
  @{text \<open>st.first()\<close>}: the least element @{text \<open>\<ge> x\<close>}, if any.\<close>
definition tail_first :: "int set \<Rightarrow> int \<Rightarrow> int option" where
  "tail_first s x = (if \<exists>v \<in> s. x \<le> v then Some (Min {v \<in> s. x \<le> v}) else None)"

text \<open>@{text \<open>set.first()\<close>} throws @{text \<open>NoSuchElementException\<close>} on an empty set.\<close>
definition flow_first :: "nat \<Rightarrow> int set \<Rightarrow> int flow" where
  "flow_first line s = (if s = {} then (\<lambda>cl. Raised line) else flow_return (Min s))"

section \<open>getNextValidTimeAfter: seconds, minutes, hours (Cron.java:326-378)\<close>

text \<open>Each block re-reads the wrapper fields it needs (as the Java does) and finishes with
  @{term flow_continue} exactly where the Java executes @{text \<open>continue\<close>}.\<close>

text \<open>Cron.java:323-335\<close>
definition next_second :: "cron_state \<Rightarrow> int flow" where
  "next_second c = do {
    cl \<leftarrow> flow_get;
    let sec = wrapper_get_second cl;
    let min = wrapper_get_minute cl;
    (sec, min) \<leftarrow> (case tail_first (seconds c) sec of
      Some first_sec \<Rightarrow> flow_return (first_sec, min)
    | None \<Rightarrow> do {
        first_sec \<leftarrow> flow_first 331 (seconds c);
        let min = min + 1;
        flow_set 333 wrapper_set_minute min;
        flow_return (first_sec, min) });
    flow_set 335 wrapper_set_second sec;
    flow_return sec
  }"

text \<open>Cron.java:337-356\<close>
definition next_minute :: "cron_state \<Rightarrow> int flow" where
  "next_minute c = do {
    cl \<leftarrow> flow_get;
    let min = wrapper_get_minute cl;
    let hr = wrapper_get_hour cl;
    let t = -1;
    (t, min, hr) \<leftarrow> (case tail_first (minutes c) min of
      Some first_min \<Rightarrow> flow_return (min, first_min, hr)
    | None \<Rightarrow> do {
        first_min \<leftarrow> flow_first 347 (minutes c);
        flow_return (t, first_min, hr + 1) });
    if min \<noteq> t
    then do {
      flow_set 351 wrapper_set_second 0;
      flow_set 352 wrapper_set_minute min;
      flow_set 353 wrapper_set_hour hr;
      flow_continue }
    else do { flow_set 356 wrapper_set_minute min; flow_return min }
  }"

text \<open>Cron.java:358-378\<close>
definition next_hour :: "cron_state \<Rightarrow> int flow" where
  "next_hour c = do {
    cl \<leftarrow> flow_get;
    let hr = wrapper_get_hour cl;
    let day = wrapper_get_day_of_month cl;
    let t = -1;
    (t, hr, day) \<leftarrow> (case tail_first (hours c) hr of
      Some first_hr \<Rightarrow> flow_return (hr, first_hr, day)
    | None \<Rightarrow> do {
        first_hr \<leftarrow> flow_first 368 (hours c);
        flow_return (t, first_hr, day + 1) });
    if hr \<noteq> t
    then do {
      flow_set 372 wrapper_set_second 0;
      flow_set 373 wrapper_set_minute 0;
      flow_set 374 wrapper_set_day_of_month day;
      flow_set 375 wrapper_set_hour hr;
      flow_continue }
    else do { flow_set 378 wrapper_set_hour hr; flow_return hr }
  }"

section \<open>getNextValidTimeAfter: day of month (Cron.java:387-499)\<close>

text \<open>@{text \<open>cl.plusYears(1)\<close>} and similar unconditional mutations of @{text \<open>cl\<close>}.\<close>
definition flow_modify :: "(ldt \<Rightarrow> ldt) \<Rightarrow> unit flow" where
  "flow_modify f cl = Normal () (f cl)"

text \<open>An exception thrown by a @{text \<open>java.time\<close>} call.\<close>
definition flow_raise :: "nat \<Rightarrow> 'a flow" where
  "flow_raise line cl = Raised line"

text \<open>@{text \<open>LocalDateTime.getDayOfWeek()\<close>} as an ISO number (Monday = 1, ..., Sunday = 7).\<close>
definition ldt_iso_day_of_week :: "ldt \<Rightarrow> int" where
  "ldt_iso_day_of_week l = (epoch_day l + 3) mod 7 + 1"

definition ISO_SATURDAY :: int where "ISO_SATURDAY = 6"
definition ISO_SUNDAY :: int where "ISO_SUNDAY = 7"

text \<open>A call to @{text \<open>getLastDayOfMonth\<close>}, which throws at the line recorded by that method.\<close>
definition flow_lift :: "int outcome \<Rightarrow> int flow" where
  "flow_lift r cl = (case r of Ok v \<Rightarrow> Normal v cl | Thrown line \<Rightarrow> Raised line | Diverges \<Rightarrow> Raised 0)"

text \<open>Run a computation on a different wrapper (the local @{text \<open>tcal\<close>}), leaving @{text \<open>cl\<close>} untouched.\<close>
definition flow_sub :: "'a flow \<Rightarrow> ldt \<Rightarrow> 'a flow" where
  "flow_sub m start cl =
    (case m start of Normal a _ \<Rightarrow> Normal a cl | Raised line \<Rightarrow> Raised line
       | Continue_loop _ \<Rightarrow> Raised 0 | Return_value _ \<Rightarrow> Raised 0)"

definition CALENDAR_SUNDAY :: int where "CALENDAR_SUNDAY = 1"
definition CALENDAR_SATURDAY :: int where "CALENDAR_SATURDAY = 7"

text \<open>The statements that build and use @{text \<open>tcal\<close>} for a @{text \<open>W\<close>} (nearest weekday) rule. They appear
  twice in Java: at Cron.java:411-436 (@{text \<open>LW\<close>}, @{text \<open>base\<close>} = 411) and at Cron.java:446-471
  (@{text \<open>W\<close>}, @{text \<open>base\<close>} = 446); every line number is @{text \<open>base\<close>} plus a fixed offset, which
  is how exceptions are attributed. Returns the adjusted day and the final @{text \<open>tcal\<close>}.\<close>
definition nearest_weekday_tcal ::
  "nat \<Rightarrow> ldt \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> (int \<times> ldt) flow" where
  "nearest_weekday_tcal base now day mon year sec min_val hr = flow_sub (do {
    flow_set (base + 1) wrapper_set_second 0;
    flow_set (base + 2) wrapper_set_minute 0;
    flow_set (base + 3) wrapper_set_hour 0;
    flow_set (base + 4) wrapper_set_day_of_month day;
    flow_set (base + 5) wrapper_set_month (mon - 1);
    flow_set (base + 6) wrapper_set_year year;
    ldom \<leftarrow> flow_lift (get_last_day_of_month mon year);
    tcal \<leftarrow> flow_get;
    let dow = wrapper_get_day_of_week tcal;
    let day =
      (if dow = CALENDAR_SATURDAY \<and> day = 1 then day + 2
       else if dow = CALENDAR_SATURDAY then day - 1
       else if dow = CALENDAR_SUNDAY \<and> day = ldom then day - 2
       else if dow = CALENDAR_SUNDAY then day + 1
       else day);
    flow_set (base + 21) wrapper_set_second sec;
    flow_set (base + 22) wrapper_set_minute min_val;
    flow_set (base + 23) wrapper_set_hour hr;
    flow_set (base + 24) wrapper_set_day_of_month day;
    flow_set (base + 25) wrapper_set_month (mon - 1);
    tcal \<leftarrow> flow_get;
    flow_return (day, tcal) }) now"

text \<open>Cron.java:390-499 (the @{text \<open>W\<close>} branch is the rewritten block of commit d75be514, new lines 444-466):
  the day-of-month rule. Returns @{text \<open>(day, mon, tmon)\<close>} when the Java
  falls through to line 641 and @{term flow_continue} at Cron.java:498.\<close>
definition next_dom_rule ::
  "cron_state \<Rightarrow> ldt \<Rightarrow> ldt \<Rightarrow> ldt \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> (int \<times> int \<times> int) flow" where
  "next_dom_rule c now after_ldt first_valid sec min_val hr day mon tmon = do {
    let st = tail_first (days_of_month c) day;
    (t, day, mon, tmon) \<leftarrow>
      (if lastday_of_month c then
         (if \<not> nearest_weekday c then do {
            let t = day;
            cl \<leftarrow> flow_get;
            ldom \<leftarrow> flow_lift (get_last_day_of_month mon (wrapper_get_year cl));
            let day = ldom - lastday_offset c;
            if t > day then do {
              let mon = mon + 1;
              if mon > 12 then do {
                flow_modify (wrapper_plus_years 1);
                flow_return (t, 1, 1, 3333) }
              else flow_return (t, 1, mon, tmon) }
            else flow_return (t, day, mon, tmon) }
          else do {
            let t = day;
            cl \<leftarrow> flow_get;
            ldom \<leftarrow> flow_lift (get_last_day_of_month mon (wrapper_get_year cl));
            let day = ldom - lastday_offset c;
            (day, tcal) \<leftarrow> nearest_weekday_tcal 411 now day mon (wrapper_get_year cl) sec min_val hr;
            if ldt_is_before tcal after_ldt
            then flow_return (t, 1, mon + 1, tmon)
            else flow_return (t, day, mon, tmon) })
       else if nearest_weekday c then do {
         let t = day;
         day \<leftarrow> flow_first 444 (days_of_month c);
         cl \<leftarrow> flow_get;
         let candidate = ldt_plus_days (day - 1) (cl\<lparr>ldt_day := 1\<rparr>);
         ldom \<leftarrow> flow_lift (get_last_day_of_month mon (wrapper_get_year cl));
         let dow = ldt_iso_day_of_week candidate;
         let day =
           (if dow = ISO_SATURDAY \<and> day = 1 then day + 2
            else if dow = ISO_SATURDAY then day - 1
            else if dow = ISO_SUNDAY \<and> day = ldom then day - 2
            else if dow = ISO_SUNDAY then day + 1
            else day);
         rolls_over \<leftarrow> (if ldt_month candidate \<noteq> mon then flow_return True
           else (case ldt_with_day day candidate of
                   None \<Rightarrow> flow_raise 461
                 | Some shifted \<Rightarrow> flow_return (ldt_is_before shifted first_valid)));
         if rolls_over then flow_return (t, 1, mon + 1, tmon)
         else flow_return (t, day, mon, tmon) }
       else (case st of
         Some first_day \<Rightarrow> do {
           let t = day;
           cl \<leftarrow> flow_get;
           last_day \<leftarrow> flow_lift (get_last_day_of_month mon (wrapper_get_year cl));
           if first_day > last_day then do {
             day \<leftarrow> flow_first 482 (days_of_month c);
             flow_return (t, day, mon + 1, tmon) }
           else flow_return (t, first_day, mon, tmon) }
       | None \<Rightarrow> do {
           day \<leftarrow> flow_first 486 (days_of_month c);
           flow_return (-1, day, mon + 1, tmon) }));
    if day \<noteq> t \<or> mon \<noteq> tmon then do {
      flow_set 491 wrapper_set_second 0;
      flow_set 492 wrapper_set_minute 0;
      flow_set 493 wrapper_set_hour 0;
      flow_set 494 wrapper_set_day_of_month day;
      flow_set 495 wrapper_set_month (mon - 1);
      flow_continue }
    else flow_return (day, mon, tmon)
  }"

section \<open>getNextValidTimeAfter: day of week (Cron.java:500-624)\<close>

text \<open>The five statements @{text \<open>cl.setSecond(0); cl.setMinute(0); cl.setHour(0); cl.setDayOfMonth(d);
  cl.setMonth(m); continue;\<close>} that recur throughout the day rules. @{text \<open>base\<close>} is the Java line of the
  first statement (e.g. 518, 535, 570, 578, 607, 615) and the others follow consecutively.\<close>
definition flow_jump :: "nat \<Rightarrow> int \<Rightarrow> int \<Rightarrow> 'a flow" where
  "flow_jump base day month_arg = do {
    flow_set base wrapper_set_second 0;
    flow_set (base + 1) wrapper_set_minute 0;
    flow_set (base + 2) wrapper_set_hour 0;
    flow_set (base + 3) wrapper_set_day_of_month day;
    flow_set (base + 4) wrapper_set_month month_arg;
    flow_continue }"

text \<open>Cron.java:501-543 (last @{text \<open>XXXL\<close>} day of week in the month)\<close>
definition next_dow_last :: "cron_state \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int flow" where
  "next_dow_last c day mon = do {
    dow \<leftarrow> flow_first 503 (days_of_week c);
    cl \<leftarrow> flow_get;
    let c_dow = wrapper_get_day_of_week cl;
    let days_to_add = 0;
    let days_to_add = (if c_dow < dow then dow - c_dow else days_to_add);
    let days_to_add = (if c_dow > dow then dow + (7 - c_dow) else days_to_add);
    l_day \<leftarrow> flow_lift (get_last_day_of_month mon (wrapper_get_year cl));
    if day + days_to_add > l_day then flow_jump 518 1 mon
    else do {
      let days_to_add = while (\<lambda>d. day + d + 7 \<le> l_day) (\<lambda>d. d + 7) days_to_add;
      let day = day + days_to_add;
      if days_to_add > 0 then flow_jump 535 day (mon - 1)
      else flow_return day } }"

text \<open>Cron.java:544-585 (the Nth day of week in the month)\<close>
definition next_dow_nth :: "cron_state \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int flow" where
  "next_dow_nth c day mon = do {
    dow \<leftarrow> flow_first 546 (days_of_week c);
    cl \<leftarrow> flow_get;
    let c_dow = wrapper_get_day_of_week cl;
    let days_to_add = 0;
    let days_to_add = (if c_dow < dow then dow - c_dow else if c_dow > dow then dow + (7 - c_dow) else days_to_add);
    let day_shifted = (days_to_add > 0);
    let day = day + days_to_add;
    let week_of_month = day div 7;
    let week_of_month = (if day mod 7 > 0 then week_of_month + 1 else week_of_month);
    let days_to_add = (nthday_of_week c - week_of_month) * 7;
    let day = day + days_to_add;
    past_end \<leftarrow> (if days_to_add < 0 then flow_return True
      else do {
        l_day \<leftarrow> flow_lift (get_last_day_of_month mon (wrapper_get_year cl));
        flow_return (day > l_day) });
    if past_end then flow_jump 570 1 mon
    else if days_to_add > 0 \<or> day_shifted then flow_jump 578 day (mon - 1)
    else flow_return day }"

text \<open>Cron.java:586-624 (the next listed day of week)\<close>
definition next_dow_plain :: "cron_state \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int flow" where
  "next_dow_plain c day mon = do {
    cl \<leftarrow> flow_get;
    let c_dow = wrapper_get_day_of_week cl;
    dow \<leftarrow> flow_first 588 (days_of_week c);
    let dow = (case tail_first (days_of_week c) c_dow of Some v \<Rightarrow> v | None \<Rightarrow> dow);
    let days_to_add = 0;
    let days_to_add = (if c_dow < dow then dow - c_dow else days_to_add);
    let days_to_add = (if c_dow > dow then dow + (7 - c_dow) else days_to_add);
    l_day \<leftarrow> flow_lift (get_last_day_of_month mon (wrapper_get_year cl));
    if day + days_to_add > l_day then flow_jump 607 1 mon
    else if days_to_add > 0 then flow_jump 615 (day + days_to_add) (mon - 1)
    else flow_return day }"

text \<open>Cron.java:388-390, 500-501, 544, 586, 625-629 and 630-643: choose the day rule, then apply the
  chosen day and check @{text \<open>MAX_YEAR\<close>}. Returns @{text \<open>(mon, year)\<close>} as recomputed at Cron.java:632-635.\<close>
definition next_day_rules ::
  "int \<Rightarrow> cron_state \<Rightarrow> ldt \<Rightarrow> ldt \<Rightarrow> ldt \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> (int \<times> int) flow" where
  "next_day_rules max_year c now after_ldt first_valid sec min_val hr day mon tmon = do {
    let day_of_m_spec = (NO_SPEC_INT \<notin> days_of_month c);
    let day_of_w_spec = (NO_SPEC_INT \<notin> days_of_week c);
    day \<leftarrow> (if day_of_m_spec \<and> \<not> day_of_w_spec then do {
        (day, mon, tmon) \<leftarrow> next_dom_rule c now after_ldt first_valid sec min_val hr day mon tmon;
        flow_return day }
      else if day_of_w_spec \<and> \<not> day_of_m_spec then
        (if lastday_of_week c then next_dow_last c day mon
         else if nthday_of_week c \<noteq> 0 then next_dow_nth c day mon
         else next_dow_plain c day mon)
      else flow_return_value (-1));
    flow_set 630 wrapper_set_day_of_month day;
    cl \<leftarrow> flow_get;
    let mon = wrapper_get_month cl + 1;
    let year = wrapper_get_year cl;
    if year > max_year then flow_return_value (-1) else flow_return (mon, year) }"

section \<open>getNextValidTimeAfter: month, year and the main loop (Cron.java:307-316, 645-702)\<close>

text \<open>Cron.java:645-667 (month). Takes the @{text \<open>mon\<close>} and @{text \<open>year\<close>} computed at Cron.java:632-635.\<close>
definition next_month :: "cron_state \<Rightarrow> int \<Rightarrow> int \<Rightarrow> unit flow" where
  "next_month c mon year = do {
    (t, mon, year) \<leftarrow> (case tail_first (months c) mon of
      Some first_mon \<Rightarrow> flow_return (mon, first_mon, year)
    | None \<Rightarrow> do {
        first_mon \<leftarrow> flow_first 651 (months c);
        flow_return (-1, first_mon, year + 1) });
    if mon \<noteq> t then do {
      flow_set 655 wrapper_set_second 0;
      flow_set 656 wrapper_set_minute 0;
      flow_set 657 wrapper_set_hour 0;
      flow_set 658 wrapper_set_day_of_month 1;
      flow_set 659 wrapper_set_month (mon - 1);
      flow_set 662 wrapper_set_year year;
      flow_continue }
    else flow_set 665 wrapper_set_month (mon - 1)
  }"

text \<open>Cron.java:669-693 (year)\<close>
definition next_year :: "cron_state \<Rightarrow> unit flow" where
  "next_year c = do {
    cl \<leftarrow> flow_get;
    let year = wrapper_get_year cl;
    (t, year) \<leftarrow> (case tail_first (years c) year of
      Some first_year \<Rightarrow> flow_return (year, first_year)
    | None \<Rightarrow> flow_return_value (-1));
    if year \<noteq> t then do {
      flow_set 683 wrapper_set_second 0;
      flow_set 684 wrapper_set_minute 0;
      flow_set 685 wrapper_set_hour 0;
      flow_set 686 wrapper_set_day_of_month 1;
      flow_set 687 wrapper_set_month 0;
      flow_set 690 wrapper_set_year year;
      flow_continue }
    else flow_set 693 wrapper_set_year year
  }"

text \<open>One iteration of the @{text \<open>while (gotOne == false)\<close>} loop, Cron.java:314-695. Completing normally
  corresponds to @{text \<open>gotOne = true\<close>}.\<close>
definition next_iteration ::
  "int \<Rightarrow> cron_state \<Rightarrow> ldt \<Rightarrow> ldt \<Rightarrow> ldt \<Rightarrow> unit flow" where
  "next_iteration max_year c now after_ldt first_valid = do {
    cl \<leftarrow> flow_get;
    (if wrapper_get_year cl > 2999 then flow_return_value (-1) else flow_return ());
    sec \<leftarrow> next_second c;
    min_val \<leftarrow> next_minute c;
    hr \<leftarrow> next_hour c;
    cl \<leftarrow> flow_get;
    let day = wrapper_get_day_of_month cl;
    let mon = wrapper_get_month cl + 1;
    let tmon = mon;
    (mon, year) \<leftarrow> next_day_rules max_year c now after_ldt first_valid sec min_val hr day mon tmon;
    next_month c mon year;
    next_year c
  }"

datatype loop_state = Running ldt | Done ldt | Out int | Err nat

text \<open>Cron.java:307-325 and 696-701. @{text \<open>to_ldt\<close>} is @{text \<open>LocalDateTime.ofInstant(Instant.ofEpochMilli(time), timeZone)\<close>}
  and @{text \<open>from_ldt\<close>} is @{text \<open>nextRuntime.atZone(timeZone).toInstant().toEpochMilli()\<close>}; the time zone
  is left abstract. @{term now} is @{text \<open>LocalDateTime.now(timeZone)\<close>}.\<close>
definition get_next_valid_time_after ::
  "int \<Rightarrow> ldt \<Rightarrow> (int \<Rightarrow> ldt) \<Rightarrow> (ldt \<Rightarrow> int) \<Rightarrow> cron_state \<Rightarrow> int \<Rightarrow> int outcome" where
  "get_next_valid_time_after max_year now to_ldt from_ldt c time =
    (let after_ldt = ldt_plus_seconds 1 (to_ldt time);
         first_valid = after_ldt\<lparr>ldt_milli := 0\<rparr>;
         cl = first_valid;
         step = (\<lambda>s. case s of
           Running cl \<Rightarrow>
             (case next_iteration max_year c now after_ldt first_valid cl of
                Normal _ cl' \<Rightarrow> Done cl' | Continue_loop cl' \<Rightarrow> Running cl'
              | Return_value v \<Rightarrow> Out v | Raised line \<Rightarrow> Err line)
         | other \<Rightarrow> other)
     in case while_option (\<lambda>s. case s of Running _ \<Rightarrow> True | _ \<Rightarrow> False) step (Running cl) of
          None \<Rightarrow> Diverges
        | Some (Done cl') \<Rightarrow> Ok (from_ldt cl')
        | Some (Out v) \<Rightarrow> Ok v
        | Some (Err line) \<Rightarrow> Thrown line
        | Some (Running _) \<Rightarrow> Diverges)"

section \<open>addToSet (Cron.java:1224-1346)\<close>

locale cron_env =
  fixes max_year :: int (* Cron.java:257: MAX_YEAR *)
  assumes max_year_range: "1970 \<le> max_year" "max_year \<le> 2999"
begin

text \<open>Cron.java:1269-1310: default bounds by type.\<close>
definition default_bounds :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<times> int" where
  "default_bounds type start_at stop_at =
    (if type = SECOND \<or> type = MINUTE then
       ((if start_at = -1 \<or> start_at = ALL_SPEC_INT then 0 else start_at), (if stop_at = -1 then 59 else stop_at))
     else if type = HOUR then
       ((if start_at = -1 \<or> start_at = ALL_SPEC_INT then 0 else start_at), (if stop_at = -1 then 23 else stop_at))
     else if type = DAY_OF_MONTH then
       ((if start_at = -1 \<or> start_at = ALL_SPEC_INT then 1 else start_at), (if stop_at = -1 then 31 else stop_at))
     else if type = MONTH then
       ((if start_at = -1 \<or> start_at = ALL_SPEC_INT then 1 else start_at), (if stop_at = -1 then 12 else stop_at))
     else if type = DAY_OF_WEEK then
       ((if start_at = -1 \<or> start_at = ALL_SPEC_INT then 1 else start_at), (if stop_at = -1 then 7 else stop_at))
     else if type = YEAR then
       ((if start_at = -1 \<or> start_at = ALL_SPEC_INT then 1970 else start_at), (if stop_at = -1 then max_year else stop_at))
     else (start_at, stop_at))"

text \<open>Cron.java:1317-1326: the modulus used when the range wraps around.\<close>
definition wrap_modulus :: "int \<Rightarrow> int outcome" where
  "wrap_modulus type =
    (if type = SECOND then Ok 60
     else if type = MINUTE then Ok 60
     else if type = HOUR then Ok 24
     else if type = MONTH then Ok 12
     else if type = DAY_OF_WEEK then Ok 7
     else if type = DAY_OF_MONTH then Ok 31
     else if type = YEAR then Thrown 1324
     else Thrown 1325)"

text \<open>Cron.java:1331-1344: the value added by one iteration of the fill loop.\<close>
definition fill_value :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int" where
  "fill_value type wrap_max i =
    (if wrap_max = -1 then i
     else (let i2 = java_rem i wrap_max in
           if i2 = 0 \<and> (type = MONTH \<or> type = DAY_OF_WEEK \<or> type = DAY_OF_MONTH) then wrap_max else i2))"

text \<open>Cron.java:1319-1334 (new numbering 1319; tagged 1330-1345), the loop
  @{text \<open>for (long i = startAt; i <= stopAt; i += incr)\<close>}. The result is @{term None} if the loop does
  not terminate (a non-positive increment other than the ones handled earlier).\<close>
definition fill_loop :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int set \<Rightarrow> int set option" where
  "fill_loop type wrap_max start_at stop_at incr tree_set =
    map_option snd (while_option (\<lambda>(i, _). i \<le> stop_at)
      (\<lambda>(i, acc). (i + incr, insert (fill_value type wrap_max i) acc)) (start_at, tree_set))"

text \<open>Cron.java:1224-1346. Statement correspondence, in order:
  1227-1248 range checks by type; 1250-1257 single value (@{text \<open>incr == 0 || incr == -1\<close>}) and return;
  1260-1266 the ALL marker and @{text \<open>incr = 1\<close>}; 1269-1310 default bounds; 1312-1328 wrap-around modulus;
  1330-1345 the fill loop.\<close>
definition add_to_set :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> unit cron_m" where
  "add_to_set val end incr type = do {
     (if type = SECOND \<or> type = MINUTE then
        when_m ((val < 0 \<or> val > 59 \<or> end > 59) \<and> val \<noteq> ALL_SPEC_INT) (throw 1230)
      else if type = HOUR then
        when_m ((val < 0 \<or> val > 23 \<or> end > 23) \<and> val \<noteq> ALL_SPEC_INT) (throw 1234)
      else if type = DAY_OF_MONTH then
        when_m ((val < 1 \<or> val > 31 \<or> end > 31) \<and> val \<noteq> ALL_SPEC_INT \<and> val \<noteq> NO_SPEC_INT) (throw 1238)
      else if type = MONTH then
        when_m ((val < 1 \<or> val > 12 \<or> end > 12) \<and> val \<noteq> ALL_SPEC_INT) (throw 1242)
      else if type = DAY_OF_WEEK then
        when_m ((val = 0 \<or> val > 7 \<or> end > 7) \<and> val \<noteq> ALL_SPEC_INT \<and> val \<noteq> NO_SPEC_INT) (throw 1246)
      else return ());
     if (incr = 0 \<or> incr = -1) \<and> val \<noteq> ALL_SPEC_INT then
       (if val \<noteq> -1 then set_add 1252 type val else set_add 1254 type NO_SPEC_INT)
     else do {
       incr \<leftarrow> (if val = ALL_SPEC_INT \<and> incr \<le> 0
               then do { modify (\<lambda>st. st\<lparr>wildcard_fields := insert type (wildcard_fields st)\<rparr>); return 1 }
               else return incr);
       let (start_at, stop_at) = default_bounds type val end;
       (wrap_max, stop_at) \<leftarrow> (if stop_at < start_at
                         then do { m \<leftarrow> lift (wrap_modulus type); return (m, stop_at + m) }
                         else return (-1, stop_at));
       st \<leftarrow> get_state;
       (case get_set type st of
          None \<Rightarrow> throw 1333
        | Some tree_set \<Rightarrow>
            (case fill_loop type wrap_max start_at stop_at incr tree_set of
               None \<Rightarrow> (\<lambda>st. Diverges)
             | Some tree_set' \<Rightarrow> modify (put_set type tree_set')))
     }
   }"

section \<open>checkNext (Cron.java:1053-1180)\<close>

text \<open>@{text \<open>Integer.parseInt(String.valueOf(c))\<close>}, throwing at the given line.\<close>
definition parse_char_int :: "nat \<Rightarrow> char \<Rightarrow> int outcome" where
  "parse_char_int line c = (case parse_int [c] of None \<Rightarrow> Thrown line | Some n \<Rightarrow> Ok n)"

text \<open>Cron.java:1100-1106, shared by @{text \<open>checkNext\<close>} and @{text \<open>storeExpressionVals\<close>}:
  @{text \<open>nthdayOfWeek = Integer.parseInt(s.substring(i))\<close>} followed by the range test, where any
  exception is rethrown by the @{text \<open>catch\<close>} at the given line.\<close>
definition parse_nth :: "nat \<Rightarrow> string \<Rightarrow> int \<Rightarrow> int outcome" where
  "parse_nth line s i =
    (case substring_from line s i of
       Thrown _ \<Rightarrow> Thrown line
     | Ok r \<Rightarrow> (case parse_int r of
                None \<Rightarrow> Thrown line
              | Some n \<Rightarrow> if n < 1 \<or> n > 5 then Thrown line else Ok n)
     | Diverges \<Rightarrow> Diverges)"

text \<open>Cron.java:1065-1076: the @{text \<open>'L'\<close>} case.\<close>
definition check_next_L :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int cron_m" where
  "check_next_L i val type = do {
     (if type = DAY_OF_WEEK
      then do { when_m (val < 1 \<or> val > 7) (throw 1067); modify (\<lambda>st. st\<lparr>lastday_of_week := True\<rparr>) }
      else throw 1070);
     set_add 1073 type val;
     return (i + 1)
   }"

text \<open>Cron.java:1078-1092: the @{text \<open>'W'\<close>} case.\<close>
definition check_next_W :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int cron_m" where
  "check_next_W i val type = do {
     (if type = DAY_OF_MONTH
      then modify (\<lambda>st. st\<lparr>nearest_weekday := True\<rparr>)
      else throw 1082);
     when_m (val < 1 \<or> val > 31) (throw 11107);
     set_add 1089 type val;
     return (i + 1)
   }"

text \<open>Cron.java:1094-1112: the @{text \<open>'#'\<close>} case.\<close>
definition check_next_hash :: "int \<Rightarrow> string \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int cron_m" where
  "check_next_hash i s val type = do {
     when_m (type \<noteq> DAY_OF_WEEK) (throw 1096);
     when_m (val < 1 \<or> val > 7) (throw 11120);
     let i = i + 1;
     nth \<leftarrow> lift (parse_nth 1105 s i);
     modify (\<lambda>st. st\<lparr>nthday_of_week := nth\<rparr>);
     set_add 1109 type val;
     return (jlen s)
   }"

text \<open>Cron.java:1114-1153: the @{text \<open>'-'\<close>} (range) case.\<close>
definition check_next_range :: "int \<Rightarrow> string \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int cron_m" where
  "check_next_range i s val type = do {
     let i = i + 1;
     c \<leftarrow> lift (char_at 1116 s i);
     v \<leftarrow> lift (parse_char_int 1117 c);
     let end = v;
     let i = i + 1;
     if i \<ge> jlen s then do { add_to_set val end 1 type; return i }
     else do {
       c \<leftarrow> lift (char_at 1124 s i);
       (end, i) \<leftarrow> (if is_digit c
                   then do { vs \<leftarrow> lift (get_value v s i); return (vs_value vs, vs_pos vs) }
                   else return (end, i));
       if i < jlen s \<and> s ! nat i = CHR ''/'' then do {
         let i = i + 1;
         c \<leftarrow> lift (char_at 1132 s i);
         v2 \<leftarrow> lift (parse_char_int 1133 c);
         let i = i + 1;
         if i \<ge> jlen s then do { add_to_set val end v2 type; return i }
         else do {
           c \<leftarrow> lift (char_at 1139 s i);
           if is_digit c then do {
             vs \<leftarrow> lift (get_value v2 s i);
             add_to_set val end (vs_value vs) type;
             return (vs_pos vs)
           } else do { add_to_set val end v2 type; return i }
         }
       } else do { add_to_set val end 1 type; return i }
     }
   }"

text \<open>Cron.java:1155-1175: the @{text \<open>'/'\<close>} (increment) case.\<close>
definition check_next_step :: "int \<Rightarrow> string \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int cron_m" where
  "check_next_step i s val type = do {
     let end = -1;
     let i = i + 1;
     c \<leftarrow> lift (char_at 1158 s i);
     v2 \<leftarrow> lift (parse_char_int 1159 c);
     let i = i + 1;
     if i \<ge> jlen s then do { add_to_set val end v2 type; return i }
     else do {
       c \<leftarrow> lift (char_at 1165 s i);
       if is_digit c then do {
         vs \<leftarrow> lift (get_value v2 s i);
         add_to_set val end (vs_value vs) type;
         return (vs_pos vs)
       } else throw 1173
     }
   }"

text \<open>Cron.java:1053-1180.\<close>
definition check_next :: "int \<Rightarrow> string \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int cron_m" where
  "check_next pos s val type =
    (if pos \<ge> jlen s then do { add_to_set val (-1) (-1) type; return pos }
     else do {
       c \<leftarrow> lift (char_at 1063 s pos);
       if c = CHR ''L'' then check_next_L pos val type
       else if c = CHR ''W'' then check_next_W pos val type
       else if c = CHR ''#'' then check_next_hash pos s val type
       else if c = CHR ''-'' then check_next_range pos s val type
       else if c = CHR ''/'' then check_next_step pos s val type
       else throw 1177
     })"

section \<open>storeExpressionVals (Cron.java:880-1051)\<close>

text \<open>Cron.java:944-945, common tail of the name branch. The position @{text \<open>i\<close>} is already past the name.\<close>
definition store_name_finish :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int cron_m" where
  "store_name_finish i sval eval type = do {
     let incr = (if eval \<noteq> -1 then 1 else 0);
     add_to_set sval eval incr type;
     return i
   }"

text \<open>Cron.java:889-945: an item starting with a letter (month and day-of-week names).\<close>
definition store_name :: "int \<Rightarrow> string \<Rightarrow> int \<Rightarrow> int cron_m" where
  "store_name i s type = do {
     sub \<leftarrow> lift (substring 889 s i (i + 3));
     let i = i + 3;
     if type = MONTH then do {
       let sval = get_month_number sub + 1;
       when_m (sval \<le> 0) (throw 895);
       (i, eval) \<leftarrow> (if jlen s > i then do {
           c \<leftarrow> lift (char_at 898 s i);
           if c = CHR ''-'' then do {
             let i = i + 1;
             sub \<leftarrow> lift (substring 901 s i (i + 3));
             let eval = get_month_number sub + 1;
             when_m (eval \<le> 0) (throw 904);
             return (i + 3, eval)
           } else return (i, -1)
         } else return (i, -1));
       store_name_finish i sval eval type
     } else if type = DAY_OF_WEEK then do {
       let sval = get_day_of_week_number sub;
       when_m (sval < 0) (throw 911);
       (i, eval) \<leftarrow> (if jlen s > i then do {
           c \<leftarrow> lift (char_at 914 s i);
           if c = CHR ''-'' then do {
             let i = i + 1;
             sub \<leftarrow> lift (substring 917 s i (i + 3));
             let eval = get_day_of_week_number sub;
             when_m (eval < 0) (throw 920);
             return (i + 3, eval)
           } else if c = CHR ''#'' then do {
             let i = i + 1;
             nth \<leftarrow> lift (parse_nth 930 s i);
             modify (\<lambda>st. st\<lparr>nthday_of_week := nth\<rparr>);
             return (jlen s, -1)
           } else if c = CHR ''L'' then do {
             modify (\<lambda>st. st\<lparr>lastday_of_week := True\<rparr>);
             return (i + 1, -1)
           } else return (i, -1)
         } else return (i, -1));
       store_name_finish i sval eval type
     } else throw 939
   }"

text \<open>Cron.java:948-965: the @{text \<open>'?'\<close>} case. The @{text \<open>last()\<close>} of an empty set throws
  @{text \<open>NoSuchElementException\<close>} (line 957).\<close>
definition store_question :: "int \<Rightarrow> string \<Rightarrow> int \<Rightarrow> int cron_m" where
  "store_question i s type = do {
     let i = i + 1;
     when_m (type \<noteq> DAY_OF_WEEK \<and> type \<noteq> DAY_OF_MONTH) (throw 954);
     st \<leftarrow> get_state;
     when_m (type = DAY_OF_WEEK \<and> \<not> lastday_of_month st)
       (if days_of_month st = {} then throw 957
        else when_m (Max (days_of_month st) = NO_SPEC_INT) (throw 959));
     add_to_set NO_SPEC_INT (-1) 0 type;
     return i
   }"

text \<open>Cron.java:967-1005: the @{text \<open>'*'\<close>} and @{text \<open>'/'\<close>} cases.\<close>
definition store_star :: "int \<Rightarrow> int \<Rightarrow> string \<Rightarrow> char \<Rightarrow> int \<Rightarrow> int cron_m" where
  "store_star explicit_increment i s c type = do {
     let incr = 0;
     if c = CHR ''*'' \<and> i + 1 \<ge> jlen s then do { add_to_set ALL_SPEC_INT (-1) incr type; return (i + 1) }
     else if c = CHR ''/'' \<and> (i + 1 \<ge> jlen s \<or> s ! nat (i + 1) = SPACE \<or> s ! nat (i + 1) = TAB)
     then throw 972
     else do {
       let i = (if c = CHR ''*'' then i + 1 else i);
       c \<leftarrow> lift (char_at 976 s i);
       (incr, i) \<leftarrow> (if c = CHR ''/'' then do {
           let i = i + 1;
           when_m (i \<ge> jlen s) (throw 980);
           let incr = explicit_increment;
           (if incr > 59 \<and> (type = SECOND \<or> type = MINUTE) then throw 990
            else if incr > 23 \<and> type = HOUR then throw 992
            else if incr > 31 \<and> type = DAY_OF_MONTH then throw 994
            else if incr > 7 \<and> type = DAY_OF_WEEK then throw 996
            else if incr > 12 \<and> type = MONTH then throw 998
            else return ());
           return (incr, jlen s)
         } else return (1, i));
       add_to_set ALL_SPEC_INT (-1) incr type;
       return i
     }
   }"

text \<open>Cron.java:1006-1030: the @{text \<open>'L'\<close>} case.\<close>
definition store_last :: "int \<Rightarrow> string \<Rightarrow> int \<Rightarrow> int cron_m" where
  "store_last i s type = do {
     when_m (type \<noteq> DAY_OF_MONTH \<and> type \<noteq> DAY_OF_WEEK) (throw 11027);
     let i = i + 1;
     when_m (type = DAY_OF_MONTH) (modify (\<lambda>st. st\<lparr>lastday_of_month := True\<rparr>));
     when_m (type = DAY_OF_WEEK) (add_to_set 7 7 0 type);
     if type = DAY_OF_MONTH \<and> jlen s > i then do {
       c \<leftarrow> lift (char_at 1015 s i);
       i \<leftarrow> (if c = CHR ''-'' then do {
           vs \<leftarrow> lift (get_value 0 s (i + 1));
           modify (\<lambda>st. st\<lparr>lastday_offset := vs_value vs\<rparr>);
           when_m (vs_value vs > 30) (throw 1019);
           return (vs_pos vs)
         } else return i);
       if jlen s > i then do {
         c \<leftarrow> lift (char_at 1023 s i);
         if c = CHR ''W'' then do { modify (\<lambda>st. st\<lparr>nearest_weekday := True\<rparr>); return (i + 1) }
         else return i
       } else return i
     } else return i
   }"

text \<open>Cron.java:1031-1045: an item starting with a digit.\<close>
definition store_digit :: "int \<Rightarrow> string \<Rightarrow> char \<Rightarrow> int \<Rightarrow> int cron_m" where
  "store_digit i s c type = do {
     val \<leftarrow> lift (parse_char_int 1032 c);
     let i = i + 1;
     if i \<ge> jlen s then do { add_to_set val (-1) (-1) type; return i }
     else do {
       c \<leftarrow> lift (char_at 1037 s i);
       (val, i) \<leftarrow> (if is_digit c
                   then do { vs \<leftarrow> lift (get_value val s i); return (vs_value vs, vs_pos vs) }
                   else return (val, i));
       check_next i s val type
     }
   }"

text \<open>Cron.java:880-1051. The returned position is ignored by the caller (Cron.java:837).\<close>
definition store_expression_vals :: "int \<Rightarrow> string \<Rightarrow> int \<Rightarrow> int cron_m" where
  "store_expression_vals pos s type = do {
     let slash = index_of_from s (CHR ''/'') pos;
     explicit_increment \<leftarrow> (if slash \<ge> 0 then do {
         explicit_increment \<leftarrow> lift (get_numeric_value s (slash + 1));
         when_m (explicit_increment \<le> 0) (throw 10899);
         return explicit_increment
       } else return 0);
     let i = skip_white_space pos s;
     if i \<ge> jlen s then return i
     else do {
       c \<leftarrow> lift (char_at 887 s i);
       if 65 \<le> (of_char c :: nat) \<and> (of_char c :: nat) \<le> 90 \<and> s \<noteq> ''L'' \<and> s \<noteq> ''LW'' \<and> \<not> matches_last_day_offset s
       then store_name i s type
       else if c = CHR ''?'' then store_question i s type
       else if c = CHR ''*'' \<or> c = CHR ''/'' then store_star explicit_increment i s c type
       else if c = CHR ''L'' then store_last i s type
       else if is_digit c then store_digit i s c type
       else throw 1047
     }
   }"

section \<open>buildExpression and the constructor (Cron.java:259-268, 782-878)\<close>

text \<open>@{text \<open>StringTokenizer(str, delims)\<close>} with @{text \<open>returnDelims = false\<close>}: the maximal runs of
  non-delimiter characters. @{text \<open>cur\<close>} is the reversed token being accumulated.\<close>
fun tokenize_aux :: "(char \<Rightarrow> bool) \<Rightarrow> string \<Rightarrow> string \<Rightarrow> string list" where
  "tokenize_aux is_delim cur [] = (if cur = [] then [] else [rev cur])"
| "tokenize_aux is_delim cur (c # cs) =
    (if is_delim c
     then (if cur = [] then tokenize_aux is_delim [] cs else rev cur # tokenize_aux is_delim [] cs)
     else tokenize_aux is_delim (c # cur) cs)"

definition tokenize :: "(char \<Rightarrow> bool) \<Rightarrow> string \<Rightarrow> string list" where
  "tokenize is_delim s = tokenize_aux is_delim [] s"

text \<open>@{text \<open>String.trim()\<close>}: removes leading and trailing characters with code point at most 32.\<close>
definition java_trim :: "string \<Rightarrow> string" where
  "java_trim s =
    (let is_space = (\<lambda>c. (of_char c :: nat) \<le> 32)
     in rev (dropWhile is_space (rev (dropWhile is_space s))))"

text \<open>@{text \<open>expression.toUpperCase(Locale.ROOT)\<close>}, restricted to ASCII letters (Cron.java:262).\<close>
definition to_upper_case :: "string \<Rightarrow> string" where
  "to_upper_case s =
    map (\<lambda>c. if 97 \<le> (of_char c :: nat) \<and> (of_char c :: nat) \<le> 122 then char_of ((of_char c :: nat) - 32) else c) s"

text \<open>Cron.java:834-841 (@{text \<open>expr.split(",", -1)\<close>}, which keeps empty pieces, so a trailing delimiter
  gives a trailing empty piece.)\<close>
fun split_all :: "char \<Rightarrow> string \<Rightarrow> string \<Rightarrow> string list" where
  "split_all delim cur [] = [rev cur]"
| "split_all delim cur (c # cs) =
    (if c = delim then rev cur # split_all delim [] cs else split_all delim (c # cur) cs)"

text \<open>Cron.java:845-859: the inner loop over the comma separated values (@{text \<open>expr.split(",", -1)\<close>} keeps
  empty pieces); @{text \<open>count\<close>} is @{text \<open>values.length\<close>}.\<close>
fun store_values :: "nat \<Rightarrow> string list \<Rightarrow> int \<Rightarrow> unit cron_m" where
  "store_values count [] expr_on = return ()"
| "store_values count (v # vs) expr_on = do {
     when_m (v = []) (throw 10849);
     when_m (v = ''*'' \<and> count > 1) (throw 10852);
     end \<leftarrow> store_expression_vals 0 v expr_on;
     when_m (end \<noteq> jlen v) (throw 10856);
     store_values count vs expr_on
   }"

text \<open>Cron.java:831-853: the outer loop over the white-space separated fields. Returns the final
  value of @{text \<open>exprOn\<close>}. Throws at 850 (a numbering of commit 3a1b23b8) if a field remains after the year.\<close>
fun build_fields :: "string list \<Rightarrow> int \<Rightarrow> int cron_m" where
  "build_fields [] expr_on = return expr_on"
| "build_fields (token # tokens) expr_on =
    (if expr_on > YEAR then throw 10864
     else do {
       let expr = java_trim token;
       when_m (expr_on = DAY_OF_MONTH \<and> index_of expr (CHR ''L'') \<noteq> -1 \<and> jlen expr > 1 \<and> contains_char expr (CHR '','')) (throw 836);
       when_m (expr_on = DAY_OF_MONTH \<and> contains_char expr (CHR ''W'') \<and> contains_char expr (CHR '','')) (throw 10833);
       when_m (expr_on = DAY_OF_WEEK \<and> index_of expr (CHR ''L'') \<noteq> -1 \<and> jlen expr > 1 \<and> contains_char expr (CHR '','')) (throw 840);
       when_m (expr_on = DAY_OF_WEEK \<and> contains_char expr (CHR ''#'') \<and> contains_char expr (CHR '','')) (throw 10840);
       when_m ((expr_on = DAY_OF_MONTH \<or> expr_on = DAY_OF_WEEK) \<and> contains_char expr (CHR ''?'') \<and> contains_char expr (CHR '','')) (throw 10843);
       store_values (length (split_all (CHR '','') [] expr)) (split_all (CHR '','') [] expr) expr_on;
       build_fields tokens (expr_on + 1)
     })"

text \<open>Cron.java:801-878. All exceptions are caught and rethrown at line 876; the model keeps the line
  of the original exception.\<close>
definition build_expression :: "string \<Rightarrow> unit cron_m" where
  "build_expression expression = do {
     expr_on \<leftarrow> build_fields (tokenize (\<lambda>c. c = SPACE \<or> c = TAB) expression) SECOND;
     when_m (expr_on \<le> DAY_OF_WEEK) (throw 856);
     when_m (expr_on \<le> YEAR) (do { store_expression_vals 0 ''*'' YEAR; return () });
     st \<leftarrow> get_state;
     let day_of_m_spec = (NO_SPEC_INT \<notin> days_of_month st);
     let day_of_w_spec = (NO_SPEC_INT \<notin> days_of_week st);
     when_m (\<not> day_of_m_spec \<or> day_of_w_spec)
       (when_m (\<not> day_of_w_spec \<or> day_of_m_spec) (throw 872))
   }"

text \<open>The constructor @{text \<open>Cron(String, ZoneId)\<close>} (Cron.java:259-268), without the time zone: the
  parsed state, or the exception thrown. @{text \<open>Ok\<close>} means the expression is accepted.\<close>
definition parse_cron :: "string \<Rightarrow> cron_state outcome" where
  "parse_cron expression =
    (if \<exists>c \<in> set expression. 127 < (of_char c :: nat) then Thrown 10264
     else case build_expression (to_upper_case expression) initial_state of
       Ok (_, st) \<Rightarrow> Ok st
     | Thrown line \<Rightarrow> Thrown line
     | Diverges \<Rightarrow> Diverges)"

text \<open>@{text \<open>Cron.isValid\<close>} (Cron.java:782-789).\<close>
definition is_valid :: "string \<Rightarrow> bool" where
  "is_valid expression = (case parse_cron expression of Ok _ \<Rightarrow> True | _ \<Rightarrow> False)"

section \<open>Properties of the fill loop (Cron.java:1330-1345)\<close>

text \<open>Every value the loop stores is @{term fill_value} of an @{text \<open>i\<close>} satisfying the loop condition.\<close>
lemma fill_loop_elements:
  assumes "fill_loop type wrap_max start_at stop_at incr acc = Some acc'"
  shows "acc' \<subseteq> acc \<union> {fill_value type wrap_max i |i. i \<le> stop_at}"
proof -
  obtain i_end where loop:
    "while_option (\<lambda>(i, _). i \<le> stop_at)
       (\<lambda>(i, acc). (i + incr, insert (fill_value type wrap_max i) acc)) (start_at, acc)
     = Some (i_end, acc')"
    using assms unfolding fill_loop_def by (auto simp: map_option_eq_Some)
  show ?thesis
    using while_option_rule[OF _ loop, where P = "\<lambda>(_, stored). stored \<subseteq> acc \<union> {fill_value type wrap_max i |i. i \<le> stop_at}"]
    by fastforce
qed

text \<open>With a positive increment, the stored values also respect the lower bound. (Before commit
  d75be514 this needed a no-32-bit-overflow assumption, and failed for e.g. @{text \<open>1/2147483647\<close>}.)\<close>
lemma fill_loop_elements_bounded:
  assumes "fill_loop type wrap_max start_at stop_at incr acc = Some acc'" and "0 < incr"
  shows "acc' \<subseteq> acc \<union> {fill_value type wrap_max i |i. start_at \<le> i \<and> i \<le> stop_at}"
proof -
  obtain i_end where loop:
    "while_option (\<lambda>(i, _). i \<le> stop_at)
       (\<lambda>(i, acc). (i + incr, insert (fill_value type wrap_max i) acc)) (start_at, acc)
     = Some (i_end, acc')"
    using assms(1) unfolding fill_loop_def by (auto simp: map_option_eq_Some)
  show ?thesis
    using while_option_rule[OF _ loop,
      where P = "\<lambda>(i, stored). start_at \<le> i \<and> stored \<subseteq> acc \<union> {fill_value type wrap_max j |j. start_at \<le> j \<and> j \<le> stop_at}"]
    using assms(2) by (fastforce simp: split_def)
qed

(* END_OF_THEORY *)

end

global_interpretation cron_env 2076
  defines parse_cron' = parse_cron
  by unfold_locales simp_all

section \<open>A UTC instance for testing\<close>

definition utc_to_ldt :: "int \<Rightarrow> ldt" where
  "utc_to_ldt ms =
    ldt_plus_seconds (ms div 1000)
      \<lparr>ldt_year = 1970, ldt_month = 1, ldt_day = 1, ldt_hour = 0, ldt_minute = 0, ldt_second = 0,
       ldt_milli = ms mod 1000\<rparr>"

definition utc_from_ldt :: "ldt \<Rightarrow> int" where
  "utc_from_ldt l =
    ((epoch_day l * 24 + ldt_hour l) * 60 + ldt_minute l) * 60000 + ldt_second l * 1000 + ldt_milli l"

section \<open>Examples (executed model, evaluating from 1970-01-01T00:00:00.000 in UTC)\<close>

definition example_next_from :: "string \<Rightarrow> int \<Rightarrow> int outcome" where
  "example_next_from s time =
    (case parse_cron' s of
       Ok c \<Rightarrow> get_next_valid_time_after 2076
         \<lparr>ldt_year = 2020, ldt_month = 1, ldt_day = 1, ldt_hour = 0, ldt_minute = 0, ldt_second = 0, ldt_milli = 0\<rparr>
         utc_to_ldt utc_from_ldt c time
     | Thrown n \<Rightarrow> Thrown n
     | Diverges \<Rightarrow> Diverges)"

definition example_next :: "string \<Rightarrow> int outcome" where
  "example_next s = example_next_from s 0"

lemma "example_next ''0 0 0 1 * ?'' = Ok 2678400000" by eval
lemma "example_next ''0 0 9 ? * MON'' = Ok 378000000" by eval
lemma "example_next ''0 0 0 L * ?'' = Ok 2592000000" by eval
lemma "example_next ''0 0 0 ? * 6L'' = Ok 2505600000" by eval
lemma "example_next ''0 0 0 ? * 6#2'' = Ok 691200000" by eval
lemma "example_next ''0 0 0 29 2 ?'' = Ok 68169600000" by eval

text \<open>Since commit d75be514 the standalone @{text \<open>W\<close>} branch compares with @{text \<open>firstValidTime\<close>} instead of
  @{text \<open>now\<close>}, so @{text \<open>15W\<close>} finds 1970-01-15 (a Thursday), i.e. 1209600000 ms.\<close>
lemma "example_next ''0 0 0 15W * ?'' = Ok 1209600000" by eval

section \<open>Properties of the TreeSet helpers\<close>

text \<open>@{term tail_first} is the "least element not below @{text \<open>x\<close>}" that
  @{text \<open>set.tailSet(x)\<close>} followed by @{text \<open>first()\<close>} computes.\<close>
lemma tail_first_Some:
  assumes "finite s" and "tail_first s x = Some v"
  shows "v \<in> s" and "x \<le> v" and "\<forall>w \<in> s. x \<le> w \<longrightarrow> v \<le> w"
proof -
  let ?above = "{v \<in> s. x \<le> v}"
  have nonempty: "?above \<noteq> {}" and v_def: "v = Min ?above"
    using assms(2) unfolding tail_first_def by (auto split: if_splits)
  have fin: "finite ?above" using assms(1) by simp
  show "v \<in> s" "x \<le> v"
    using Min_in[OF fin nonempty] v_def by auto
  show "\<forall>w \<in> s. x \<le> w \<longrightarrow> v \<le> w"
    using Min_le[OF fin] v_def by auto
qed

lemma tail_first_None:
  assumes "tail_first s x = None"
  shows "\<forall>v \<in> s. v < x"
  using assms unfolding tail_first_def by (auto simp: not_le split: if_splits)

section \<open>Counterexamples: inputs the parser accepts although they are not well-formed\<close>

definition accepts :: "string \<Rightarrow> bool" where
  "accepts s = (case parse_cron' s of Ok _ \<Rightarrow> True | _ \<Rightarrow> False)"

text \<open>Since commit d75be514 trailing characters after a value are rejected (Cron.java:1168).\<close>
lemma "\<not> accepts ''5abc 0 0 * * ?''" unfolding accepts_def by eval

text \<open>and the step @{text \<open>i += incr\<close>} no longer overflows, so no negative second is stored.\<close>
lemma "(case parse_cron' ''1/2147483647 0 0 * * ?'' of Ok c \<Rightarrow> seconds c = {1} | _ \<Rightarrow> False)"
  by eval

text \<open>Differentially tested against the real Java: these results were produced by compiling
  @{text \<open>Cron.java\<close>} at commit d75be514.\<close>
lemma "example_next ''0 0 0 1W * ?'' = Ok 2764800000" by eval
lemma "example_next ''0 0 0 31W * ?'' = Ok 2505600000" by eval
lemma "example_next ''0 0 12 15W 2 ?'' = Ok 4017600000" by eval
lemma "example_next ''0 0 0 30W 2 ?'' = Ok (- 1)" by eval

text \<open>Commits e618003e, 3d66062c, 3a1b23b8 and 6e601c54 reject a field after the year, a non-positive
  explicit increment and empty list entries (including a field of only commas); these agree with the
  Java. Reversed ranges are accepted and wrap round, as intended.\<close>
lemma "\<not> accepts '', * * * * ?''" and "\<not> accepts ''0 0 0 * * ? 2030 extra junk''"
  and "\<not> accepts ''*/-5 0 0 * * ?''" and "\<not> accepts ''5/-2 0 0 * * ?''"
  and "\<not> accepts ''5-30/0 0 0 * * ?''" and "\<not> accepts ''5,,10 0 0 * * ?''"
  and "\<not> accepts ''5, 0 0 * * ?''"
  unfolding accepts_def by eval+
text \<open>Since b55d1c01db3f the markers are @{term ALL_SPEC_INT} = -2 and @{term NO_SPEC_INT} = -3, which no
  digit string can produce, so the earlier collisions (@{text \<open>99-200\<close>}, @{text \<open>99\<close>} meaning @{text \<open>*\<close>},
  @{text \<open>98\<close>} meaning @{text \<open>?\<close>}) are gone.\<close>
lemma "\<not> accepts ''99-200 0 0 * * ?''" and "\<not> accepts ''0 0 0 1 99-40 ?''"
  and "\<not> accepts ''99 0 0 * * ?''" and "\<not> accepts ''0 0 0 98 * *''" and "\<not> accepts ''0 0 0 * * 98''"
  unfolding accepts_def by eval+

lemma "example_next ''5-3 0 0 * * ?'' = Ok 1000"
  and "example_next ''1-5/2,10 0 0 * * ?'' = Ok 1000" and "example_next ''0/15 0 0 * * ?'' = Ok 15000"
  by eval+

text \<open>Years before 1970 do match, for input times before 1970 (checked against the Java):
  1969-01-01 is -31536000000 ms.\<close>
lemma "example_next_from ''0 0 0 1 1 ? 1969'' (- 100000000000) = Ok (- 31536000000)" by eval
lemma "example_next_from ''0 0 0 * * ? 1960'' (- 2000000000000) = Ok (- 315619200000)" by eval
lemma "example_next_from ''0 0 0 1 1 ? 1969'' 0 = Ok (- 1)" by eval

lemma differential_check: "filter (\<lambda>(s, r). (case example_next s of Ok n \<Rightarrow> Some n | _ \<Rightarrow> None) \<noteq> r) [
  (''0 0 0 ? * MONX'', None),
  (''5-10-15 0 0 * * ?'', None),
  (''0 0 0 15W/2 * ?'', None),
  (''0 0 0 1-5W * ?'', None),
  (''/5 0 0 * * ?'', Some 5000),
  (''0 0 0 L-0 * ?'', Some 2592000000),
  (''0 0 0 L-W * ?'', None),
  (''0 0 0 LW * ?'', Some 2505600000),
  (''0 0 0 L-3W * ?'', Some 2332800000),
  (''0 0 0 15W,10 * ?'', None),
  (''0 0 0 ? * 2#3'', Some 1555200000),
  (''0 0 0 ? * MON#3'', Some 1555200000),
  (''0 0 0 ? * 2#3,4'', None),
  (''0 0 0 ? * MON#3,TUE'', None),
  (''0 0 0 ? * MON#x'', None),
  (''0 0 0 ? * 8#3'', None),
  (''0 0 0 ? * 0#3'', None),
  (''0 0 0 ? * 6L'', Some 2505600000),
  (''0 0 0 ? * FRIL'', Some 2505600000),
  (''0 0 0 ? * MON-FRI'', Some 86400000),
  (''0 0 0 ? * MON-FRIX'', None),
  (''0 0 0 ? JAN-MAR *'', Some 86400000),
  (''0 0 0 ? JAN-MARX *'', None),
  (''0 0 0 ? JANX *'', None),
  (''0 0 0 ? JAN,MAR *'', Some 86400000),
  (''0 0 0 ?,5 * *'', None),
  (''0 0 0 * * ?,5'', None),
  (''0 0 0 * * ?'', Some 86400000),
  (''0 0 0 * * ?X'', None),
  (''0 0 0 ?X * *'', None),
  (''*,5 0 0 * * ?'', None),
  (''5,* 0 0 * * ?'', None),
  (''* 0 0 * * ?'', Some 1000),
  (''*/5 0 0 * * ?'', Some 5000),
  (''*/5x 0 0 * * ?'', None),
  (''*x 0 0 * * ?'', None),
  (''5/10 0 0 * * ?'', Some 5000),
  (''5/10x 0 0 * * ?'', None),
  (''5/2/3 0 0 * * ?'', None),
  (''1-30/10 0 0 * * ?'', Some 1000),
  (''1-30/10x 0 0 * * ?'', None),
  (''1-30x 0 0 * * ?'', None),
  (''10-20 0 0 * * ?'', Some 10000),
  (''10-2 0 0 * * ?'', Some 1000),
  (''5x 0 0 * * ?'', None),
  (''50 0 0 * * ?'', Some 50000),
  (''0 0 0 L * ?'', Some 2592000000),
  (''0 0 0 L,5 * ?'', None),
  (''0 0 0 ? * L'', Some 172800000),
  (''0 0 0 ? * 7L'', Some 2592000000),
  (''0 0 0 ? * 7L,2'', None),
  (''0 0 0 0W * ?'', None),
  (''0 0 0 32W * ?'', None),
  (''0 0 0 ? 5W *'', None),
  (''0 0 0 5L * ?'', None),
  (''0 0 0 * 5L ?'', None),
  (''0 0 5L * * ?'', None),
  (''5L 0 0 * * ?'', None),
  (''0 0 0 ? * 0W'', None),
  (''0 0 0 ? 5# *'', None),
  (''0 0 0 * * ? 2030-2031'', Some 1893456000000),
  (''0 0 0 * * ? 2030x'', None),
  (''0 0 0 * * ? *'', Some 86400000),
  (''0 0 0 * * ? L'', None),
  (''0 0 0 L * ? *'', Some 2592000000),
  (''?? 0 0 * * ?'', None),
  (''0 0 0 ? * ? 5'', None),
  (''0 0 0 ? * MON/2'', None),
  (''0 0 0 ? * MON/2x'', None),
  (''0 0 0 * 3 ? '', Some 5097600000),
  ('' 0 0 0 * * ?'', Some 86400000),
  (''0 0 0 */5 3/2 ?'', Some 5097600000),
  (''0 0 0 ? 1-5/2 *'', Some 86400000),
  (''0 0 0 ? 1-5/2x *'', None),
  (''0 0 0 1/ * ?'', None),
  (''0 0 0 1/x * ?'', None),
  (''0 0 0 */ * ?'', None),
  (''0 0 0 ? * 1#'', None),
  (''0 0 0 ? * 1#6'', None),
  (''0 0 0 ? * 1#5'', Some 7516800000),
  (''0 0 0 ? * #5'', None)] = []" by eval

text \<open>Differential test against the real Java at commit bd8a34e2: for each expression, the model's next
  time after 1970-01-01T00:00:00Z is @{term None} exactly when the Java constructor throws, and
  otherwise equals the Java result. The table was produced by running the compiled
  @{text \<open>Cron.java\<close>}; it covers trailing characters, @{text \<open>*\<close>}, @{text \<open>?\<close>}, @{text \<open>W\<close>}, @{text \<open>L\<close>},
  @{text \<open>#\<close>}, names, ranges and steps.\<close>
(* AFTER_LOCALE *)

end
