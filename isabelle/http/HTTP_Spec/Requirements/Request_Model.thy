theory Request_Model
  imports RFC9112
begin

section \<open>A decomposed HTTP/1.1 request\<close>

text \<open>
  The grammar of theory @{text RFC9112} says which octet strings are requests; the prose requirements (theory @{text Predicates}) talk about the
  parts of a request: its method, its request-target, its version and its field lines. This theory gives the decomposition and relates it to the grammar.

  The decomposition is a relation between a string of octets and a record, derived from @{term HTTP_message_request} rule by rule, not an independent parser.
  Only strings of the language have a decomposition (@{text parses_request_sound}) and every string of the language has one (@{text parses_request_complete}).
  Uniqueness of the decomposition is proved in Request_Unique (@{text parses_request_unique}).
\<close>

subsection \<open>Octets used by the grammar\<close>

abbreviation sp_octet :: octet where \<open>sp_octet \<equiv> CHR 0x20\<close>
abbreviation htab_octet :: octet where \<open>htab_octet \<equiv> CHR 0x09\<close>
abbreviation cr_octet :: octet where \<open>cr_octet \<equiv> CHR 0x0D\<close>
abbreviation lf_octet :: octet where \<open>lf_octet \<equiv> CHR 0x0A\<close>
abbreviation vt_octet :: octet where \<open>vt_octet \<equiv> CHR 0x0B\<close>
abbreviation ff_octet :: octet where \<open>ff_octet \<equiv> CHR 0x0C\<close>
abbreviation nul_octet :: octet where \<open>nul_octet \<equiv> CHR 0x00\<close>
abbreviation colon_octet :: octet where \<open>colon_octet \<equiv> CHR 0x3A\<close>

definition ows_octet :: \<open>octet \<Rightarrow> bool\<close> where
  \<open>ows_octet c \<longleftrightarrow> c = sp_octet \<or> c = htab_octet\<close>

subsection \<open>The record\<close>

text \<open>
  @{text req_method}: the @{verbatim \<open>method\<close>} token; @{text req_target}: the @{verbatim \<open>request-target\<close>}; @{text req_version}: the @{verbatim \<open>HTTP-version\<close>};
  @{text req_fields}: the field lines in order, as (field-name, field-value) with the optional whitespace around the value (@{verbatim \<open>OWS\<close>}) removed, as RFC 9112 \<section>5.1 says
  (``a field line value [...] excludes leading and trailing whitespace'') and the field-name with its case as received; @{text req_body}: all octets after the empty line
  (the grammar's @{verbatim \<open>message-body = *OCTET\<close>}; how many of them belong to this request is a framing matter, RFC 9112 \<section>6.3).
\<close>

record http_request =
  req_method :: \<open>octet list\<close>
  req_target :: \<open>octet list\<close>
  req_version :: \<open>octet list\<close>
  req_fields :: \<open>(octet list \<times> octet list) list\<close>
  req_body :: \<open>octet list\<close>

subsection \<open>Relation to the grammar\<close>

text \<open>
  RFC 9112 \<section>5 Field Syntax

  @{verbatim \<open>field-line   = field-name ":" OWS field-value OWS\<close>}

  A field line @{text line} decomposes into @{text \<open>(name, value)\<close>} iff it is @{text \<open>name @ ":" @ ows1 @ value @ ows2\<close>} for the parts of the rule.
  @{term field_value} neither starts nor ends with whitespace, so the whitespace belongs to @{verbatim \<open>OWS\<close>} (up to the case of an empty value, where it makes no difference).
\<close>

definition parses_field_line :: \<open>octet list \<Rightarrow> octet list \<times> octet list \<Rightarrow> bool\<close> where
  \<open>parses_field_line line name_value \<longleftrightarrow>
    (\<exists>ows1 ows2.
      fst name_value \<in> lang field_name \<and> ows1 \<in> lang OWS \<and> snd name_value \<in> lang field_value \<and> ows2 \<in> lang OWS \<and>
      line = fst name_value @ [colon_octet] @ ows1 @ snd name_value @ ows2)\<close>

text \<open>
  RFC 9112 \<section>2.1 (requests only, see @{term HTTP_message_request})

  @{verbatim \<open>request-line CRLF *( field-line CRLF ) CRLF [ message-body ]\<close>}
  @{verbatim \<open>request-line = method SP request-target SP HTTP-version\<close>}
\<close>

definition parses_request :: \<open>octet list \<Rightarrow> http_request \<Rightarrow> bool\<close> where
  \<open>parses_request raw req \<longleftrightarrow>
    (\<exists>lines.
      req_method req \<in> lang method \<and> req_target req \<in> lang request_target \<and> req_version req \<in> lang HTTP_version \<and>
      list_all2 parses_field_line lines (req_fields req) \<and>
      raw = req_method req @ [sp_octet] @ req_target req @ [sp_octet] @ req_version req @ crlf_octets @
            concat (map (\<lambda>line. line @ crlf_octets) lines) @ crlf_octets @ req_body req)\<close>

lemma lang_SP_single: \<open>[sp_octet] \<in> lang SP\<close>
  by (simp add: SP_def lang_Octet)

lemma lang_colon_single: \<open>lang (ci '':'') = {[colon_octet]}\<close>
  by (auto simp: ci_octet_def lang_Octet octet_code_def)

lemma lang_OCTET_single: \<open>[c] \<in> lang OCTET\<close>
proof -
  have \<open>octet_code c < 256\<close> unfolding octet_code_def by (rule nat_of_char_less_256)
  then show ?thesis by (simp add: OCTET_def)
qed

lemma lang_message_body_all: \<open>body \<in> lang message_body\<close>
proof (induction body)
  case Nil
  show ?case by (simp add: message_body_def lang_Star_Nil)
next
  case (Cons c cs)
  from lang_Star_Cons[OF lang_OCTET_single Cons[unfolded message_body_def]]
  show ?case by (simp add: message_body_def)
qed

lemma lang_Opt_message_body: \<open>body \<in> lang (Opt message_body)\<close>
  by (rule lang_Opt_I[OF lang_message_body_all])

lemma lang_Star_concat:
  assumes \<open>list_all (\<lambda>w. w \<in> lang a) ws\<close>
  shows \<open>concat ws \<in> lang (Star a)\<close>
  using assms by (induction ws) (auto intro: lang_Star_Nil lang_Star_Cons)

lemma lang_colon_octet: \<open>[colon_octet] \<in> lang (ci_octet colon_octet)\<close>
  by (auto simp: ci_octet_def lang_Octet octet_code_def)

lemma field_line_I:
  \<open>n \<in> lang field_name \<Longrightarrow> o1 \<in> lang OWS \<Longrightarrow> v \<in> lang field_value \<Longrightarrow> o2 \<in> lang OWS \<Longrightarrow>
    n @ [colon_octet] @ o1 @ v @ o2 \<in> lang field_line\<close>
  unfolding field_line_def
  by (rule lang_Seq5_I[OF _ _ _ _ _]) (simp_all add: lang_colon_octet)

theorem parses_request_sound:
  assumes \<open>parses_request raw req\<close>
  shows \<open>raw \<in> lang HTTP_message_request\<close>
proof -
  from assms obtain lines where
    m: \<open>req_method req \<in> lang method\<close> \<open>req_target req \<in> lang request_target\<close>
       \<open>req_version req \<in> lang HTTP_version\<close> and
    l: \<open>list_all2 parses_field_line lines (req_fields req)\<close> and
    r: \<open>raw = req_method req @ [sp_octet] @ req_target req @ [sp_octet] @ req_version req @ crlf_octets @
            concat (map (\<lambda>line. line @ crlf_octets) lines) @ crlf_octets @ req_body req\<close>
    unfolding parses_request_def by blast
  have crlf: \<open>crlf_octets \<in> lang CRLF\<close> by (simp add: lang_CRLF)
  have \<open>list_all (\<lambda>line. line \<in> lang field_line) lines\<close>
    using l
  proof (induction rule: list_all2_induct)
    case Nil then show ?case by simp
  next
    case (Cons x xs y ys)
    then show ?case
      unfolding parses_field_line_def using field_line_I by auto
  qed
  then have \<open>list_all (\<lambda>w. w \<in> lang (field_line \<odot> CRLF)) (map (\<lambda>line. line @ crlf_octets) lines)\<close>
    using crlf by (auto simp: list_all_iff intro: lang_Seq_eq[OF refl])
  from lang_Star_concat[OF this] have fl: \<open>concat (map (\<lambda>line. line @ crlf_octets) lines) \<in> lang (Star (field_line \<odot> CRLF))\<close> .
  have rl: \<open>req_method req @ [sp_octet] @ req_target req @ [sp_octet] @ req_version req \<in> lang request_line\<close>
    unfolding request_line_def using lang_Seq5_I[OF m(1) lang_SP_single m(2) lang_SP_single m(3)] .
  show ?thesis
    unfolding HTTP_message_request_def r
    using lang_Seq5_I[OF rl crlf fl crlf lang_Opt_message_body] by simp
qed

lemma field_line_E:
  assumes \<open>line \<in> lang field_line\<close>
  shows \<open>\<exists>nv. parses_field_line line nv\<close>
  using assms
  unfolding field_line_def parses_field_line_def
  by (auto simp: ci_octet_def lang_Octet octet_code_def)

lemma lines_decompose:
  assumes \<open>set ws \<subseteq> lang (field_line \<odot> CRLF)\<close>
  shows \<open>\<exists>lines fields. concat ws = concat (map (\<lambda>line. line @ crlf_octets) lines) \<and> list_all2 parses_field_line lines fields\<close>
  using assms
proof (induction ws)
  case Nil then show ?case by (auto intro: exI[of _ \<open>[]\<close>])
next
  case (Cons w ws)
  then obtain lines fields where ih: \<open>concat ws = concat (map (\<lambda>line. line @ crlf_octets) lines)\<close> \<open>list_all2 parses_field_line lines fields\<close>
    by auto
  from Cons.prems obtain line where \<open>w = line @ crlf_octets\<close> \<open>line \<in> lang field_line\<close>
    by (auto simp: lang_CRLF)
  with field_line_E obtain nv where \<open>w = line @ crlf_octets\<close> \<open>parses_field_line line nv\<close> by blast
  with ih show ?case
    by (auto intro!: exI[of _ \<open>line # lines\<close>] exI[of _ \<open>nv # fields\<close>])
qed

theorem parses_request_complete:
  assumes \<open>raw \<in> lang HTTP_message_request\<close>
  shows \<open>\<exists>req. parses_request raw req\<close>
proof -
  from assms obtain rl c1 fl c2 body where
    raw: \<open>raw = rl @ c1 @ fl @ c2 @ body\<close> and rl: \<open>rl \<in> lang request_line\<close> and
    c1: \<open>c1 \<in> lang CRLF\<close> and fl: \<open>fl \<in> lang (Star (field_line \<odot> CRLF))\<close> and c2: \<open>c2 \<in> lang CRLF\<close>
    unfolding HTTP_message_request_def by auto
  from rl obtain m t v where
    rl': \<open>rl = m @ [sp_octet] @ t @ [sp_octet] @ v\<close> \<open>m \<in> lang method\<close> \<open>t \<in> lang request_target\<close> \<open>v \<in> lang HTTP_version\<close>
    unfolding request_line_def by (auto simp: SP_def lang_Octet)
  from fl obtain ws where ws: \<open>fl = concat ws\<close> \<open>set ws \<subseteq> lang (field_line \<odot> CRLF)\<close>
    by (auto simp: Star_def)
  from lines_decompose[OF ws(2)] obtain lines fields where
    \<open>concat ws = concat (map (\<lambda>line. line @ crlf_octets) lines)\<close> \<open>list_all2 parses_field_line lines fields\<close> by blast
  then show ?thesis
    unfolding parses_request_def raw rl' ws(1) using c1 c2 rl'
    by (auto simp: lang_CRLF intro!: exI[of _ \<open>\<lparr>req_method = m, req_target = t, req_version = v, req_fields = fields, req_body = body\<rparr>\<close>])
qed

section \<open>Leniency options and normalisation\<close>

text \<open>
  RFC 9112 allows a recipient some departures from the grammar (the ``robustness exceptions'' of \<section>2.2, \<section>3, \<section>5.2; docs/REQUIREMENTS.md rows with disposition LENIENCY). Each is a flag
  of @{text leniency}; all are off by default. @{text normalise} rewrites a raw message according to the enabled flags so that the result can be
  tested against the unmodified grammar; @{text head_lines} splits the header section into lines before any repair, which is what the lexical predicates of theory
  @{text Predicates} look at.
\<close>

record leniency =
  bare_LF_terminator :: bool
  skip_leading_CRLF :: bool
  bare_CR_to_SP :: bool
  NUL_to_SP :: bool
  ignore_ws_lines_after_start_line :: bool
  lenient_request_line_ws :: bool
  obs_fold_to_SP :: bool

definition no_leniency :: leniency where
  \<open>no_leniency = \<lparr>bare_LF_terminator = False, skip_leading_CRLF = False, bare_CR_to_SP = False, NUL_to_SP = False,
    ignore_ws_lines_after_start_line = False, lenient_request_line_ws = False, obs_fold_to_SP = False\<rparr>\<close>

fun strip_leading :: \<open>bool \<Rightarrow> octet list \<Rightarrow> octet list\<close> where
  \<open>strip_leading lf [] = []\<close>
| \<open>strip_leading lf (c # r) =
    (if lf \<and> c = lf_octet then strip_leading lf r
     else if c = cr_octet then (case r of d # r' \<Rightarrow> if d = lf_octet then strip_leading lf r' else c # r | [] \<Rightarrow> [c])
     else c # r)\<close>

text \<open>
  @{text \<open>take_line lf acc w\<close>} splits off the first line of @{text w} (@{text acc} is the reversed prefix read so far): up to the first CRLF or, if @{text lf}, the first bare LF.
\<close>

primrec take_line :: \<open>bool \<Rightarrow> octet list \<Rightarrow> octet list \<Rightarrow> (octet list \<times> octet list) option\<close> where
  \<open>take_line lf acc [] = None\<close>
| \<open>take_line lf acc (c # r) =
    (if c = lf_octet
     then (if acc \<noteq> [] \<and> hd acc = cr_octet then Some (rev (tl acc), r)
           else if lf then Some (rev acc, r) else take_line lf (c # acc) r)
     else take_line lf (c # acc) r)\<close>

primrec split_head_n :: \<open>nat \<Rightarrow> bool \<Rightarrow> octet list \<Rightarrow> (octet list list \<times> octet list) option\<close> where
  \<open>split_head_n 0 lf w = None\<close>
| \<open>split_head_n (Suc n) lf w =
    (case take_line lf [] w of
       None \<Rightarrow> None
     | Some (l, r) \<Rightarrow>
         if l = [] then Some ([], r)
         else (case split_head_n n lf r of None \<Rightarrow> None | Some (ls, b) \<Rightarrow> Some (l # ls, b)))\<close>

text \<open>
  @{text \<open>head_lines cfg raw\<close>}: the lines of the start-line and header section (without line terminators and without the empty line) and the octets after the empty line;
  @{text None} if there is no empty line.
\<close>

definition head_lines :: \<open>leniency \<Rightarrow> octet list \<Rightarrow> (octet list list \<times> octet list) option\<close> where
  \<open>head_lines cfg raw =
    (let w = (if skip_leading_CRLF cfg then strip_leading (bare_LF_terminator cfg) raw else raw)
     in split_head_n (length w + 1) (bare_LF_terminator cfg) w)\<close>

definition starts_ws :: \<open>octet list \<Rightarrow> bool\<close> where
  \<open>starts_ws l \<longleftrightarrow> l \<noteq> [] \<and> ows_octet (hd l)\<close>

definition ltrim_ows :: \<open>octet list \<Rightarrow> octet list\<close> where
  \<open>ltrim_ows = dropWhile ows_octet\<close>

definition rtrim_ows :: \<open>octet list \<Rightarrow> octet list\<close> where
  \<open>rtrim_ows w = rev (dropWhile ows_octet (rev w))\<close>

definition trim_ows :: \<open>octet list \<Rightarrow> octet list\<close> where
  \<open>trim_ows w = ltrim_ows (rtrim_ows w)\<close>

definition fold_obs :: \<open>octet list list \<Rightarrow> octet list list\<close> where
  \<open>fold_obs hs = foldl (\<lambda>acc l.
    if acc \<noteq> [] \<and> starts_ws l then butlast acc @ [rtrim_ows (last acc) @ [sp_octet] @ ltrim_ows l] else acc @ [l]) [] hs\<close>

definition is_ws_sep :: \<open>octet \<Rightarrow> bool\<close> where
  \<open>is_ws_sep c \<longleftrightarrow> ows_octet c \<or> c = vt_octet \<or> c = ff_octet \<or> c = cr_octet\<close>

primrec split_words_acc :: \<open>octet list \<Rightarrow> octet list \<Rightarrow> octet list list\<close> where
  \<open>split_words_acc cur [] = (if cur = [] then [] else [rev cur])\<close>
| \<open>split_words_acc cur (c # r) = (if is_ws_sep c then (if cur = [] then split_words_acc [] r else rev cur # split_words_acc [] r) else split_words_acc (c # cur) r)\<close>

definition lenient_start_line :: \<open>octet list \<Rightarrow> octet list\<close> where
  \<open>lenient_start_line l = (case split_words_acc [] l of [a, b, c] \<Rightarrow> a @ [sp_octet] @ b @ [sp_octet] @ c | _ \<Rightarrow> l)\<close>

definition repair_lines :: \<open>leniency \<Rightarrow> octet list list \<Rightarrow> octet list list\<close> where
  \<open>repair_lines cfg ls =
    (case ls of
       [] \<Rightarrow> []
     | sl # hs \<Rightarrow>
         let hs1 = (if ignore_ws_lines_after_start_line cfg then dropWhile starts_ws hs else hs);
             hs2 = (if obs_fold_to_SP cfg then fold_obs hs1 else hs1);
             sl' = (if lenient_request_line_ws cfg then lenient_start_line sl else sl);
             fix = map (\<lambda>c. if (bare_CR_to_SP cfg \<and> c = cr_octet) \<or> (NUL_to_SP cfg \<and> c = nul_octet) then sp_octet else c)
         in map fix (sl' # hs2))\<close>

definition normalise :: \<open>leniency \<Rightarrow> octet list \<Rightarrow> octet list\<close> where
  \<open>normalise cfg raw =
    (case head_lines cfg raw of
       None \<Rightarrow> raw
     | Some (ls, body) \<Rightarrow> concat (map (\<lambda>l. l @ crlf_octets) (repair_lines cfg ls)) @ crlf_octets @ body)\<close>

subsection \<open>Accessors\<close>

definition lower_octet :: \<open>octet \<Rightarrow> octet\<close> where
  \<open>lower_octet c = (if 0x41 \<le> octet_code c \<and> octet_code c \<le> 0x5A then char_of (octet_code c + 0x20) else c)\<close>

definition ci_equal :: \<open>octet list \<Rightarrow> octet list \<Rightarrow> bool\<close> where
  \<open>ci_equal a b \<longleftrightarrow> map lower_octet a = map lower_octet b\<close>

text \<open>
  RFC 9110 \<section>5.1: field names are case-insensitive. @{text \<open>field_values req name\<close>}: the values of all field lines called @{text name}, in order.
\<close>

definition field_values :: \<open>http_request \<Rightarrow> octet list \<Rightarrow> octet list list\<close> where
  \<open>field_values req name = map snd (filter (\<lambda>nv. ci_equal (fst nv) name) (req_fields req))\<close>

text \<open>
  RFC 9110 \<section>5.6.1.2: a recipient of a list-based field ``MUST parse and ignore a reasonable number of empty list elements''. Elements are separated by commas outside quoted strings
  (with backslash escapes inside them); each element is stripped of surrounding whitespace and empty ones are dropped.
\<close>

primrec split_commas_state :: \<open>bool \<Rightarrow> bool \<Rightarrow> octet list \<Rightarrow> octet list \<Rightarrow> octet list list\<close> where
  \<open>split_commas_state q e cur [] = [rev cur]\<close>
| \<open>split_commas_state q e cur (c # r) =
    (if e then split_commas_state q False (c # cur) r
     else if q \<and> c = CHR 0x5C then split_commas_state q True (c # cur) r
     else if c = CHR 0x22 then split_commas_state (\<not> q) False (c # cur) r
     else if c = CHR 0x2C \<and> \<not> q then rev cur # split_commas_state q False [] r
     else split_commas_state q False (c # cur) r)\<close>

definition list_members :: \<open>octet list \<Rightarrow> octet list list\<close> where
  \<open>list_members s = filter (\<lambda>m. m \<noteq> []) (map trim_ows (split_commas_state False False [] s))\<close>

definition coding_name :: \<open>octet list \<Rightarrow> octet list\<close> where
  \<open>coding_name m = takeWhile (\<lambda>c. c \<noteq> CHR 0x3B \<and> \<not> ows_octet c) m\<close>

definition has_parameters :: \<open>octet list \<Rightarrow> bool\<close> where
  \<open>has_parameters m \<longleftrightarrow> length (coding_name m) < length m\<close>

definition te_codings :: \<open>http_request \<Rightarrow> octet list list\<close> where
  \<open>te_codings req = concat (map list_members (field_values req ''Transfer-Encoding''))\<close>

text \<open>Examples.\<close>

abbreviation crlf_s :: \<open>octet list\<close> where \<open>crlf_s \<equiv> crlf_octets\<close>

lemma examples_normalise:
  \<open>normalise no_leniency (''GET / HTTP/1.1'' @ crlf_s @ crlf_s) = ''GET / HTTP/1.1'' @ crlf_s @ crlf_s\<close>
  \<open>normalise (no_leniency\<lparr>bare_LF_terminator := True\<rparr>) (''GET / HTTP/1.1'' @ [lf_octet, lf_octet] @ ''x'') =
    ''GET / HTTP/1.1'' @ crlf_s @ crlf_s @ ''x''\<close>
  \<open>normalise (no_leniency\<lparr>skip_leading_CRLF := True\<rparr>) (crlf_s @ ''GET / HTTP/1.1'' @ crlf_s @ crlf_s) =
    ''GET / HTTP/1.1'' @ crlf_s @ crlf_s\<close>
  \<open>normalise (no_leniency\<lparr>obs_fold_to_SP := True\<rparr>) (''GET / HTTP/1.1'' @ crlf_s @ ''A: b '' @ crlf_s @ ''  c'' @ crlf_s @ crlf_s) =
    ''GET / HTTP/1.1'' @ crlf_s @ ''A: b c'' @ crlf_s @ crlf_s\<close>
  \<open>normalise (no_leniency\<lparr>lenient_request_line_ws := True\<rparr>) (''GET  /'' @ [htab_octet] @ ''HTTP/1.1'' @ crlf_s @ crlf_s) =
    ''GET / HTTP/1.1'' @ crlf_s @ crlf_s\<close>
  \<open>normalise (no_leniency\<lparr>bare_CR_to_SP := True\<rparr>) (''GET / HTTP/1.1'' @ crlf_s @ ''A: b'' @ [cr_octet] @ ''c'' @ crlf_s @ crlf_s) =
    ''GET / HTTP/1.1'' @ crlf_s @ ''A: b c'' @ crlf_s @ crlf_s\<close>
  \<open>list_members '' a, b;q="x,y",, c '' = [''a'', ''b;q="x,y"'', ''c'']\<close>
  by eval+

end
