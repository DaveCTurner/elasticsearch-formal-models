theory Chunk_Extension_Line
  imports Chunk_Size_Line
begin

text \<open>
  \<^bold>\<open>Chunk extensions: Netty's AF-08 checker against @{const chunk_ext}\<close> (RFC 9112 \<section>7.1.1)

  @{text \<open>chunk-ext = *( BWS ";" BWS chunk-ext-name [ BWS "=" BWS chunk-ext-val ] )\<close>},
  @{text \<open>chunk-ext-name = token\<close>}, @{text \<open>chunk-ext-val = token / quoted-string\<close>}.

  The as-shipped checker (@{const netty_check_chunk_extensions_as_shipped}, @{verbatim \<open>HttpChunkLineValidatingByteProcessor\<close>}) accepts more than the grammar; the assumed fix
  (AF-08, @{const netty_check_chunk_extensions_assumed_fix_af_08}) is a deterministic automaton on the bytes. This theory proves the automaton equal to the grammar:

  \<^enum> Sections 1-2, the grammar as lists: @{text soundness_chunk_ext_tchar} (@{const tchar}), @{text soundness_chunk_ext_qdtext} (@{const qdtext}), @{text soundness_chunk_ext_escapable} (quoted-pair), @{text soundness_chunk_line_qbody}
    (the inside of a quoted-string), @{text soundness_chunk_line_lang_ext_item} (one @{text \<open>BWS ";" BWS name [ BWS "=" BWS val ]\<close>}), and @{text soundness_chunk_line_lang_chunk_ext_append_item}.
  \<^enum> Section 3, the automaton on octets: @{text soundness_chunk_ext_step}, @{text soundness_chunk_ext_run}, with one equation per state (@{text soundness_chunk_line_step_rules}).
  \<^enum> Section 4, soundness (accepted \<Rightarrow> @{const chunk_ext}): the invariant @{text soundness_chunk_ext_inv} of every state, preserved by every step; @{text soundness_chunk_ext_automaton_sound}.
  \<^enum> Section 5, completeness (@{const chunk_ext} \<Rightarrow> accepted): @{text soundness_chunk_ext_automaton_complete}, from one lemma per rule (@{text soundness_chunk_ext_run_item}).
  \<^enum> Section 6, the equivalence @{text soundness_chunk_ext_automaton_iff_chunk_ext}.
  \<^enum> Section 7, the decoder step: the extension check followed by @{const netty_get_chunk_size} accepts the line exactly when it is @{text \<open>chunk-size [ chunk-ext ]\<close>} with a
    representable size: @{text soundness_chunk_line_chunk_size_line_with_extensions_iff}.
  \<^enum> Section 8, examples: the as-shipped checker accepts trailing whitespace after an extension, and an empty name; both reject an unterminated quoted string; the fix rejects the first two.

  The grammar puts BWS before the next extension item, not after the last one, so trailing whitespace after an extension is not accepted by the automaton.
  This theory is the decoder-level result; the REST layer may answer before the body is read (see @{verbatim \<open>docs/CONTRACTS.md\<close>}), so no trace-level statement about extensions is made.
\<close>

section \<open>1. The extension grammar as lists\<close>

text \<open>
  The octet classes of the grammar, as predicates on the octet code. @{text soundness_chunk_ext_tchar} is the specification's @{const tchar} (checked against the ABNF below),
  @{text soundness_chunk_ext_qdtext} its @{const qdtext} and @{text soundness_chunk_ext_escapable} the octets that can follow the backslash of a @{const quoted_pair}.
\<close>

definition soundness_chunk_ext_tchar :: \<open>octet \<Rightarrow> bool\<close> where
  \<open>soundness_chunk_ext_tchar c = netty_is_valid_token_char (int (octet_code c))\<close>

definition soundness_chunk_ext_qdtext :: \<open>octet \<Rightarrow> bool\<close> where
  \<open>soundness_chunk_ext_qdtext c = (let n = octet_code c in n = 9 \<or> n = 32 \<or> n = 33 \<or> (35 \<le> n \<and> n \<le> 91) \<or> (93 \<le> n \<and> n \<le> 126) \<or> 128 \<le> n)\<close>

definition soundness_chunk_ext_escapable :: \<open>octet \<Rightarrow> bool\<close> where
  \<open>soundness_chunk_ext_escapable c = (let n = octet_code c in n = 9 \<or> n = 32 \<or> (33 \<le> n \<and> n \<le> 126) \<or> 128 \<le> n)\<close>

lemma soundness_chunk_ext_tchar_iff: \<open>[c] \<in> lang tchar \<longleftrightarrow> soundness_chunk_ext_tchar c\<close>
proof -
  have \<open>\<forall>c. [c] \<in> lang tchar \<longleftrightarrow> soundness_chunk_ext_tchar c\<close> by (simp only: lang_iff_rm soundness_chunk_ext_tchar_def) eval
  then show ?thesis by blast
qed

lemma soundness_chunk_ext_qdtext_iff: \<open>[c] \<in> lang qdtext \<longleftrightarrow> soundness_chunk_ext_qdtext c\<close>
proof -
  have \<open>\<forall>c. [c] \<in> lang qdtext \<longleftrightarrow> soundness_chunk_ext_qdtext c\<close> by (simp only: lang_iff_rm soundness_chunk_ext_qdtext_def) eval
  then show ?thesis by blast
qed

lemma soundness_chunk_ext_escapable_iff: \<open>[c] \<in> lang (HTAB \<oplus> SP \<oplus> VCHAR \<oplus> obs_text) \<longleftrightarrow> soundness_chunk_ext_escapable c\<close>
proof -
  have \<open>\<forall>c. [c] \<in> lang (HTAB \<oplus> SP \<oplus> VCHAR \<oplus> obs_text) \<longleftrightarrow> soundness_chunk_ext_escapable c\<close>
    by (simp only: lang_iff_rm soundness_chunk_ext_escapable_def) eval
  then show ?thesis by blast
qed


text \<open>
  Words of a grammar of fixed length: @{text elen} computes the length of every word of an expression when there is one (used for @{const tchar}, @{const qdtext} and the second octet of a @{const quoted_pair}).
\<close>

primrec soundness_chunk_line_elen :: \<open>abnf \<Rightarrow> nat option\<close> where
  \<open>soundness_chunk_line_elen Eps = Some 0\<close>
| \<open>soundness_chunk_line_elen (Range lo hi) = Some 1\<close>
| \<open>soundness_chunk_line_elen (Alt a b) = (if soundness_chunk_line_elen a = soundness_chunk_line_elen b then soundness_chunk_line_elen a else None)\<close>
| \<open>soundness_chunk_line_elen (Seq a b) = (case (soundness_chunk_line_elen a, soundness_chunk_line_elen b) of (Some m, Some n) \<Rightarrow> Some (m + n) | _ \<Rightarrow> None)\<close>
| \<open>soundness_chunk_line_elen (Rep lo hi a) = None\<close>

lemma soundness_chunk_line_elen_length: \<open>soundness_chunk_line_elen a = Some n \<Longrightarrow> w \<in> lang a \<Longrightarrow> length w = n\<close>
proof (induction a arbitrary: n w)
  case Eps
  then show ?case by simp
next
  case (Range lo hi)
  then show ?case by auto
next
  case (Alt a b)
  from Alt.prems(1) have \<open>soundness_chunk_line_elen a = Some n\<close> \<open>soundness_chunk_line_elen b = Some n\<close> by (auto split: if_splits)
  then show ?case using Alt.IH Alt.prems(2) by auto
next
  case (Seq a b)
  from Seq.prems(1) obtain m k where \<open>soundness_chunk_line_elen a = Some m\<close> \<open>soundness_chunk_line_elen b = Some k\<close> \<open>n = m + k\<close> by (auto split: option.splits)
  then show ?case using Seq.IH Seq.prems(2) by auto
next
  case (Rep lo hi a)
  then show ?case by simp
qed

lemma soundness_chunk_line_lang_singleton_of_elen: \<open>soundness_chunk_line_elen a = Some 1 \<Longrightarrow> w \<in> lang a \<Longrightarrow> \<exists>c. w = [c]\<close>
  using soundness_chunk_line_elen_length by (metis One_nat_def length_Suc_conv length_0_conv)

lemma soundness_chunk_line_lang_Star_of_singletons:
  assumes \<open>\<And>c. [c] \<in> lang a \<longleftrightarrow> P c\<close> \<open>soundness_chunk_line_elen a = Some 1\<close>
  shows \<open>w \<in> lang (Star a) \<longleftrightarrow> list_all P w\<close>
proof
  assume \<open>w \<in> lang (Star a)\<close>
  then obtain ws where ws: \<open>w = concat ws\<close> \<open>set ws \<subseteq> lang a\<close> by (auto simp: Star_def)
  have \<open>\<forall>x \<in> set ws. \<exists>c. x = [c] \<and> P c\<close> using ws(2) assms soundness_chunk_line_lang_singleton_of_elen by blast
  then show \<open>list_all P w\<close> unfolding ws(1) by (induction ws) auto
next
  assume \<open>list_all P w\<close>
  then have pw: \<open>\<forall>x \<in> set w. P x\<close> by (simp add: list_all_iff)
  have eq: \<open>w = concat (map (\<lambda>c. [c]) w)\<close> by (simp add: concat_map_singleton)
  have sub: \<open>set (map (\<lambda>c. [c]) w) \<subseteq> lang a\<close> using pw assms(1) by auto
  show \<open>w \<in> lang (Star a)\<close> unfolding Star_def lang.simps using eq sub by (intro CollectI exI[of _ \<open>map (\<lambda>c. [c]) w\<close>]) simp
qed

lemma soundness_chunk_line_lang_Plus1_of_singletons:
  assumes \<open>\<And>c. [c] \<in> lang a \<longleftrightarrow> P c\<close> \<open>soundness_chunk_line_elen a = Some 1\<close>
  shows \<open>w \<in> lang (Plus1 a) \<longleftrightarrow> w \<noteq> [] \<and> list_all P w\<close>
proof
  assume \<open>w \<in> lang (Plus1 a)\<close>
  then obtain ws where ws: \<open>w = concat ws\<close> \<open>set ws \<subseteq> lang a\<close> \<open>1 \<le> length ws\<close> by (auto simp: Plus1_def)
  have \<open>\<forall>x \<in> set ws. \<exists>c. x = [c] \<and> P c\<close> using ws(2) assms soundness_chunk_line_lang_singleton_of_elen by blast
  then have \<open>list_all P w \<and> length w = length ws\<close> unfolding ws(1) by (induction ws) auto
  then show \<open>w \<noteq> [] \<and> list_all P w\<close> using ws(3) by auto
next
  assume pw0: \<open>w \<noteq> [] \<and> list_all P w\<close>
  then have pw: \<open>\<forall>x \<in> set w. P x\<close> by (simp add: list_all_iff)
  have eq: \<open>w = concat (map (\<lambda>c. [c]) w)\<close> by (simp add: concat_map_singleton)
  have sub: \<open>set (map (\<lambda>c. [c]) w) \<subseteq> lang a\<close> using pw assms(1) by auto
  have len: \<open>1 \<le> length (map (\<lambda>c. [c]) w)\<close> using pw0 by (cases w) simp_all
  show \<open>w \<in> lang (Plus1 a)\<close> unfolding Plus1_def lang.simps using eq sub len by (intro CollectI exI[of _ \<open>map (\<lambda>c. [c]) w\<close>]) simp
qed

lemma soundness_chunk_line_elen_tchar: \<open>soundness_chunk_line_elen tchar = Some 1\<close> unfolding tchar_def by eval
lemma soundness_chunk_line_elen_ows: \<open>soundness_chunk_line_elen (SP \<oplus> HTAB) = Some 1\<close> by (simp add: SP_def HTAB_def Octet_def)

lemma soundness_chunk_line_lang_BWS: \<open>w \<in> lang BWS \<longleftrightarrow> list_all ows_octet w\<close>
proof -
  have single: \<open>[c] \<in> lang (SP \<oplus> HTAB) \<longleftrightarrow> ows_octet c\<close> for c
    by (auto simp: SP_def HTAB_def lang_Octet ows_octet_def)
  show ?thesis unfolding BWS_def OWS_def by (rule soundness_chunk_line_lang_Star_of_singletons[OF single soundness_chunk_line_elen_ows])
qed

lemma soundness_chunk_line_lang_token: \<open>w \<in> lang token \<longleftrightarrow> w \<noteq> [] \<and> list_all soundness_chunk_ext_tchar w\<close>
  unfolding token_def by (rule soundness_chunk_line_lang_Plus1_of_singletons[OF soundness_chunk_ext_tchar_iff soundness_chunk_line_elen_tchar])


section \<open>2. Quoted strings and extension items as lists\<close>

text \<open>
  @{text soundness_chunk_line_qbody} is the language of @{verbatim \<open>*( qdtext / quoted-pair )\<close>} written as a list predicate: each element is one @{const qdtext} octet or a backslash followed by an escapable octet.
\<close>

inductive soundness_chunk_line_qbody :: \<open>octet list \<Rightarrow> bool\<close> where
  es_qbody_nil: \<open>soundness_chunk_line_qbody []\<close>
| es_qbody_char: \<open>soundness_chunk_ext_qdtext c \<Longrightarrow> soundness_chunk_line_qbody r \<Longrightarrow> soundness_chunk_line_qbody (c # r)\<close>
| es_qbody_pair: \<open>soundness_chunk_ext_escapable d \<Longrightarrow> soundness_chunk_line_qbody r \<Longrightarrow> soundness_chunk_line_qbody (CHR 0x5C # d # r)\<close>

lemma soundness_chunk_line_qbody_append: \<open>soundness_chunk_line_qbody a \<Longrightarrow> soundness_chunk_line_qbody b \<Longrightarrow> soundness_chunk_line_qbody (a @ b)\<close>
  by (induction a rule: soundness_chunk_line_qbody.induct) (auto intro: soundness_chunk_line_qbody.intros)

lemma soundness_chunk_line_qbody_snoc_char: \<open>soundness_chunk_line_qbody a \<Longrightarrow> soundness_chunk_ext_qdtext c \<Longrightarrow> soundness_chunk_line_qbody (a @ [c])\<close>
  by (rule soundness_chunk_line_qbody_append) (auto intro: soundness_chunk_line_qbody.intros)

lemma soundness_chunk_line_qbody_snoc_pair: \<open>soundness_chunk_line_qbody a \<Longrightarrow> soundness_chunk_ext_escapable d \<Longrightarrow> soundness_chunk_line_qbody (a @ [CHR 0x5C, d])\<close>
  by (rule soundness_chunk_line_qbody_append) (auto intro: soundness_chunk_line_qbody.intros)

lemma soundness_chunk_line_lang_ci_octet_nonletter:
  assumes \<open>\<not> (0x41 \<le> octet_code c \<and> octet_code c \<le> 0x5A)\<close> \<open>\<not> (0x61 \<le> octet_code c \<and> octet_code c \<le> 0x7A)\<close>
  shows \<open>lang (ci_octet c) = {[c]}\<close>
proof -
  have \<open>ci_octet c = Octet c\<close> unfolding ci_octet_def by (simp only: if_not_P[OF assms(1)] if_not_P[OF assms(2)])
  then show ?thesis by (simp add: lang_Octet)
qed

lemma soundness_chunk_line_lang_ci_octet_backslash [simp]: \<open>lang (ci_octet (CHR 0x5C)) = {[CHR 0x5C]}\<close>
  by (rule soundness_chunk_line_lang_ci_octet_nonletter) eval+

lemma soundness_chunk_line_lang_ci_octet_semicolon [simp]: \<open>lang (ci_octet (CHR 0x3B)) = {[CHR 0x3B]}\<close>
  by (rule soundness_chunk_line_lang_ci_octet_nonletter) eval+

lemma soundness_chunk_line_lang_ci_octet_equals [simp]: \<open>lang (ci_octet (CHR 0x3D)) = {[CHR 0x3D]}\<close>
  by (rule soundness_chunk_line_lang_ci_octet_nonletter) eval+

lemma soundness_chunk_line_lang_ci_backslash: \<open>lang (ci [CHR 0x5C]) = {[CHR 0x5C]}\<close>
  by simp

lemma soundness_chunk_line_lang_ci_semicolon: \<open>lang (ci [CHR 0x3B]) = {[CHR 0x3B]}\<close>
  by simp

lemma soundness_chunk_line_lang_ci_equals: \<open>lang (ci [CHR 0x3D]) = {[CHR 0x3D]}\<close>
  by simp

lemma soundness_chunk_line_elen_escapable: \<open>soundness_chunk_line_elen (HTAB \<oplus> SP \<oplus> VCHAR \<oplus> obs_text) = Some 1\<close>
  unfolding HTAB_def SP_def VCHAR_def obs_text_def by eval

lemma soundness_chunk_line_lang_quoted_pair: \<open>w \<in> lang quoted_pair \<longleftrightarrow> (\<exists>d. w = [CHR 0x5C, d] \<and> soundness_chunk_ext_escapable d)\<close>
proof
  assume \<open>w \<in> lang quoted_pair\<close>
  then obtain u v where \<open>w = u @ v\<close> \<open>u \<in> lang (ci [CHR 0x5C])\<close> \<open>v \<in> lang (HTAB \<oplus> SP \<oplus> VCHAR \<oplus> obs_text)\<close>
    unfolding quoted_pair_def by auto
  moreover from this(2) have \<open>u = [CHR 0x5C]\<close> by simp
  moreover from calculation(3) soundness_chunk_line_elen_length[OF soundness_chunk_line_elen_escapable] have \<open>length v = 1\<close> by blast
  moreover from this obtain d where \<open>v = [d]\<close> by (cases v) auto
  ultimately show \<open>\<exists>d. w = [CHR 0x5C, d] \<and> soundness_chunk_ext_escapable d\<close>
    using soundness_chunk_ext_escapable_iff by auto
next
  assume \<open>\<exists>d. w = [CHR 0x5C, d] \<and> soundness_chunk_ext_escapable d\<close>
  then obtain d where d: \<open>w = [CHR 0x5C, d]\<close> \<open>soundness_chunk_ext_escapable d\<close> by blast
  have bs: \<open>[CHR 0x5C] \<in> lang (ci [CHR 0x5C])\<close> by (simp add: soundness_chunk_line_lang_ci_backslash)
  have dd: \<open>[d] \<in> lang (HTAB \<oplus> SP \<oplus> VCHAR \<oplus> obs_text)\<close> using d(2) soundness_chunk_ext_escapable_iff by blast
  show \<open>w \<in> lang quoted_pair\<close> unfolding quoted_pair_def d(1) by (rule lang_Seq_eq[of _ \<open>[CHR 0x5C]\<close> \<open>[d]\<close>, OF _ bs dd]) simp
qed


lemma soundness_chunk_line_lang_Star_iff: \<open>w \<in> lang (Star a) \<longleftrightarrow> (\<exists>ws. w = concat ws \<and> set ws \<subseteq> lang a)\<close>
  by (simp add: Star_def)

lemma soundness_chunk_line_elen_qdtext: \<open>soundness_chunk_line_elen qdtext = Some 1\<close>
  unfolding qdtext_def HTAB_def SP_def obs_text_def by eval

lemma soundness_chunk_line_lang_qdtext_word: \<open>w \<in> lang qdtext \<Longrightarrow> \<exists>c. w = [c] \<and> soundness_chunk_ext_qdtext c\<close>
proof -
  assume w: \<open>w \<in> lang qdtext\<close>
  from soundness_chunk_line_elen_length[OF soundness_chunk_line_elen_qdtext w]
  have \<open>length w = 1\<close> .
  then obtain c where \<open>w = [c]\<close> by (cases w) auto
  with w show ?thesis using soundness_chunk_ext_qdtext_iff by blast
qed

lemma soundness_chunk_line_qbody_of_words: \<open>\<forall>x \<in> set ws. x \<in> lang (qdtext \<oplus> quoted_pair) \<Longrightarrow> soundness_chunk_line_qbody (concat ws)\<close>
proof (induction ws)
  case Nil
  then show ?case by (simp add: es_qbody_nil)
next
  case (Cons x ws)
  from Cons.prems have x: \<open>x \<in> lang qdtext \<or> x \<in> lang quoted_pair\<close> and rest: \<open>soundness_chunk_line_qbody (concat ws)\<close>
    using Cons.IH by auto
  from x have \<open>soundness_chunk_line_qbody x\<close>
  proof
    assume \<open>x \<in> lang qdtext\<close>
    then show ?thesis using soundness_chunk_line_lang_qdtext_word es_qbody_char es_qbody_nil by fastforce
  next
    assume \<open>x \<in> lang quoted_pair\<close>
    then show ?thesis using soundness_chunk_line_lang_quoted_pair es_qbody_pair es_qbody_nil by fastforce
  qed
  then show ?case using rest by (simp add: soundness_chunk_line_qbody_append)
qed

lemma soundness_chunk_line_lang_qbody: \<open>w \<in> lang (Star (qdtext \<oplus> quoted_pair)) \<longleftrightarrow> soundness_chunk_line_qbody w\<close>
proof
  assume \<open>w \<in> lang (Star (qdtext \<oplus> quoted_pair))\<close>
  then obtain ws where \<open>w = concat ws\<close> \<open>set ws \<subseteq> lang (qdtext \<oplus> quoted_pair)\<close> by (auto simp: soundness_chunk_line_lang_Star_iff)
  then show \<open>soundness_chunk_line_qbody w\<close> using soundness_chunk_line_qbody_of_words by blast
next
  assume \<open>soundness_chunk_line_qbody w\<close>
  then show \<open>w \<in> lang (Star (qdtext \<oplus> quoted_pair))\<close>
  proof (induction rule: soundness_chunk_line_qbody.induct)
    case es_qbody_nil
    then show ?case by (rule lang_Star_Nil)
  next
    case (es_qbody_char c r)
    have \<open>[c] \<in> lang (qdtext \<oplus> quoted_pair)\<close> using es_qbody_char(1) soundness_chunk_ext_qdtext_iff by simp
    from lang_Star_Cons[OF this es_qbody_char(3)] show ?case by simp
  next
    case (es_qbody_pair d r)
    have \<open>[CHR 0x5C, d] \<in> lang (qdtext \<oplus> quoted_pair)\<close> using es_qbody_pair(1) soundness_chunk_line_lang_quoted_pair by auto
    from lang_Star_Cons[OF this es_qbody_pair(3)] show ?case by simp
  qed
qed

lemma soundness_chunk_line_lang_quoted_string:
  \<open>w \<in> lang quoted_string \<longleftrightarrow> (\<exists>body. w = CHR 0x22 # body @ [CHR 0x22] \<and> soundness_chunk_line_qbody body)\<close>
proof
  assume \<open>w \<in> lang quoted_string\<close>
  then obtain u1 u2 u3 where \<open>w = u1 @ u2 @ u3\<close> \<open>u1 \<in> lang DQUOTE\<close> \<open>u2 \<in> lang (Star (qdtext \<oplus> quoted_pair))\<close> \<open>u3 \<in> lang DQUOTE\<close>
    unfolding quoted_string_def by auto
  then show \<open>\<exists>body. w = CHR 0x22 # body @ [CHR 0x22] \<and> soundness_chunk_line_qbody body\<close>
    by (auto simp: DQUOTE_def lang_Octet soundness_chunk_line_lang_qbody)
next
  assume \<open>\<exists>body. w = CHR 0x22 # body @ [CHR 0x22] \<and> soundness_chunk_line_qbody body\<close>
  then obtain body where b: \<open>w = [CHR 0x22] @ body @ [CHR 0x22]\<close> \<open>soundness_chunk_line_qbody body\<close> by auto
  have \<open>[CHR 0x22] \<in> lang DQUOTE\<close> by (simp add: DQUOTE_def lang_Octet)
  then show \<open>w \<in> lang quoted_string\<close> unfolding quoted_string_def b(1)
    using b(2) soundness_chunk_line_lang_qbody by (intro lang_Seq3_I) auto
qed

lemma soundness_chunk_line_lang_chunk_ext_val:
  \<open>v \<in> lang chunk_ext_val \<longleftrightarrow> v \<in> lang token \<or> (\<exists>body. v = CHR 0x22 # body @ [CHR 0x22] \<and> soundness_chunk_line_qbody body)\<close>
  by (simp add: chunk_ext_val_def soundness_chunk_line_lang_quoted_string)

text \<open>
  One iteration of @{const chunk_ext}: @{verbatim \<open>BWS ";" BWS chunk-ext-name [ BWS "=" BWS chunk-ext-val ]\<close>} as a list decomposition. @{text soundness_chunk_ext_value_part} is the optional @{verbatim \<open>= value\<close>} part.
\<close>

definition soundness_chunk_ext_value_part :: \<open>octet list \<Rightarrow> bool\<close> where
  \<open>soundness_chunk_ext_value_part opt_part =
    (opt_part = [] \<or> (\<exists>b3 b4 v. list_all ows_octet b3 \<and> list_all ows_octet b4 \<and> v \<in> lang chunk_ext_val \<and> opt_part = b3 @ [CHR 0x3D] @ b4 @ v))\<close>

definition soundness_chunk_ext_item :: \<open>octet list \<Rightarrow> bool\<close> where
  \<open>soundness_chunk_ext_item i =
    (\<exists>b b2 n opt_part. list_all ows_octet b \<and> list_all ows_octet b2 \<and> n \<in> lang token \<and> soundness_chunk_ext_value_part opt_part \<and>
       i = b @ [CHR 0x3B] @ b2 @ n @ opt_part)\<close>

lemma soundness_chunk_line_lang_ext_value_part: \<open>opt_part \<in> lang (Opt (BWS \<odot> ci ''='' \<odot> BWS \<odot> chunk_ext_val)) \<longleftrightarrow> soundness_chunk_ext_value_part opt_part\<close>
proof
  assume \<open>opt_part \<in> lang (Opt (BWS \<odot> ci ''='' \<odot> BWS \<odot> chunk_ext_val))\<close>
  then have \<open>opt_part = [] \<or> opt_part \<in> lang (BWS \<odot> ci ''='' \<odot> BWS \<odot> chunk_ext_val)\<close> by (rule lang_Opt_E)
  then show \<open>soundness_chunk_ext_value_part opt_part\<close>
    unfolding soundness_chunk_ext_value_part_def by (auto simp: soundness_chunk_line_lang_BWS)
next
  assume \<open>soundness_chunk_ext_value_part opt_part\<close>
  then consider (empty) \<open>opt_part = []\<close> | (some) b3 b4 v where \<open>list_all ows_octet b3\<close> \<open>list_all ows_octet b4\<close> \<open>v \<in> lang chunk_ext_val\<close> \<open>opt_part = b3 @ [CHR 0x3D] @ b4 @ v\<close>
    unfolding soundness_chunk_ext_value_part_def by blast
  then show \<open>opt_part \<in> lang (Opt (BWS \<odot> ci ''='' \<odot> BWS \<odot> chunk_ext_val))\<close>
  proof cases
    case empty
    have \<open>[] \<in> lang (Opt a)\<close> for a unfolding Opt_def by (simp only: lang.simps option.case) (intro CollectI exI[of _ \<open>[]\<close>]; simp)
    then show ?thesis using empty by simp
  next
    case some
    have \<open>opt_part \<in> lang (BWS \<odot> ci ''='' \<odot> BWS \<odot> chunk_ext_val)\<close>
      unfolding some(4) by (rule lang_Seq4_I) (simp_all add: soundness_chunk_line_lang_BWS some)
    then show ?thesis by (rule lang_Opt_I)
  qed
qed

lemma chunk_ext_item_seq_elim:
  assumes \<open>w \<in> lang (a \<odot> b \<odot> c \<odot> d \<odot> e)\<close>
  obtains u1 u2 u3 u4 u5 where \<open>w = u1 @ u2 @ u3 @ u4 @ u5\<close> \<open>u1 \<in> lang a\<close> \<open>u2 \<in> lang b\<close> \<open>u3 \<in> lang c\<close> \<open>u4 \<in> lang d\<close> \<open>u5 \<in> lang e\<close>
  using assms by auto

lemma soundness_chunk_line_lang_ext_item: \<open>i \<in> lang chunk_ext_item \<longleftrightarrow> soundness_chunk_ext_item i\<close>
proof
  assume \<open>i \<in> lang chunk_ext_item\<close>
  then obtain u1 u2 u3 u4 u5 where u: \<open>i = u1 @ u2 @ u3 @ u4 @ u5\<close> \<open>u1 \<in> lang BWS\<close> \<open>u2 \<in> lang (ci '';'')\<close> \<open>u3 \<in> lang BWS\<close>
      \<open>u4 \<in> lang chunk_ext_name\<close> \<open>u5 \<in> lang (Opt (BWS \<odot> ci ''='' \<odot> BWS \<odot> chunk_ext_val))\<close>
    unfolding chunk_ext_item_def by (rule chunk_ext_item_seq_elim)
  have semi: \<open>u2 = [CHR 0x3B]\<close> using u(3) by (simp only: soundness_chunk_line_lang_ci_semicolon singleton_iff)
  have \<open>list_all ows_octet u1\<close> \<open>list_all ows_octet u3\<close> using u(2,4) soundness_chunk_line_lang_BWS by blast+
  moreover have \<open>u4 \<in> lang token\<close> using u(5) by (simp only: chunk_ext_name_def)
  moreover have \<open>soundness_chunk_ext_value_part u5\<close> using u(6) soundness_chunk_line_lang_ext_value_part by blast
  ultimately show \<open>soundness_chunk_ext_item i\<close> unfolding soundness_chunk_ext_item_def using u(1) semi by auto
next
  assume \<open>soundness_chunk_ext_item i\<close>
  then obtain b b2 n opt_part where d: \<open>list_all ows_octet b\<close> \<open>list_all ows_octet b2\<close> \<open>n \<in> lang token\<close> \<open>soundness_chunk_ext_value_part opt_part\<close> \<open>i = b @ [CHR 0x3B] @ b2 @ n @ opt_part\<close>
    unfolding soundness_chunk_ext_item_def by blast
  have h1: \<open>b \<in> lang BWS\<close> using d(1) soundness_chunk_line_lang_BWS by blast
  have h2: \<open>[CHR 0x3B] \<in> lang (ci '';'')\<close> by (simp only: soundness_chunk_line_lang_ci_semicolon singleton_iff)
  have h3: \<open>b2 \<in> lang BWS\<close> using d(2) soundness_chunk_line_lang_BWS by blast
  have h4: \<open>n \<in> lang chunk_ext_name\<close> using d(3) by (simp only: chunk_ext_name_def)
  have h5: \<open>opt_part \<in> lang (Opt (BWS \<odot> ci ''='' \<odot> BWS \<odot> chunk_ext_val))\<close> using d(4) soundness_chunk_line_lang_ext_value_part by blast
  show \<open>i \<in> lang chunk_ext_item\<close> unfolding chunk_ext_item_def d(5) by (rule lang_Seq5_I[OF h1 h2 h3 h4 h5])
qed

lemma soundness_chunk_line_lang_chunk_ext_append_item: \<open>x \<in> lang chunk_ext \<Longrightarrow> soundness_chunk_ext_item i \<Longrightarrow> x @ i \<in> lang chunk_ext\<close>
proof -
  assume x: \<open>x \<in> lang chunk_ext\<close> and i: \<open>soundness_chunk_ext_item i\<close>
  from x obtain ws where ws: \<open>x = concat ws\<close> \<open>set ws \<subseteq> lang chunk_ext_item\<close>
    unfolding chunk_ext_eq_Star soundness_chunk_line_lang_Star_iff by blast
  from i have \<open>i \<in> lang chunk_ext_item\<close> by (simp add: soundness_chunk_line_lang_ext_item)
  with ws show ?thesis unfolding chunk_ext_eq_Star soundness_chunk_line_lang_Star_iff by (intro exI[of _ \<open>ws @ [i]\<close>]) auto
qed


section \<open>3. The AF-08 automaton on octets\<close>

text \<open>
  The automaton works on signed bytes; the lemmas below restate each of its transitions on octets, with the octet classes of section 1.
\<close>

lemma soundness_chunk_line_octet_code_lt_256: \<open>octet_code c < 256\<close>
  unfolding octet_code_def by (cases c) (auto simp: of_char_def)

lemma soundness_chunk_line_byte_mod: \<open>netty_byte_of_octet c mod 256 = int (octet_code c)\<close>
proof -
  have lt: \<open>octet_code c < 256\<close> by (rule soundness_chunk_line_octet_code_lt_256)
  show ?thesis
  proof (cases \<open>octet_code c < 128\<close>)
    case True
    then have \<open>netty_byte_of_octet c = int (octet_code c)\<close> by (simp add: netty_byte_of_octet_def)
    then show ?thesis using True by (simp add: mod_pos_pos_trivial)
  next
    case False
    then have \<open>netty_byte_of_octet c = int (octet_code c) - 256\<close> by (simp add: netty_byte_of_octet_def)
    moreover have \<open>(int (octet_code c) - 256) mod 256 = int (octet_code c) mod 256\<close>
      using mod_add_self2[of \<open>int (octet_code c) - 256\<close> 256] by simp
    moreover have \<open>int (octet_code c) mod 256 = int (octet_code c)\<close> using lt by (simp add: mod_pos_pos_trivial)
    ultimately show ?thesis by simp
  qed
qed

lemma soundness_chunk_line_code_semicolon: \<open>octet_code c = 59 \<longleftrightarrow> c = CHR 0x3B\<close>
proof -
  have \<open>\<forall>c. octet_code c = 59 \<longleftrightarrow> c = CHR 0x3B\<close> unfolding octet_code_def by eval
  then show ?thesis by blast
qed

lemma soundness_chunk_line_code_equals: \<open>octet_code c = 61 \<longleftrightarrow> c = CHR 0x3D\<close>
proof -
  have \<open>\<forall>c. octet_code c = 61 \<longleftrightarrow> c = CHR 0x3D\<close> unfolding octet_code_def by eval
  then show ?thesis by blast
qed

lemma soundness_chunk_line_code_dquote: \<open>octet_code c = 34 \<longleftrightarrow> c = CHR 0x22\<close>
proof -
  have \<open>\<forall>c. octet_code c = 34 \<longleftrightarrow> c = CHR 0x22\<close> unfolding octet_code_def by eval
  then show ?thesis by blast
qed

lemma soundness_chunk_line_code_backslash: \<open>octet_code c = 92 \<longleftrightarrow> c = CHR 0x5C\<close>
proof -
  have \<open>\<forall>c. octet_code c = 92 \<longleftrightarrow> c = CHR 0x5C\<close> unfolding octet_code_def by eval
  then show ?thesis by blast
qed

lemma soundness_chunk_line_ows_code: \<open>ows_octet c \<longleftrightarrow> octet_code c = 32 \<or> octet_code c = 9\<close>
proof -
  have \<open>\<forall>c. ows_octet c \<longleftrightarrow> octet_code c = 32 \<or> octet_code c = 9\<close> unfolding octet_code_def ows_octet_def by eval
  then show ?thesis by blast
qed

definition soundness_chunk_ext_step :: \<open>netty_chunk_ext_state \<Rightarrow> octet \<Rightarrow> netty_chunk_ext_state option\<close> where
  \<open>soundness_chunk_ext_step s c = netty_chunk_ext_step s (netty_byte_of_octet c)\<close>

definition soundness_chunk_ext_run :: \<open>octet list \<Rightarrow> netty_chunk_ext_state \<Rightarrow> netty_chunk_ext_state option\<close> where
  \<open>soundness_chunk_ext_run w s = netty_chunk_ext_run (netty_bytes_of_string w) s\<close>

lemmas soundness_chunk_ext_step_simps =
  soundness_chunk_ext_step_def netty_chunk_ext_step_def soundness_chunk_line_byte_mod soundness_chunk_line_ows_code soundness_chunk_line_code_semicolon soundness_chunk_line_code_equals soundness_chunk_line_code_dquote soundness_chunk_line_code_backslash
  soundness_chunk_ext_tchar_def soundness_chunk_ext_qdtext_def soundness_chunk_ext_escapable_def Let_def

lemma soundness_chunk_line_step_size: \<open>soundness_chunk_ext_step Netty_ext_size c =
  (if netty_decode_hex_nibble (int (octet_code c)) \<noteq> - 1 \<or> ows_octet c then Some Netty_ext_size else if c = CHR 0x3B then Some Netty_ext_semi else None)\<close>
  by (simp add: soundness_chunk_ext_step_simps)

lemma soundness_chunk_line_step_semi: \<open>soundness_chunk_ext_step Netty_ext_semi c =
  (if ows_octet c then Some Netty_ext_semi else if soundness_chunk_ext_tchar c then Some Netty_ext_name else None)\<close>
  by (simp add: soundness_chunk_ext_step_simps)

lemma soundness_chunk_line_step_name: \<open>soundness_chunk_ext_step Netty_ext_name c =
  (if soundness_chunk_ext_tchar c then Some Netty_ext_name else if ows_octet c then Some Netty_ext_name_end
   else if c = CHR 0x3D then Some Netty_ext_eq else if c = CHR 0x3B then Some Netty_ext_semi else None)\<close>
  by (simp add: soundness_chunk_ext_step_simps)

lemma soundness_chunk_line_step_name_end: \<open>soundness_chunk_ext_step Netty_ext_name_end c =
  (if ows_octet c then Some Netty_ext_name_end else if c = CHR 0x3D then Some Netty_ext_eq
   else if c = CHR 0x3B then Some Netty_ext_semi else None)\<close>
  by (simp add: soundness_chunk_ext_step_simps)

lemma soundness_chunk_line_step_eq: \<open>soundness_chunk_ext_step Netty_ext_eq c =
  (if ows_octet c then Some Netty_ext_eq else if soundness_chunk_ext_tchar c then Some Netty_ext_token
   else if c = CHR 0x22 then Some Netty_ext_quoted else None)\<close>
  by (simp add: soundness_chunk_ext_step_simps)

lemma soundness_chunk_line_step_token: \<open>soundness_chunk_ext_step Netty_ext_token c =
  (if soundness_chunk_ext_tchar c then Some Netty_ext_token else if ows_octet c then Some Netty_ext_value_end
   else if c = CHR 0x3B then Some Netty_ext_semi else None)\<close>
  by (simp add: soundness_chunk_ext_step_simps)

lemma soundness_chunk_line_step_quoted: \<open>soundness_chunk_ext_step Netty_ext_quoted c =
  (if soundness_chunk_ext_qdtext c then Some Netty_ext_quoted else if c = CHR 0x5C then Some Netty_ext_escape
   else if c = CHR 0x22 then Some Netty_ext_quoted_end else None)\<close>
  by (simp add: soundness_chunk_ext_step_simps)

lemma soundness_chunk_line_step_escape: \<open>soundness_chunk_ext_step Netty_ext_escape c = (if soundness_chunk_ext_escapable c then Some Netty_ext_quoted else None)\<close>
  by (simp add: soundness_chunk_ext_step_simps)

lemma soundness_chunk_line_step_quoted_end: \<open>soundness_chunk_ext_step Netty_ext_quoted_end c =
  (if ows_octet c then Some Netty_ext_value_end else if c = CHR 0x3B then Some Netty_ext_semi else None)\<close>
  by (simp add: soundness_chunk_ext_step_simps)

lemma soundness_chunk_line_step_value_end: \<open>soundness_chunk_ext_step Netty_ext_value_end c =
  (if ows_octet c then Some Netty_ext_value_end else if c = CHR 0x3B then Some Netty_ext_semi else None)\<close>
  by (simp add: soundness_chunk_ext_step_simps)

lemmas soundness_chunk_line_step_rules =
  soundness_chunk_line_step_size soundness_chunk_line_step_semi soundness_chunk_line_step_name soundness_chunk_line_step_name_end soundness_chunk_line_step_eq soundness_chunk_line_step_token soundness_chunk_line_step_quoted soundness_chunk_line_step_escape soundness_chunk_line_step_quoted_end soundness_chunk_line_step_value_end

lemma soundness_chunk_ext_run_Nil [simp]: \<open>soundness_chunk_ext_run [] s = Some s\<close>
  by (simp add: soundness_chunk_ext_run_def netty_bytes_of_string_def)

lemma soundness_chunk_ext_run_Cons [simp]:
  \<open>soundness_chunk_ext_run (c # w) s = (case soundness_chunk_ext_step s c of None \<Rightarrow> None | Some t \<Rightarrow> soundness_chunk_ext_run w t)\<close>
  by (simp add: soundness_chunk_ext_run_def soundness_chunk_ext_step_def netty_bytes_of_string_def split: option.splits)

lemma soundness_chunk_ext_run_append:
  \<open>soundness_chunk_ext_run (a @ b) s = (case soundness_chunk_ext_run a s of None \<Rightarrow> None | Some t \<Rightarrow> soundness_chunk_ext_run b t)\<close>
  by (induction a arbitrary: s) (auto split: option.splits)

lemma soundness_chunk_ext_run_snoc: \<open>soundness_chunk_ext_run (w @ [c]) s = (case soundness_chunk_ext_run w s of None \<Rightarrow> None | Some t \<Rightarrow> soundness_chunk_ext_step t c)\<close>
  by (simp add: soundness_chunk_ext_run_append split: option.splits)


section \<open>4. Soundness: whatever the automaton accepts is a @{const chunk_ext}\<close>

text \<open>
  The automaton is run from @{text Netty_ext_semi}, after the first @{verbatim \<open>;\<close>}. The invariant of each state says what the consumed octets @{text q} look like: a complete @{const chunk_ext}, then the pieces of the current item (@{verbatim \<open>BWS ";" BWS name\<close>}, the @{verbatim \<open>BWS "=" BWS\<close>} before a value, the value read so far).
\<close>

definition soundness_chunk_ext_head :: \<open>octet list \<Rightarrow> bool\<close> where
  \<open>soundness_chunk_ext_head r =
    (\<exists>x b b2 n. x \<in> lang chunk_ext \<and> list_all ows_octet b \<and> list_all ows_octet b2 \<and> n \<noteq> [] \<and> list_all soundness_chunk_ext_tchar n \<and>
       r = x @ b @ [CHR 0x3B] @ b2 @ n)\<close>

definition soundness_chunk_ext_eqpart :: \<open>octet list \<Rightarrow> bool\<close> where
  \<open>soundness_chunk_ext_eqpart r =
    (\<exists>h b3 b4. soundness_chunk_ext_head h \<and> list_all ows_octet b3 \<and> list_all ows_octet b4 \<and> r = h @ b3 @ [CHR 0x3D] @ b4)\<close>

primrec soundness_chunk_ext_inv :: \<open>netty_chunk_ext_state \<Rightarrow> octet list \<Rightarrow> bool\<close> where
  \<open>soundness_chunk_ext_inv Netty_ext_size q = False\<close>
| \<open>soundness_chunk_ext_inv Netty_ext_semi q =
    (\<exists>x b b2. x \<in> lang chunk_ext \<and> list_all ows_octet b \<and> list_all ows_octet b2 \<and> q = x @ b @ [CHR 0x3B] @ b2)\<close>
| \<open>soundness_chunk_ext_inv Netty_ext_name q = soundness_chunk_ext_head q\<close>
| \<open>soundness_chunk_ext_inv Netty_ext_name_end q = (\<exists>r w. soundness_chunk_ext_head r \<and> list_all ows_octet w \<and> q = r @ w)\<close>
| \<open>soundness_chunk_ext_inv Netty_ext_eq q = soundness_chunk_ext_eqpart q\<close>
| \<open>soundness_chunk_ext_inv Netty_ext_token q = (\<exists>e v. soundness_chunk_ext_eqpart e \<and> v \<noteq> [] \<and> list_all soundness_chunk_ext_tchar v \<and> q = e @ v)\<close>
| \<open>soundness_chunk_ext_inv Netty_ext_quoted q = (\<exists>e body. soundness_chunk_ext_eqpart e \<and> soundness_chunk_line_qbody body \<and> q = e @ [CHR 0x22] @ body)\<close>
| \<open>soundness_chunk_ext_inv Netty_ext_escape q = (\<exists>e body. soundness_chunk_ext_eqpart e \<and> soundness_chunk_line_qbody body \<and> q = e @ [CHR 0x22] @ body @ [CHR 0x5C])\<close>
| \<open>soundness_chunk_ext_inv Netty_ext_quoted_end q = (\<exists>e body. soundness_chunk_ext_eqpart e \<and> soundness_chunk_line_qbody body \<and> q = e @ [CHR 0x22] @ body @ [CHR 0x22])\<close>
| \<open>soundness_chunk_ext_inv Netty_ext_value_end q = (\<exists>r w. r \<in> lang chunk_ext \<and> list_all ows_octet w \<and> q = r @ w)\<close>

lemma soundness_chunk_line_chunk_ext_Nil: \<open>[] \<in> lang chunk_ext\<close>
  unfolding chunk_ext_eq_Star by (rule lang_Star_Nil)

lemma soundness_chunk_ext_head_ok: \<open>soundness_chunk_ext_head r \<Longrightarrow> r \<in> lang chunk_ext\<close>
proof -
  assume \<open>soundness_chunk_ext_head r\<close>
  then obtain x b b2 n where h: \<open>x \<in> lang chunk_ext\<close> \<open>list_all ows_octet b\<close> \<open>list_all ows_octet b2\<close> \<open>n \<noteq> []\<close> \<open>list_all soundness_chunk_ext_tchar n\<close> \<open>r = x @ b @ [CHR 0x3B] @ b2 @ n\<close>
    unfolding soundness_chunk_ext_head_def by blast
  have \<open>n \<in> lang token\<close> using h(4,5) soundness_chunk_line_lang_token by blast
  then have \<open>soundness_chunk_ext_item (b @ [CHR 0x3B] @ b2 @ n @ [])\<close>
    unfolding soundness_chunk_ext_item_def soundness_chunk_ext_value_part_def using h(2,3) by blast
  then show ?thesis using soundness_chunk_line_lang_chunk_ext_append_item[OF h(1)] h(6) by simp
qed

lemma soundness_chunk_ext_eqpart_value_ok: \<open>soundness_chunk_ext_eqpart e \<Longrightarrow> v \<in> lang chunk_ext_val \<Longrightarrow> e @ v \<in> lang chunk_ext\<close>
proof -
  assume \<open>soundness_chunk_ext_eqpart e\<close> \<open>v \<in> lang chunk_ext_val\<close>
  then obtain h b3 b4 where e: \<open>soundness_chunk_ext_head h\<close> \<open>list_all ows_octet b3\<close> \<open>list_all ows_octet b4\<close> \<open>e = h @ b3 @ [CHR 0x3D] @ b4\<close>
    unfolding soundness_chunk_ext_eqpart_def by blast
  from e(1) obtain x b b2 n where h: \<open>x \<in> lang chunk_ext\<close> \<open>list_all ows_octet b\<close> \<open>list_all ows_octet b2\<close> \<open>n \<noteq> []\<close> \<open>list_all soundness_chunk_ext_tchar n\<close> \<open>h = x @ b @ [CHR 0x3B] @ b2 @ n\<close>
    unfolding soundness_chunk_ext_head_def by blast
  have \<open>n \<in> lang token\<close> using h(4,5) soundness_chunk_line_lang_token by blast
  moreover have \<open>soundness_chunk_ext_value_part (b3 @ [CHR 0x3D] @ b4 @ v)\<close>
    unfolding soundness_chunk_ext_value_part_def using e(2,3) \<open>v \<in> lang chunk_ext_val\<close> by blast
  ultimately have \<open>soundness_chunk_ext_item (b @ [CHR 0x3B] @ b2 @ n @ (b3 @ [CHR 0x3D] @ b4 @ v))\<close>
    unfolding soundness_chunk_ext_item_def using h(2,3) by blast
  then show ?thesis using soundness_chunk_line_lang_chunk_ext_append_item[OF h(1)] h(6) e(4) by simp
qed

lemma soundness_chunk_ext_eqpart_token_ok: \<open>soundness_chunk_ext_eqpart e \<Longrightarrow> v \<noteq> [] \<Longrightarrow> list_all soundness_chunk_ext_tchar v \<Longrightarrow> e @ v \<in> lang chunk_ext\<close>
  by (rule soundness_chunk_ext_eqpart_value_ok) (simp_all add: soundness_chunk_line_lang_chunk_ext_val soundness_chunk_line_lang_token)

lemma soundness_chunk_ext_eqpart_quoted_ok: \<open>soundness_chunk_ext_eqpart e \<Longrightarrow> soundness_chunk_line_qbody body \<Longrightarrow> e @ [CHR 0x22] @ body @ [CHR 0x22] \<in> lang chunk_ext\<close>
  using soundness_chunk_ext_eqpart_value_ok[of e \<open>CHR 0x22 # body @ [CHR 0x22]\<close>] by (simp add: soundness_chunk_line_lang_chunk_ext_val)

lemma soundness_chunk_ext_inv_step_semi:
  assumes \<open>soundness_chunk_ext_inv Netty_ext_semi q\<close> \<open>soundness_chunk_ext_step Netty_ext_semi c = Some t\<close>
  shows \<open>soundness_chunk_ext_inv t (q @ [c])\<close>
proof -
  from assms(1) obtain x b b2 where q: \<open>x \<in> lang chunk_ext\<close> \<open>list_all ows_octet b\<close> \<open>list_all ows_octet b2\<close> \<open>q = x @ b @ [CHR 0x3B] @ b2\<close> by auto
  from assms(2) consider (ows) \<open>ows_octet c\<close> \<open>t = Netty_ext_semi\<close> | (tchar) \<open>\<not> ows_octet c\<close> \<open>soundness_chunk_ext_tchar c\<close> \<open>t = Netty_ext_name\<close>
    by (auto simp: soundness_chunk_line_step_semi split: if_splits)
  then show ?thesis
  proof cases
    case ows
    show ?thesis unfolding ows(2) soundness_chunk_ext_inv.simps
      by (rule exI[of _ x], rule exI[of _ b], rule exI[of _ \<open>b2 @ [c]\<close>], use q ows in simp)
  next
    case tchar
    show ?thesis unfolding tchar(3) soundness_chunk_ext_inv.simps soundness_chunk_ext_head_def
      by (rule exI[of _ x], rule exI[of _ b], rule exI[of _ b2], rule exI[of _ \<open>[c]\<close>], use q tchar in simp)
  qed
qed

lemma soundness_chunk_ext_inv_step_name:
  assumes \<open>soundness_chunk_ext_inv Netty_ext_name q\<close> \<open>soundness_chunk_ext_step Netty_ext_name c = Some t\<close>
  shows \<open>soundness_chunk_ext_inv t (q @ [c])\<close>
proof -
  from assms(1) obtain x b b2 n where q: \<open>x \<in> lang chunk_ext\<close> \<open>list_all ows_octet b\<close> \<open>list_all ows_octet b2\<close> \<open>n \<noteq> []\<close> \<open>list_all soundness_chunk_ext_tchar n\<close>
      \<open>q = x @ b @ [CHR 0x3B] @ b2 @ n\<close> unfolding soundness_chunk_ext_inv.simps soundness_chunk_ext_head_def by blast
  have head: \<open>soundness_chunk_ext_head q\<close> using assms(1) by simp
  from assms(2) consider
      (tchar) \<open>soundness_chunk_ext_tchar c\<close> \<open>t = Netty_ext_name\<close>
    | (ows) \<open>\<not> soundness_chunk_ext_tchar c\<close> \<open>ows_octet c\<close> \<open>t = Netty_ext_name_end\<close>
    | (eq) \<open>\<not> soundness_chunk_ext_tchar c\<close> \<open>\<not> ows_octet c\<close> \<open>c = CHR 0x3D\<close> \<open>t = Netty_ext_eq\<close>
    | (semi) \<open>\<not> soundness_chunk_ext_tchar c\<close> \<open>\<not> ows_octet c\<close> \<open>c \<noteq> CHR 0x3D\<close> \<open>c = CHR 0x3B\<close> \<open>t = Netty_ext_semi\<close>
    by (auto simp: soundness_chunk_line_step_name split: if_splits)
  then show ?thesis
  proof cases
    case tchar
    show ?thesis unfolding tchar(2) soundness_chunk_ext_inv.simps soundness_chunk_ext_head_def
      by (rule exI[of _ x], rule exI[of _ b], rule exI[of _ b2], rule exI[of _ \<open>n @ [c]\<close>], use q tchar in simp)
  next
    case ows
    show ?thesis unfolding ows(3) soundness_chunk_ext_inv.simps
      by (rule exI[of _ q], rule exI[of _ \<open>[c]\<close>], use head ows in simp)
  next
    case eq
    show ?thesis unfolding eq(4) soundness_chunk_ext_inv.simps soundness_chunk_ext_eqpart_def
      by (rule exI[of _ q], rule exI[of _ \<open>[]\<close>], rule exI[of _ \<open>[]\<close>], use head eq in simp)
  next
    case semi
    show ?thesis unfolding semi(5) soundness_chunk_ext_inv.simps
      by (rule exI[of _ q], rule exI[of _ \<open>[]\<close>], rule exI[of _ \<open>[]\<close>], use soundness_chunk_ext_head_ok[OF head] semi in simp)
  qed
qed

lemma soundness_chunk_ext_inv_step_name_end:
  assumes \<open>soundness_chunk_ext_inv Netty_ext_name_end q\<close> \<open>soundness_chunk_ext_step Netty_ext_name_end c = Some t\<close>
  shows \<open>soundness_chunk_ext_inv t (q @ [c])\<close>
proof -
  from assms(1) obtain r w where q: \<open>soundness_chunk_ext_head r\<close> \<open>list_all ows_octet w\<close> \<open>q = r @ w\<close> by auto
  from assms(2) consider
      (ows) \<open>ows_octet c\<close> \<open>t = Netty_ext_name_end\<close>
    | (eq) \<open>\<not> ows_octet c\<close> \<open>c = CHR 0x3D\<close> \<open>t = Netty_ext_eq\<close>
    | (semi) \<open>\<not> ows_octet c\<close> \<open>c \<noteq> CHR 0x3D\<close> \<open>c = CHR 0x3B\<close> \<open>t = Netty_ext_semi\<close>
    by (auto simp: soundness_chunk_line_step_name_end split: if_splits)
  then show ?thesis
  proof cases
    case ows
    show ?thesis unfolding ows(2) soundness_chunk_ext_inv.simps
      by (rule exI[of _ r], rule exI[of _ \<open>w @ [c]\<close>], use q ows in simp)
  next
    case eq
    show ?thesis unfolding eq(3) soundness_chunk_ext_inv.simps soundness_chunk_ext_eqpart_def
      by (rule exI[of _ r], rule exI[of _ w], rule exI[of _ \<open>[]\<close>], use q eq in simp)
  next
    case semi
    show ?thesis unfolding semi(4) soundness_chunk_ext_inv.simps
      by (rule exI[of _ r], rule exI[of _ w], rule exI[of _ \<open>[]\<close>], use q soundness_chunk_ext_head_ok[OF q(1)] semi in simp)
  qed
qed

lemma soundness_chunk_ext_inv_step_eq:
  assumes \<open>soundness_chunk_ext_inv Netty_ext_eq q\<close> \<open>soundness_chunk_ext_step Netty_ext_eq c = Some t\<close>
  shows \<open>soundness_chunk_ext_inv t (q @ [c])\<close>
proof -
  from assms(1) obtain h b3 b4 where q: \<open>soundness_chunk_ext_head h\<close> \<open>list_all ows_octet b3\<close> \<open>list_all ows_octet b4\<close> \<open>q = h @ b3 @ [CHR 0x3D] @ b4\<close>
    unfolding soundness_chunk_ext_inv.simps soundness_chunk_ext_eqpart_def by blast
  have eqp: \<open>soundness_chunk_ext_eqpart q\<close> using assms(1) by simp
  from assms(2) consider
      (ows) \<open>ows_octet c\<close> \<open>t = Netty_ext_eq\<close>
    | (tchar) \<open>\<not> ows_octet c\<close> \<open>soundness_chunk_ext_tchar c\<close> \<open>t = Netty_ext_token\<close>
    | (dq) \<open>\<not> ows_octet c\<close> \<open>\<not> soundness_chunk_ext_tchar c\<close> \<open>c = CHR 0x22\<close> \<open>t = Netty_ext_quoted\<close>
    by (auto simp: soundness_chunk_line_step_eq split: if_splits)
  then show ?thesis
  proof cases
    case ows
    show ?thesis unfolding ows(2) soundness_chunk_ext_inv.simps soundness_chunk_ext_eqpart_def
      by (rule exI[of _ h], rule exI[of _ b3], rule exI[of _ \<open>b4 @ [c]\<close>], use q ows in simp)
  next
    case tchar
    show ?thesis unfolding tchar(3) soundness_chunk_ext_inv.simps
      by (rule exI[of _ q], rule exI[of _ \<open>[c]\<close>], use eqp tchar in simp)
  next
    case dq
    show ?thesis unfolding dq(4) soundness_chunk_ext_inv.simps
      by (rule exI[of _ q], rule exI[of _ \<open>[]\<close>], use eqp dq es_qbody_nil in simp)
  qed
qed

lemma soundness_chunk_ext_inv_step_token:
  assumes \<open>soundness_chunk_ext_inv Netty_ext_token q\<close> \<open>soundness_chunk_ext_step Netty_ext_token c = Some t\<close>
  shows \<open>soundness_chunk_ext_inv t (q @ [c])\<close>
proof -
  from assms(1) obtain e v where q: \<open>soundness_chunk_ext_eqpart e\<close> \<open>v \<noteq> []\<close> \<open>list_all soundness_chunk_ext_tchar v\<close> \<open>q = e @ v\<close> by auto
  have ok: \<open>q \<in> lang chunk_ext\<close> using q soundness_chunk_ext_eqpart_token_ok by blast
  from assms(2) consider
      (tchar) \<open>soundness_chunk_ext_tchar c\<close> \<open>t = Netty_ext_token\<close>
    | (ows) \<open>\<not> soundness_chunk_ext_tchar c\<close> \<open>ows_octet c\<close> \<open>t = Netty_ext_value_end\<close>
    | (semi) \<open>\<not> soundness_chunk_ext_tchar c\<close> \<open>\<not> ows_octet c\<close> \<open>c = CHR 0x3B\<close> \<open>t = Netty_ext_semi\<close>
    by (auto simp: soundness_chunk_line_step_token split: if_splits)
  then show ?thesis
  proof cases
    case tchar
    show ?thesis unfolding tchar(2) soundness_chunk_ext_inv.simps
      by (rule exI[of _ e], rule exI[of _ \<open>v @ [c]\<close>], use q tchar in simp)
  next
    case ows
    show ?thesis unfolding ows(3) soundness_chunk_ext_inv.simps
      by (rule exI[of _ q], rule exI[of _ \<open>[c]\<close>], use ok ows in simp)
  next
    case semi
    show ?thesis unfolding semi(4) soundness_chunk_ext_inv.simps
      by (rule exI[of _ q], rule exI[of _ \<open>[]\<close>], rule exI[of _ \<open>[]\<close>], use ok semi in simp)
  qed
qed

lemma soundness_chunk_ext_inv_step_quoted:
  assumes \<open>soundness_chunk_ext_inv Netty_ext_quoted q\<close> \<open>soundness_chunk_ext_step Netty_ext_quoted c = Some t\<close>
  shows \<open>soundness_chunk_ext_inv t (q @ [c])\<close>
proof -
  from assms(1) obtain e body where q: \<open>soundness_chunk_ext_eqpart e\<close> \<open>soundness_chunk_line_qbody body\<close> \<open>q = e @ [CHR 0x22] @ body\<close> by auto
  from assms(2) consider
      (char) \<open>soundness_chunk_ext_qdtext c\<close> \<open>t = Netty_ext_quoted\<close>
    | (esc) \<open>\<not> soundness_chunk_ext_qdtext c\<close> \<open>c = CHR 0x5C\<close> \<open>t = Netty_ext_escape\<close>
    | (close) \<open>\<not> soundness_chunk_ext_qdtext c\<close> \<open>c \<noteq> CHR 0x5C\<close> \<open>c = CHR 0x22\<close> \<open>t = Netty_ext_quoted_end\<close>
    by (auto simp: soundness_chunk_line_step_quoted split: if_splits)
  then show ?thesis
  proof cases
    case char
    show ?thesis unfolding char(2) soundness_chunk_ext_inv.simps
      by (rule exI[of _ e], rule exI[of _ \<open>body @ [c]\<close>], use q char soundness_chunk_line_qbody_snoc_char in simp)
  next
    case esc
    show ?thesis unfolding esc(3) soundness_chunk_ext_inv.simps
      by (rule exI[of _ e], rule exI[of _ body], use q esc in simp)
  next
    case close
    show ?thesis unfolding close(4) soundness_chunk_ext_inv.simps
      by (rule exI[of _ e], rule exI[of _ body], use q close in simp)
  qed
qed

lemma soundness_chunk_ext_inv_step_escape:
  assumes \<open>soundness_chunk_ext_inv Netty_ext_escape q\<close> \<open>soundness_chunk_ext_step Netty_ext_escape c = Some t\<close>
  shows \<open>soundness_chunk_ext_inv t (q @ [c])\<close>
proof -
  from assms(1) obtain e body where q: \<open>soundness_chunk_ext_eqpart e\<close> \<open>soundness_chunk_line_qbody body\<close> \<open>q = e @ [CHR 0x22] @ body @ [CHR 0x5C]\<close> by auto
  from assms(2) have c: \<open>soundness_chunk_ext_escapable c\<close> \<open>t = Netty_ext_quoted\<close> by (auto simp: soundness_chunk_line_step_escape split: if_splits)
  show ?thesis unfolding c(2) soundness_chunk_ext_inv.simps
    by (rule exI[of _ e], rule exI[of _ \<open>body @ [CHR 0x5C, c]\<close>], use q c soundness_chunk_line_qbody_snoc_pair in simp)
qed

lemma soundness_chunk_ext_inv_step_quoted_end:
  assumes \<open>soundness_chunk_ext_inv Netty_ext_quoted_end q\<close> \<open>soundness_chunk_ext_step Netty_ext_quoted_end c = Some t\<close>
  shows \<open>soundness_chunk_ext_inv t (q @ [c])\<close>
proof -
  from assms(1) obtain e body where q: \<open>soundness_chunk_ext_eqpart e\<close> \<open>soundness_chunk_line_qbody body\<close> \<open>q = e @ [CHR 0x22] @ body @ [CHR 0x22]\<close> by auto
  have ok: \<open>q \<in> lang chunk_ext\<close> using q soundness_chunk_ext_eqpart_quoted_ok by blast
  from assms(2) consider
      (ows) \<open>ows_octet c\<close> \<open>t = Netty_ext_value_end\<close>
    | (semi) \<open>\<not> ows_octet c\<close> \<open>c = CHR 0x3B\<close> \<open>t = Netty_ext_semi\<close>
    by (auto simp: soundness_chunk_line_step_quoted_end split: if_splits)
  then show ?thesis
  proof cases
    case ows
    show ?thesis unfolding ows(2) soundness_chunk_ext_inv.simps
      by (rule exI[of _ q], rule exI[of _ \<open>[c]\<close>], use ok ows in simp)
  next
    case semi
    show ?thesis unfolding semi(3) soundness_chunk_ext_inv.simps
      by (rule exI[of _ q], rule exI[of _ \<open>[]\<close>], rule exI[of _ \<open>[]\<close>], use ok semi in simp)
  qed
qed

lemma soundness_chunk_ext_inv_step_value_end:
  assumes \<open>soundness_chunk_ext_inv Netty_ext_value_end q\<close> \<open>soundness_chunk_ext_step Netty_ext_value_end c = Some t\<close>
  shows \<open>soundness_chunk_ext_inv t (q @ [c])\<close>
proof -
  from assms(1) obtain r w where q: \<open>r \<in> lang chunk_ext\<close> \<open>list_all ows_octet w\<close> \<open>q = r @ w\<close> by auto
  from assms(2) consider
      (ows) \<open>ows_octet c\<close> \<open>t = Netty_ext_value_end\<close>
    | (semi) \<open>\<not> ows_octet c\<close> \<open>c = CHR 0x3B\<close> \<open>t = Netty_ext_semi\<close>
    by (auto simp: soundness_chunk_line_step_value_end split: if_splits)
  then show ?thesis
  proof cases
    case ows
    show ?thesis unfolding ows(2) soundness_chunk_ext_inv.simps
      by (rule exI[of _ r], rule exI[of _ \<open>w @ [c]\<close>], use q ows in simp)
  next
    case semi
    show ?thesis unfolding semi(3) soundness_chunk_ext_inv.simps
      by (rule exI[of _ r], rule exI[of _ w], rule exI[of _ \<open>[]\<close>], use q semi in simp)
  qed
qed

lemma soundness_chunk_ext_inv_step:
  assumes \<open>soundness_chunk_ext_inv s q\<close> \<open>soundness_chunk_ext_step s c = Some t\<close>
  shows \<open>soundness_chunk_ext_inv t (q @ [c])\<close>
proof (cases s)
  case Netty_ext_size
  then show ?thesis using assms by simp
next
  case Netty_ext_semi
  with assms have h: \<open>soundness_chunk_ext_inv Netty_ext_semi q\<close> \<open>soundness_chunk_ext_step Netty_ext_semi c = Some t\<close> by simp_all
  show ?thesis by (rule soundness_chunk_ext_inv_step_semi[OF h])
next
  case Netty_ext_name
  with assms have h: \<open>soundness_chunk_ext_inv Netty_ext_name q\<close> \<open>soundness_chunk_ext_step Netty_ext_name c = Some t\<close> by simp_all
  show ?thesis by (rule soundness_chunk_ext_inv_step_name[OF h])
next
  case Netty_ext_name_end
  with assms have h: \<open>soundness_chunk_ext_inv Netty_ext_name_end q\<close> \<open>soundness_chunk_ext_step Netty_ext_name_end c = Some t\<close> by simp_all
  show ?thesis by (rule soundness_chunk_ext_inv_step_name_end[OF h])
next
  case Netty_ext_eq
  with assms have h: \<open>soundness_chunk_ext_inv Netty_ext_eq q\<close> \<open>soundness_chunk_ext_step Netty_ext_eq c = Some t\<close> by simp_all
  show ?thesis by (rule soundness_chunk_ext_inv_step_eq[OF h])
next
  case Netty_ext_token
  with assms have h: \<open>soundness_chunk_ext_inv Netty_ext_token q\<close> \<open>soundness_chunk_ext_step Netty_ext_token c = Some t\<close> by simp_all
  show ?thesis by (rule soundness_chunk_ext_inv_step_token[OF h])
next
  case Netty_ext_quoted
  with assms have h: \<open>soundness_chunk_ext_inv Netty_ext_quoted q\<close> \<open>soundness_chunk_ext_step Netty_ext_quoted c = Some t\<close> by simp_all
  show ?thesis by (rule soundness_chunk_ext_inv_step_quoted[OF h])
next
  case Netty_ext_escape
  with assms have h: \<open>soundness_chunk_ext_inv Netty_ext_escape q\<close> \<open>soundness_chunk_ext_step Netty_ext_escape c = Some t\<close> by simp_all
  show ?thesis by (rule soundness_chunk_ext_inv_step_escape[OF h])
next
  case Netty_ext_quoted_end
  with assms have h: \<open>soundness_chunk_ext_inv Netty_ext_quoted_end q\<close> \<open>soundness_chunk_ext_step Netty_ext_quoted_end c = Some t\<close> by simp_all
  show ?thesis by (rule soundness_chunk_ext_inv_step_quoted_end[OF h])
next
  case Netty_ext_value_end
  with assms have h: \<open>soundness_chunk_ext_inv Netty_ext_value_end q\<close> \<open>soundness_chunk_ext_step Netty_ext_value_end c = Some t\<close> by simp_all
  show ?thesis by (rule soundness_chunk_ext_inv_step_value_end[OF h])
qed

lemma soundness_chunk_ext_run_ows_size: \<open>list_all ows_octet ws \<Longrightarrow> soundness_chunk_ext_run ws Netty_ext_size = Some Netty_ext_size\<close>
  by (induction ws) (simp_all add: soundness_chunk_line_step_size)

lemma soundness_chunk_ext_step_size_semicolon: \<open>soundness_chunk_ext_step Netty_ext_size (CHR 0x3B) = Some Netty_ext_semi\<close>
  by (simp add: soundness_chunk_line_step_size) eval

lemma soundness_chunk_ext_run_to_first_semicolon: \<open>list_all ows_octet ws \<Longrightarrow> soundness_chunk_ext_run (ws @ [CHR 0x3B]) Netty_ext_size = Some Netty_ext_semi\<close>
  by (simp add: soundness_chunk_ext_run_append soundness_chunk_ext_run_ows_size soundness_chunk_ext_step_size_semicolon)

lemma soundness_chunk_ext_run_invariant:
  assumes \<open>list_all ows_octet ws\<close>
  shows \<open>soundness_chunk_ext_run (ws @ CHR 0x3B # r) Netty_ext_size = Some t \<Longrightarrow> soundness_chunk_ext_inv t (ws @ CHR 0x3B # r)\<close>
proof (induction r arbitrary: t rule: rev_induct)
  case Nil
  have t: \<open>t = Netty_ext_semi\<close> using Nil soundness_chunk_ext_run_to_first_semicolon[OF assms] by simp
  show ?case unfolding t soundness_chunk_ext_inv.simps
    by (rule exI[of _ \<open>[]\<close>], rule exI[of _ ws], rule exI[of _ \<open>[]\<close>], use soundness_chunk_line_chunk_ext_Nil assms in simp)
next
  case (snoc c r)
  have eq: \<open>ws @ CHR 0x3B # (r @ [c]) = (ws @ CHR 0x3B # r) @ [c]\<close> by simp
  from snoc.prems obtain t' where t': \<open>soundness_chunk_ext_run (ws @ CHR 0x3B # r) Netty_ext_size = Some t'\<close> \<open>soundness_chunk_ext_step t' c = Some t\<close>
    unfolding eq soundness_chunk_ext_run_snoc by (auto split: option.splits)
  from snoc.IH[OF t'(1)] t'(2) show ?case unfolding eq by (rule soundness_chunk_ext_inv_step)
qed

lemma soundness_chunk_ext_inv_accepting_is_chunk_ext:
  assumes \<open>soundness_chunk_ext_inv t q\<close> \<open>netty_chunk_ext_accepting t\<close>
  shows \<open>q \<in> lang chunk_ext\<close>
proof (cases t)
  case Netty_ext_name
  then show ?thesis using assms(1) soundness_chunk_ext_head_ok by simp
next
  case Netty_ext_token
  then obtain e v where \<open>soundness_chunk_ext_eqpart e\<close> \<open>v \<noteq> []\<close> \<open>list_all soundness_chunk_ext_tchar v\<close> \<open>q = e @ v\<close> using assms(1) by auto
  then show ?thesis using soundness_chunk_ext_eqpart_token_ok by blast
next
  case Netty_ext_quoted_end
  then obtain e body where \<open>soundness_chunk_ext_eqpart e\<close> \<open>soundness_chunk_line_qbody body\<close> \<open>q = e @ [CHR 0x22] @ body @ [CHR 0x22]\<close> using assms(1) by auto
  then show ?thesis using soundness_chunk_ext_eqpart_quoted_ok by blast
qed (use assms in \<open>auto simp: netty_chunk_ext_accepting_def\<close>)

theorem soundness_chunk_ext_automaton_sound:
  assumes \<open>list_all ows_octet ws\<close> \<open>soundness_chunk_ext_run (ws @ CHR 0x3B # r) Netty_ext_size = Some t\<close> \<open>netty_chunk_ext_accepting t\<close>
  shows \<open>ws @ CHR 0x3B # r \<in> lang chunk_ext\<close>
  using soundness_chunk_ext_run_invariant[OF assms(1,2)] assms(3) soundness_chunk_ext_inv_accepting_is_chunk_ext by blast


section \<open>5. Completeness: every @{const chunk_ext} is accepted\<close>

text \<open>
  The states in which an item (or the chunk-size) has ended and whitespace or a semicolon may follow are the @{text pre} states. Reading whitespace keeps the run in the pre states, and a semicolon takes any of them to @{text Netty_ext_semi}.
\<close>

definition soundness_chunk_ext_pre :: \<open>netty_chunk_ext_state \<Rightarrow> bool\<close> where
  \<open>soundness_chunk_ext_pre s = (s \<in> {Netty_ext_size, Netty_ext_name, Netty_ext_name_end, Netty_ext_token, Netty_ext_quoted_end, Netty_ext_value_end})\<close>

lemma soundness_chunk_line_tchar_not_ows: \<open>soundness_chunk_ext_tchar c \<Longrightarrow> \<not> ows_octet c\<close>
proof -
  have \<open>\<forall>c. soundness_chunk_ext_tchar c \<longrightarrow> \<not> ows_octet c\<close> unfolding soundness_chunk_ext_tchar_def ows_octet_def by eval
  then show \<open>soundness_chunk_ext_tchar c \<Longrightarrow> \<not> ows_octet c\<close> by blast
qed

lemma soundness_chunk_line_qdtext_not_special: \<open>soundness_chunk_ext_qdtext c \<Longrightarrow> c \<noteq> CHR 0x5C \<and> c \<noteq> CHR 0x22\<close>
proof -
  have \<open>\<forall>c. soundness_chunk_ext_qdtext c \<longrightarrow> c \<noteq> CHR 0x5C \<and> c \<noteq> CHR 0x22\<close> unfolding soundness_chunk_ext_qdtext_def by eval
  then show \<open>soundness_chunk_ext_qdtext c \<Longrightarrow> c \<noteq> CHR 0x5C \<and> c \<noteq> CHR 0x22\<close> by blast
qed

lemma soundness_chunk_line_semicolon_class: \<open>\<not> soundness_chunk_ext_tchar (CHR 0x3B)\<close> \<open>\<not> ows_octet (CHR 0x3B)\<close>
  unfolding soundness_chunk_ext_tchar_def ows_octet_def by eval+

lemma soundness_chunk_line_equals_class: \<open>\<not> soundness_chunk_ext_tchar (CHR 0x3D)\<close> \<open>\<not> ows_octet (CHR 0x3D)\<close>
  unfolding soundness_chunk_ext_tchar_def ows_octet_def by eval+

lemma soundness_chunk_line_dquote_class: \<open>\<not> soundness_chunk_ext_tchar (CHR 0x22)\<close> \<open>\<not> ows_octet (CHR 0x22)\<close> \<open>\<not> soundness_chunk_ext_qdtext (CHR 0x22)\<close> \<open>\<not> soundness_chunk_ext_qdtext (CHR 0x5C)\<close>
  unfolding soundness_chunk_ext_tchar_def ows_octet_def soundness_chunk_ext_qdtext_def by eval+

lemma soundness_chunk_ext_run_ows_pre: \<open>list_all ows_octet w \<Longrightarrow> soundness_chunk_ext_pre s \<Longrightarrow> \<exists>t. soundness_chunk_ext_run w s = Some t \<and> soundness_chunk_ext_pre t\<close>
proof (induction w arbitrary: s)
  case Nil
  then show ?case by simp
next
  case (Cons c w)
  then have c: \<open>ows_octet c\<close> and w: \<open>list_all ows_octet w\<close> by simp_all
  have nt: \<open>\<not> soundness_chunk_ext_tchar c\<close> using c soundness_chunk_line_tchar_not_ows by blast
  from Cons.prems(2) obtain s' where \<open>soundness_chunk_ext_step s c = Some s'\<close> \<open>soundness_chunk_ext_pre s'\<close>
    using c nt by (auto simp: soundness_chunk_ext_pre_def soundness_chunk_line_step_rules)
  then show ?case using Cons.IH[OF w] by simp
qed

lemma soundness_chunk_ext_step_semicolon_from_pre:
  assumes \<open>soundness_chunk_ext_pre s\<close>
  shows \<open>soundness_chunk_ext_step s (CHR 0x3B) = Some Netty_ext_semi\<close>
proof (cases \<open>s = Netty_ext_size\<close>)
  case True
  then show ?thesis using soundness_chunk_ext_step_size_semicolon by simp
next
  case False
  then show ?thesis using assms by (auto simp: soundness_chunk_ext_pre_def soundness_chunk_line_step_rules soundness_chunk_line_semicolon_class)
qed

lemma soundness_chunk_ext_run_ows_semicolon: \<open>list_all ows_octet b \<Longrightarrow> soundness_chunk_ext_pre s \<Longrightarrow> soundness_chunk_ext_run (b @ CHR 0x3B # r) s = soundness_chunk_ext_run r Netty_ext_semi\<close>
  using soundness_chunk_ext_run_ows_pre[of b s] by (auto simp: soundness_chunk_ext_run_append soundness_chunk_ext_step_semicolon_from_pre)

lemma soundness_chunk_ext_run_ows_semi_state: \<open>list_all ows_octet b \<Longrightarrow> soundness_chunk_ext_run b Netty_ext_semi = Some Netty_ext_semi\<close>
  by (induction b) (simp_all add: soundness_chunk_line_step_semi)

lemma soundness_chunk_ext_run_name_loop: \<open>list_all soundness_chunk_ext_tchar n \<Longrightarrow> soundness_chunk_ext_run n Netty_ext_name = Some Netty_ext_name\<close>
  by (induction n) (simp_all add: soundness_chunk_line_step_name)

lemma soundness_chunk_ext_run_token_loop: \<open>list_all soundness_chunk_ext_tchar n \<Longrightarrow> soundness_chunk_ext_run n Netty_ext_token = Some Netty_ext_token\<close>
  by (induction n) (simp_all add: soundness_chunk_line_step_token)

lemma soundness_chunk_ext_run_name_from_semi:
  assumes \<open>n \<noteq> []\<close> \<open>list_all soundness_chunk_ext_tchar n\<close>
  shows \<open>soundness_chunk_ext_run n Netty_ext_semi = Some Netty_ext_name\<close>
proof (cases n)
  case Nil
  then show ?thesis using assms by simp
next
  case (Cons c n')
  from assms(2) have \<open>soundness_chunk_ext_tchar c\<close> \<open>list_all soundness_chunk_ext_tchar n'\<close> using Cons by simp_all
  then show ?thesis using Cons by (simp add: soundness_chunk_line_step_semi soundness_chunk_line_tchar_not_ows soundness_chunk_ext_run_name_loop)
qed

lemma soundness_chunk_ext_run_equals_from_name_end: \<open>list_all ows_octet b \<Longrightarrow> soundness_chunk_ext_run (b @ [CHR 0x3D]) Netty_ext_name_end = Some Netty_ext_eq\<close>
  by (induction b) (simp_all add: soundness_chunk_line_step_name_end soundness_chunk_line_equals_class)

lemma soundness_chunk_ext_run_equals_from_name:
  assumes \<open>list_all ows_octet b3\<close>
  shows \<open>soundness_chunk_ext_run (b3 @ [CHR 0x3D]) Netty_ext_name = Some Netty_ext_eq\<close>
proof (cases b3)
  case Nil
  then show ?thesis by (simp add: soundness_chunk_line_step_name soundness_chunk_line_equals_class)
next
  case (Cons c b)
  from assms have \<open>ows_octet c\<close> \<open>list_all ows_octet b\<close> using Cons by simp_all
  then have \<open>\<not> soundness_chunk_ext_tchar c\<close> using soundness_chunk_line_tchar_not_ows by blast
  then show ?thesis using Cons \<open>ows_octet c\<close> \<open>list_all ows_octet b\<close> by (simp add: soundness_chunk_line_step_name soundness_chunk_ext_run_equals_from_name_end)
qed

lemma soundness_chunk_ext_run_eq_loop: \<open>list_all ows_octet b4 \<Longrightarrow> soundness_chunk_ext_run b4 Netty_ext_eq = Some Netty_ext_eq\<close>
  by (induction b4) (simp_all add: soundness_chunk_line_step_eq)

lemma soundness_chunk_ext_run_token_from_eq:
  assumes \<open>v \<noteq> []\<close> \<open>list_all soundness_chunk_ext_tchar v\<close>
  shows \<open>soundness_chunk_ext_run v Netty_ext_eq = Some Netty_ext_token\<close>
proof (cases v)
  case Nil
  then show ?thesis using assms by simp
next
  case (Cons c v')
  from assms(2) have \<open>soundness_chunk_ext_tchar c\<close> \<open>list_all soundness_chunk_ext_tchar v'\<close> using Cons by simp_all
  then show ?thesis using Cons by (simp add: soundness_chunk_line_step_eq soundness_chunk_line_tchar_not_ows soundness_chunk_ext_run_token_loop)
qed

lemma soundness_chunk_ext_run_quoted_body: \<open>soundness_chunk_line_qbody body \<Longrightarrow> soundness_chunk_ext_run body Netty_ext_quoted = Some Netty_ext_quoted\<close>
  by (induction rule: soundness_chunk_line_qbody.induct) (simp_all add: soundness_chunk_line_step_quoted soundness_chunk_line_step_escape soundness_chunk_line_dquote_class)

lemma soundness_chunk_ext_run_quoted_from_eq: \<open>soundness_chunk_line_qbody body \<Longrightarrow> soundness_chunk_ext_run (CHR 0x22 # body @ [CHR 0x22]) Netty_ext_eq = Some Netty_ext_quoted_end\<close>
  by (simp add: soundness_chunk_line_step_eq soundness_chunk_line_dquote_class soundness_chunk_ext_run_append soundness_chunk_ext_run_quoted_body soundness_chunk_line_step_quoted)

definition soundness_chunk_ext_accepting :: \<open>netty_chunk_ext_state \<Rightarrow> bool\<close> where
  \<open>soundness_chunk_ext_accepting s = (s = Netty_ext_name \<or> s = Netty_ext_token \<or> s = Netty_ext_quoted_end)\<close>

lemma soundness_chunk_ext_run_append_Some: \<open>soundness_chunk_ext_run a s = Some t \<Longrightarrow> soundness_chunk_ext_run (a @ b) s = soundness_chunk_ext_run b t\<close>
  by (simp add: soundness_chunk_ext_run_append)

lemma soundness_chunk_ext_run_item_to_name:
  assumes \<open>list_all ows_octet b\<close> \<open>list_all ows_octet b2\<close> \<open>n \<noteq> []\<close> \<open>list_all soundness_chunk_ext_tchar n\<close> \<open>soundness_chunk_ext_pre s\<close>
  shows \<open>soundness_chunk_ext_run (b @ CHR 0x3B # (b2 @ n @ opt_part)) s = soundness_chunk_ext_run opt_part Netty_ext_name\<close>
proof -
  have \<open>soundness_chunk_ext_run (b @ CHR 0x3B # (b2 @ n @ opt_part)) s = soundness_chunk_ext_run (b2 @ n @ opt_part) Netty_ext_semi\<close>
    by (rule soundness_chunk_ext_run_ows_semicolon[OF assms(1,5)])
  also have \<open>\<dots> = soundness_chunk_ext_run (n @ opt_part) Netty_ext_semi\<close>
    by (rule soundness_chunk_ext_run_append_Some[OF soundness_chunk_ext_run_ows_semi_state[OF assms(2)]])
  also have \<open>\<dots> = soundness_chunk_ext_run opt_part Netty_ext_name\<close>
    by (rule soundness_chunk_ext_run_append_Some[OF soundness_chunk_ext_run_name_from_semi[OF assms(3,4)]])
  finally show ?thesis .
qed

lemma soundness_chunk_ext_run_value_part_to_eq:
  assumes \<open>list_all ows_octet b3\<close>
  shows \<open>soundness_chunk_ext_run (b3 @ CHR 0x3D # (b4 @ v)) Netty_ext_name = soundness_chunk_ext_run (b4 @ v) Netty_ext_eq\<close>
proof -
  have \<open>b3 @ CHR 0x3D # (b4 @ v) = (b3 @ [CHR 0x3D]) @ (b4 @ v)\<close> by simp
  then show ?thesis by (simp only: soundness_chunk_ext_run_append_Some[OF soundness_chunk_ext_run_equals_from_name[OF assms]])
qed

lemma soundness_chunk_ext_run_value_to_end:
  assumes \<open>list_all ows_octet b4\<close> \<open>v \<in> lang chunk_ext_val\<close>
  shows \<open>\<exists>t. soundness_chunk_ext_run (b4 @ v) Netty_ext_eq = Some t \<and> (t = Netty_ext_token \<or> t = Netty_ext_quoted_end)\<close>
proof -
  have b4: \<open>soundness_chunk_ext_run (b4 @ v) Netty_ext_eq = soundness_chunk_ext_run v Netty_ext_eq\<close>
    by (rule soundness_chunk_ext_run_append_Some[OF soundness_chunk_ext_run_eq_loop[OF assms(1)]])
  from assms(2) consider (tok) \<open>v \<in> lang token\<close> | (quo) body where \<open>v = CHR 0x22 # body @ [CHR 0x22]\<close> \<open>soundness_chunk_line_qbody body\<close>
    using soundness_chunk_line_lang_chunk_ext_val by blast
  then show ?thesis
  proof cases
    case tok
    then have \<open>v \<noteq> []\<close> \<open>list_all soundness_chunk_ext_tchar v\<close> using soundness_chunk_line_lang_token by blast+
    then show ?thesis using b4 soundness_chunk_ext_run_token_from_eq by auto
  next
    case quo
    then show ?thesis using b4 soundness_chunk_ext_run_quoted_from_eq by auto
  qed
qed

lemma soundness_chunk_ext_run_item:
  assumes \<open>soundness_chunk_ext_item i\<close> \<open>soundness_chunk_ext_pre s\<close>
  shows \<open>\<exists>t. soundness_chunk_ext_run i s = Some t \<and> soundness_chunk_ext_accepting t\<close>
proof -
  from assms(1) obtain b b2 n opt_part where d: \<open>list_all ows_octet b\<close> \<open>list_all ows_octet b2\<close> \<open>n \<in> lang token\<close> \<open>soundness_chunk_ext_value_part opt_part\<close>
    \<open>i = b @ CHR 0x3B # (b2 @ n @ opt_part)\<close> unfolding soundness_chunk_ext_item_def by auto
  from d(3) have n: \<open>n \<noteq> []\<close> \<open>list_all soundness_chunk_ext_tchar n\<close> using soundness_chunk_line_lang_token by blast+
  have to_name: \<open>soundness_chunk_ext_run i s = soundness_chunk_ext_run opt_part Netty_ext_name\<close>
    unfolding d(5) by (rule soundness_chunk_ext_run_item_to_name[OF d(1,2) n assms(2)])
  from d(4) consider (none) \<open>opt_part = []\<close>
    | (some) b3 b4 v where \<open>list_all ows_octet b3\<close> \<open>list_all ows_octet b4\<close> \<open>v \<in> lang chunk_ext_val\<close> \<open>opt_part = b3 @ CHR 0x3D # (b4 @ v)\<close>
    unfolding soundness_chunk_ext_value_part_def by auto
  then show ?thesis
  proof cases
    case none
    then show ?thesis using to_name by (simp add: soundness_chunk_ext_accepting_def)
  next
    case some
    from soundness_chunk_ext_run_value_to_end[OF some(2,3)]
    obtain t where \<open>soundness_chunk_ext_run (b4 @ v) Netty_ext_eq = Some t\<close> \<open>t = Netty_ext_token \<or> t = Netty_ext_quoted_end\<close> by blast
    then show ?thesis using to_name soundness_chunk_ext_run_value_part_to_eq[OF some(1), of b4 v] some(4) by (auto simp: soundness_chunk_ext_accepting_def)
  qed
qed

lemma soundness_chunk_ext_accepting_pre: \<open>soundness_chunk_ext_accepting s \<Longrightarrow> soundness_chunk_ext_pre s\<close>
  by (auto simp: soundness_chunk_ext_accepting_def soundness_chunk_ext_pre_def)

lemma soundness_chunk_ext_run_items:
  assumes \<open>\<forall>i \<in> set item_list. soundness_chunk_ext_item i\<close> \<open>soundness_chunk_ext_pre s\<close>
  shows \<open>\<exists>t. soundness_chunk_ext_run (concat item_list) s = Some t \<and> soundness_chunk_ext_pre t \<and> (item_list \<noteq> [] \<longrightarrow> soundness_chunk_ext_accepting t)\<close>
  using assms
proof (induction item_list arbitrary: s)
  case Nil
  then show ?case by simp
next
  case (Cons i item_list)
  from soundness_chunk_ext_run_item[of i s] Cons.prems
  obtain t1 where t1: \<open>soundness_chunk_ext_run i s = Some t1\<close> \<open>soundness_chunk_ext_accepting t1\<close> by auto
  from Cons.IH[of t1] Cons.prems soundness_chunk_ext_accepting_pre[OF t1(2)]
  obtain t where \<open>soundness_chunk_ext_run (concat item_list) t1 = Some t\<close> \<open>soundness_chunk_ext_pre t\<close> \<open>item_list \<noteq> [] \<longrightarrow> soundness_chunk_ext_accepting t\<close> by auto
  then show ?case using t1 by (cases item_list) (auto simp: soundness_chunk_ext_run_append)
qed

theorem soundness_chunk_ext_automaton_complete:
  assumes \<open>x \<in> lang chunk_ext\<close> \<open>x \<noteq> []\<close>
  shows \<open>\<exists>t. soundness_chunk_ext_run x Netty_ext_size = Some t \<and> netty_chunk_ext_accepting t\<close>
proof -
  from assms(1) obtain item_list where item_list: \<open>x = concat item_list\<close> \<open>set item_list \<subseteq> lang chunk_ext_item\<close>
    unfolding chunk_ext_eq_Star soundness_chunk_line_lang_Star_iff by blast
  then have \<open>\<forall>i \<in> set item_list. soundness_chunk_ext_item i\<close> using soundness_chunk_line_lang_ext_item by blast
  from soundness_chunk_ext_run_items[OF this, of Netty_ext_size] item_list assms(2)
  show ?thesis by (auto simp: soundness_chunk_ext_pre_def soundness_chunk_ext_accepting_def netty_chunk_ext_accepting_def)
qed

lemma soundness_chunk_line_chunk_ext_starts_with_whitespace_and_semicolon:
  assumes \<open>x \<in> lang chunk_ext\<close> \<open>x \<noteq> []\<close>
  shows \<open>\<exists>ws r. list_all ows_octet ws \<and> x = ws @ CHR 0x3B # r\<close>
proof -
  from assms(1) obtain item_list where item_list: \<open>x = concat item_list\<close> \<open>set item_list \<subseteq> lang chunk_ext_item\<close>
    unfolding chunk_ext_eq_Star soundness_chunk_line_lang_Star_iff by blast
  from item_list(1) assms(2) obtain i is' where \<open>item_list = i # is'\<close> by (cases item_list) auto
  then have \<open>i \<in> lang chunk_ext_item\<close> using item_list(2) by auto
  then obtain b b2 n opt_part where \<open>list_all ows_octet b\<close> \<open>i = b @ CHR 0x3B # (b2 @ n @ opt_part)\<close>
    using soundness_chunk_line_lang_ext_item unfolding soundness_chunk_ext_item_def by auto
  then show ?thesis using item_list(1) \<open>item_list = i # is'\<close> by (auto intro: exI[of _ b])
qed

section \<open>6. The automaton recognises exactly @{const chunk_ext}\<close>

theorem soundness_chunk_ext_automaton_iff_chunk_ext:
  assumes \<open>list_all ows_octet ws\<close>
  shows \<open>(\<exists>t. soundness_chunk_ext_run (ws @ CHR 0x3B # r) Netty_ext_size = Some t \<and> netty_chunk_ext_accepting t) \<longleftrightarrow> ws @ CHR 0x3B # r \<in> lang chunk_ext\<close>
  using soundness_chunk_ext_automaton_sound[OF assms] soundness_chunk_ext_automaton_complete by blast


section \<open>7. The decoder step: chunk-size line with extensions\<close>

text \<open>
  The decoder reads the line @{verbatim \<open>chunk-size [ chunk-ext ]\<close>} in two stages (@{const netty_decode_read_chunk_size}): the extension check (@{const netty_check_chunk_extensions_in},
  AF-08 variant) and then @{const netty_get_chunk_size}. Their conjunction is compared with @{text \<open>chunk-size [ chunk-ext ]\<close>}: the digits, then nothing or a @{const chunk_ext}.
  The first stage does not look at the digits (the automaton's @{text Netty_ext_size} state loops on digits and whitespace), and the second does not look beyond the first semicolon.
\<close>

lemma soundness_chunk_line_hex_digit_code: \<open>netty_decode_hex_nibble (int (octet_code c)) \<noteq> - 1 \<longleftrightarrow> [c] \<in> lang HEXDIG\<close>
proof -
  have \<open>\<forall>c. netty_decode_hex_nibble (int (octet_code c)) \<noteq> - 1 \<longleftrightarrow> [c] \<in> lang HEXDIG\<close> by (simp only: lang_iff_rm) eval
  then show ?thesis by blast
qed

lemma soundness_chunk_ext_run_over_digits:
  assumes \<open>\<forall>c \<in> set digits. [c] \<in> lang HEXDIG\<close>
  shows \<open>soundness_chunk_ext_run (digits @ tail) Netty_ext_size = soundness_chunk_ext_run tail Netty_ext_size\<close>
  using assms by (induction digits) (simp_all add: soundness_chunk_line_step_size soundness_chunk_line_hex_digit_code)

lemma soundness_chunk_line_extension_follows_iff_chunk_ext:
  assumes \<open>list_all ows_octet ws\<close> and that: \<open>\<forall>c \<in> set digits. [c] \<in> lang HEXDIG\<close>
  shows \<open>netty_check_chunk_extensions_assumed_fix_af_08 (netty_bytes_of_string (digits @ ws @ CHR 0x3B # r)) = Netty_returns () \<longleftrightarrow> ws @ CHR 0x3B # r \<in> lang chunk_ext\<close>
proof -
  have \<open>(59::int) \<in> set (netty_bytes_of_string (digits @ ws @ CHR 0x3B # r))\<close>
    unfolding netty_bytes_of_string_def set_map by (rule image_eqI[of _ _ \<open>CHR 0x3B\<close>]) (simp_all add: soundness_chunk_line_netty_byte_semicolon)
  moreover have \<open>netty_chunk_ext_run (netty_bytes_of_string (digits @ ws @ CHR 0x3B # r)) Netty_ext_size = soundness_chunk_ext_run (ws @ CHR 0x3B # r) Netty_ext_size\<close>
    using soundness_chunk_ext_run_over_digits[OF that] by (simp add: soundness_chunk_ext_run_def)
  ultimately show ?thesis using soundness_chunk_ext_automaton_iff_chunk_ext[OF assms(1), of r]
    by (auto simp: netty_check_chunk_extensions_assumed_fix_af_08_def split: option.splits)
qed

theorem soundness_chunk_line_chunk_size_line_with_extensions_iff:
  assumes \<open>digits \<in> lang chunk_size\<close> \<open>soundness_chunk_line_tail_after_digits_ok tail\<close>
  shows \<open>(netty_check_chunk_extensions_assumed_fix_af_08 (netty_bytes_of_string (digits @ tail)) = Netty_returns () \<and>
      netty_get_chunk_size (netty_bytes_of_string (digits @ tail)) = Netty_returns n) \<longleftrightarrow>
    (tail = [] \<or> tail \<in> lang chunk_ext) \<and> int (hex_value digits) \<le> soundness_chunk_line_chunk_size_max \<and> n = int (hex_value digits)\<close>
proof -
  have digits: \<open>\<forall>c \<in> set digits. [c] \<in> lang HEXDIG\<close> using assms(1) by (simp add: lang_chunk_size_iff)
  show ?thesis
  proof (cases \<open>tail = []\<close>)
    case True
    have \<open>\<forall>c \<in> set digits. netty_byte_of_octet c \<noteq> 59\<close> using digits soundness_chunk_line_semicolon_is_not_a_digit soundness_chunk_line_hexdig_agrees_with_hex_nibble(1) by metis
    then have \<open>59 \<notin> set (netty_bytes_of_string digits)\<close> by (auto simp: netty_bytes_of_string_def)
    then show ?thesis using True soundness_chunk_line_chunk_size_line_iff[OF assms] by (simp add: netty_check_chunk_extensions_assumed_fix_af_08_def)
  next
    case nonempty: False
    show ?thesis
    proof (cases \<open>soundness_chunk_line_extension_follows tail\<close>)
      case True
      then obtain ws r where ws: \<open>list_all ows_octet ws\<close> \<open>tail = ws @ CHR 0x3B # r\<close> by (auto simp: soundness_chunk_line_extension_follows_def)
      show ?thesis using ws nonempty soundness_chunk_line_extension_follows_iff_chunk_ext[OF ws(1) digits] soundness_chunk_line_chunk_size_line_iff[OF assms] True by auto
    next
      case False
      have \<open>tail \<notin> lang chunk_ext\<close>
      proof
        assume \<open>tail \<in> lang chunk_ext\<close>
        from soundness_chunk_line_chunk_ext_starts_with_whitespace_and_semicolon[OF this nonempty] False
        show False by (auto simp: soundness_chunk_line_extension_follows_def)
      qed
      then show ?thesis using False nonempty soundness_chunk_line_chunk_size_line_iff[OF assms] by auto
    qed
  qed
qed


section \<open>8. Examples\<close>

text \<open>
  As-shipped (@{const netty_check_chunk_extensions_as_shipped}) against the fix (@{const netty_check_chunk_extensions_assumed_fix_af_08}) on the extension part of a chunk-size line.
  Trailing whitespace after an extension and a bad quoted-pair are accepted by the as-shipped checker but are not @{const chunk_ext}; the valid forms are accepted by both.
\<close>

definition soundness_chunk_ext_example :: \<open>char list \<Rightarrow> bool \<times> bool\<close> where
  \<open>soundness_chunk_ext_example line =
    (netty_check_chunk_extensions_as_shipped (netty_bytes_of_string line) = Netty_returns (),
     netty_check_chunk_extensions_assumed_fix_af_08 (netty_bytes_of_string line) = Netty_returns ())\<close>

lemma \<open>soundness_chunk_ext_example (''1;a'') = (True, True)\<close> unfolding soundness_chunk_ext_example_def by eval
lemma \<open>soundness_chunk_ext_example (''1;a=b;c'') = (True, True)\<close> unfolding soundness_chunk_ext_example_def by eval
lemma \<open>soundness_chunk_ext_example (''1;a="x y"'') = (True, True)\<close> unfolding soundness_chunk_ext_example_def by eval
lemma \<open>soundness_chunk_ext_example (''1;a="x'' @ [CHR 0x5C] @ ''"y"'') = (True, True)\<close> unfolding soundness_chunk_ext_example_def by eval
lemma \<open>soundness_chunk_ext_example (''1;a '') = (True, False)\<close> unfolding soundness_chunk_ext_example_def by eval
lemma \<open>soundness_chunk_ext_example (''1;;'') = (True, False)\<close> unfolding soundness_chunk_ext_example_def by eval
lemma \<open>soundness_chunk_ext_example (''1;a="x'') = (False, False)\<close> unfolding soundness_chunk_ext_example_def by eval

text \<open>
  The transcription of the fixed Java (@{const netty_check_chunk_extensions}) agrees with the automaton on all lines
  (@{thm netty_check_chunk_extensions_agrees_with_af_08}), so by the theorems above it accepts exactly the lines of the form @{text \<open>chunk-size [ chunk-ext ]\<close>}
  (see @{thm soundness_chunk_line_chunk_size_line_with_extensions_iff}). Examples from the new tests of @{verbatim \<open>HttpRequestDecoderTest\<close>}:
\<close>

theorem soundness_fixed_chunk_extension_checker_iff_chunk_ext:
  assumes \<open>list_all ows_octet ws\<close> and \<open>\<forall>c \<in> set digits. [c] \<in> lang HEXDIG\<close>
  shows \<open>netty_check_chunk_extensions (netty_bytes_of_string (digits @ ws @ CHR 0x3B # r)) = Netty_returns () \<longleftrightarrow> ws @ CHR 0x3B # r \<in> lang chunk_ext\<close>
  using assms netty_check_chunk_extensions_agrees_with_af_08 soundness_chunk_line_extension_follows_iff_chunk_ext by blast

definition soundness_fixed_chunk_ext_example :: \<open>char list \<Rightarrow> bool\<close> where
  \<open>soundness_fixed_chunk_ext_example line = (netty_check_chunk_extensions (netty_bytes_of_string line) = Netty_returns ())\<close>

lemma \<open>soundness_fixed_chunk_ext_example (''1;a=b ;c'')\<close> unfolding soundness_fixed_chunk_ext_example_def by eval
lemma \<open>soundness_fixed_chunk_ext_example (''1;a="b" ;c'')\<close> unfolding soundness_fixed_chunk_ext_example_def by eval
lemma \<open>\<not> soundness_fixed_chunk_ext_example (''1;a '')\<close> unfolding soundness_fixed_chunk_ext_example_def by eval
lemma \<open>\<not> soundness_fixed_chunk_ext_example (''1;a=b '')\<close> unfolding soundness_fixed_chunk_ext_example_def by eval
lemma \<open>\<not> soundness_fixed_chunk_ext_example (''1;a="b" '')\<close> unfolding soundness_fixed_chunk_ext_example_def by eval
lemma \<open>\<not> soundness_fixed_chunk_ext_example (''1;;'')\<close> unfolding soundness_fixed_chunk_ext_example_def by eval
lemma \<open>\<not> soundness_fixed_chunk_ext_example (''1;a='')\<close> unfolding soundness_fixed_chunk_ext_example_def by eval
lemma \<open>soundness_fixed_chunk_ext_example (''1;a="'' @ [CHR 0x80] @ ''"'')\<close> unfolding soundness_fixed_chunk_ext_example_def by eval

end
