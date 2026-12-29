theory Line_Parser
  imports Contract_Statement
begin

section \<open>The line parsers: an accepted line is the text up to the first CRLF\<close>

text \<open>
  Overview. Every stage of the decoder (request line, header lines, chunk-size lines, trailers) takes its next line from the buffer with
  @{const netty_header_parser_parse} (@{verbatim \<open>HeaderParser.parse\<close>}, HttpObjectDecoder.java L1330-1375) under the strict CRLF check of the ES configuration.
  This theory proves, once for all stages, what a returned line means in terms of the octets consumed:
  \<^enum> Section 1: first-index facts for the model's search functions (@{const netty_first_index}, @{const netty_buffer_index_of}).
  \<^enum> Section 2: @{text header_parser_parse_line_sound}: if the parser returns the line @{text line} leaving @{text rest}, then the buffer is @{text \<open>line CR LF rest\<close>}
    and @{text line} contains no LF; so the line ends at the first CRLF, exactly as the profile's @{const take_line} cuts it.
  \<^enum> Section 3: the same for the line parser of the request line (it first skips leading CR LF pairs; handled in Request_Line).
\<close>

section \<open>1. First-index facts\<close>

lemma first_index_takeWhile_exists:
  \<open>\<exists>x \<in> set xs. p x \<Longrightarrow> length (takeWhile (\<lambda>x. \<not> p x) xs) < length xs \<and> p (xs ! length (takeWhile (\<lambda>x. \<not> p x) xs))
     \<and> (\<forall>j < length (takeWhile (\<lambda>x. \<not> p x) xs). \<not> p (xs ! j))\<close>
proof (induction xs)
  case Nil then show ?case by simp
next
  case (Cons x xs)
  show ?case
  proof (cases \<open>p x\<close>)
    case True then show ?thesis by simp
  next
    case False
    with Cons.prems have \<open>\<exists>y \<in> set xs. p y\<close> by auto
    from Cons.IH[OF this] False show ?thesis
      by (auto simp: nth_Cons' less_Suc_eq_0_disj)
  qed
qed

lemma first_index_Some:
  assumes \<open>netty_first_index p xs = Some i\<close>
  shows \<open>i < length xs \<and> p (xs ! i) \<and> (\<forall>j < i. \<not> p (xs ! j))\<close>
proof -
  from assms have ex: \<open>\<exists>x \<in> set xs. p x\<close> and i: \<open>i = length (takeWhile (\<lambda>x. \<not> p x) xs)\<close>
    by (auto simp: netty_first_index_def split: if_splits)
  from first_index_takeWhile_exists[OF ex] i show ?thesis by blast
qed

lemma buffer_index_of_Some:
  assumes \<open>netty_buffer_index_of B 0 to v = Some i\<close>
  shows \<open>i < length B \<and> B ! i = v \<and> (\<forall>j < i. B ! j \<noteq> v)\<close>
proof -
  from assms obtain k where k: \<open>netty_first_index (\<lambda>b. b = v) (take to B) = Some k\<close> \<open>i = k\<close>
    by (auto simp: netty_buffer_index_of_def split: option.splits)
  from first_index_Some[OF k(1)] k(2) show ?thesis by auto
qed

section \<open>2. A parsed line\<close>

lemma header_parser_parse_line_sound:
  assumes \<open>netty_pr_outcome (netty_header_parser_parse exc parser B (Some e)) = Netty_parse_line line\<close>
  shows \<open>B = line @ [13, 10] @ netty_pr_remaining (netty_header_parser_parse exc parser B (Some e)) \<and> 10 \<notin> set line\<close>
proof -
  obtain i where idx: \<open>netty_buffer_index_of B 0 (min (netty_hp_max_length parser - netty_hp_size parser + 2) (length B)) 10 = Some i\<close>
    using assms by (cases \<open>netty_buffer_index_of B 0 (min (netty_hp_max_length parser - netty_hp_size parser + 2) (length B)) 10\<close>)
      (auto simp: netty_header_parser_parse_def Let_def split: if_splits)
  note b = buffer_index_of_Some[OF idx]
  have cr: \<open>0 < i \<and> B ! (i - 1) = 13\<close>
    using assms idx by (auto simp: netty_header_parser_parse_def Let_def split: if_splits)
  have line: \<open>line = take (i - 1) B\<close> and rest: \<open>netty_pr_remaining (netty_header_parser_parse exc parser B (Some e)) = drop (i + 1) B\<close>
    using assms idx cr by (auto simp: netty_header_parser_parse_def Let_def split: if_splits)
  have B: \<open>B = take (i - 1) B @ [13, 10] @ drop (i + 1) B\<close>
  proof -
    from cr obtain k where k: \<open>i = Suc k\<close> by (cases i) auto
    from b k have lt: \<open>Suc k < length B\<close> by simp
    from cr k have c13: \<open>B ! k = 13\<close> by simp
    from b k have c10: \<open>B ! Suc k = 10\<close> by simp
    have \<open>drop k B = B ! k # B ! Suc k # drop (Suc (Suc k)) B\<close>
      using lt by (simp add: Cons_nth_drop_Suc)
    then have \<open>drop k B = [13, 10] @ drop (Suc (Suc k)) B\<close> using c13 c10 by simp
    moreover have \<open>B = take k B @ drop k B\<close> by simp
    ultimately show ?thesis using k by (metis Suc_eq_plus1 diff_Suc_1)
  qed
  have \<open>10 \<notin> set (take (i - 1) B)\<close>
  proof
    assume \<open>10 \<in> set (take (i - 1) B)\<close>
    then obtain j where j: \<open>j < length (take (i - 1) B)\<close> \<open>take (i - 1) B ! j = 10\<close> by (auto simp: in_set_conv_nth)
    then have \<open>j < i - 1\<close> \<open>B ! j = 10\<close> by simp_all
    with b show False by simp
  qed
  then show ?thesis
    unfolding rest line by (intro conjI B)
qed

end
