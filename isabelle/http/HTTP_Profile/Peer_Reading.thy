theory Peer_Reading
  imports Expected_Outcome
begin

text \<open>
  Front door of HTTP_Profile. Defines the relational model of permitted peers (@{text peer_reads}). Previous: Expected_Outcome. Next: Peer_Boundary, which states the anti-smuggling theorems. Prose version: PEERS.md.
\<close>

section \<open>Peers: every way RFC 9112 lets another implementation read the same octets\<close>

text \<open>
  Elasticsearch accepts exactly the streams of the profile (theory @{text Expected_Outcome}). A \<^emph>\<open>peer\<close> is any other HTTP/1.x implementation (proxy, client, other server) that reads the
  same octets. This theory defines what a peer is allowed to do when it reads the start of a stream as a request. It is the vocabulary of the anti-smuggling statements of
  theory @{text Peer_Boundary}; the catalogue of the RFC allowances it models, with the RFC text and row ids, is @{text PEERS.md}.

  \<^enum> A peer is not a record of global flags. RFC 9112 gives a recipient a choice at \<^emph>\<open>each occurrence\<close> of a repairable construct (``MAY recognize a single LF as a line terminator'',
    ``either reject the message or replace each obs-fold with one or more SP'', \dots), and another implementation may choose differently at every occurrence and for every request of
    the connection. So a peer is a \<^emph>\<open>script\<close> (@{text peer_script}): a family of choice functions, each indexed by the place of the occurrence (the offset of the octet or of the line in
    the request as received) and, for some allowances, by the number of SP chosen. The old record @{text leniency} is the special case of a script with constant choices
    (@{text script_of_config}).
  \<^enum> Given a script the peer is deterministic: @{text peer_normalise} reads the received octets up to the empty line (using the script's choices for the line terminators and leading empty
    lines), applies the repairs of the script to the head lines only, and returns the repaired message, or @{text None} if a choice was to reject. The body is never touched.
    Then the peer's reading of the message is @{text peer_complete}: the repaired message is a complete request of the spec (every MUST and MUST NOT row of the requirement table holds:
    these are forced on every peer), with no invented repair: if the grammar does not accept the repaired message the peer rejects it (the explicit assumption \<open>grammatical input is read
    correctly\<close> is the other side of this: a grammatical message is read by every peer as the grammar says, nothing else is licensed).
  \<^enum> @{text peer_reads} gives the three outcomes (reject, wait for more octets, a request of a given number of \<^emph>\<open>raw\<close> octets) \<^emph>\<open>for the same script\<close>, which is what couples the reading of a
    prefix with the reading of its extensions: a peer that waits would, with the same choices, complete after some extension.
  \<^enum> A sequence of requests (@{text peer_chain}) uses a script per request: the choices are made afresh at every request, the offsets restarting at the first octet after the previous one.

  Not modelled (by design, see @{text PEERS.md}): limits (every limit is a peer's right to reject; rejecting is already available as a choice only where the RFC lists reject), TLS, response-only rows,
  forwarding (a proxy that rewrites the message when forwarding is a different message, and is in the scope of the second hop, which is again a peer), a peer that switches protocol.
\<close>

subsection \<open>Choice scripts\<close>

text \<open>
  Each field is a choice function. The ``place'' is the number of raw octets of the message before the occurrence (for line-level choices, before the line).
  Where a repaired line is repaired again (the obs-fold joins lines, then bare CR / NUL are replaced), the place of the second repair is (offset of the first line of the repaired line, index in the
  repaired line); this identifies the occurrence deterministically and stays the same when the stream is extended.

  \<^descr> @{text skip_lead}: an empty line before the request-line at that offset is ignored (R9112-2.2-07, SHOULD; the peer may ignore any number: it ignores until the first place where the choice is false).
  \<^descr> @{text lf_term}: a bare LF at that offset ends a line (R9112-2.2-02, MAY). CRLF always ends a line.
  \<^descr> @{text ctl_sp}: the CR, LF or NUL in a line at (line offset, index) is replaced by SP; if false, the peer rejects (R9112-2.2-04: ``MUST either consider the message invalid or replace each with SP'';
    R9110-5.5-04 for CR, LF and NUL inside a field value).
  \<^descr> @{text ws_block}: the block of whitespace-preceded lines directly after the request-line, starting at that line offset, is consumed and ignored; if false, the peer rejects (R9112-2.2-09, MUST either).
  \<^descr> @{text fold_sp}: the whitespace-preceded line (obs-fold) at that line offset is joined to the line before it with @{text \<open>Suc m\<close>} SP octets (@{text \<open>Some m\<close>}) or the peer rejects (@{text None}) (R9112-5.2-02).
  \<^descr> @{text start_ws}: the peer treats extra whitespace in the request-line leniently (R9112-3-01, MAY); @{text start_sep}: at that index of the request-line an HTAB, VT, FF or CR octet is a separator.
  \<^descr> @{text cl_list_ok}: a Content-Length of a list of equal values is read as that value (R9112-6.3-05); @{text te_cl_reject}: the peer rejects a message with both Transfer-Encoding and Content-Length
    (R9112-6.1-12: MAY reject); if false the peer frames by Transfer-Encoding alone (R9112-6.3-02).
\<close>

record peer_script =
  skip_lead :: \<open>nat \<Rightarrow> bool\<close>
  lf_term :: \<open>nat \<Rightarrow> bool\<close>
  ctl_sp :: \<open>octet \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool\<close>
  ws_block :: \<open>nat \<Rightarrow> bool\<close>
  fold_sp :: \<open>nat \<Rightarrow> nat option\<close>
  start_ws :: bool
  start_sep :: \<open>nat \<Rightarrow> bool\<close>
  cl_list_ok :: bool
  te_cl_reject :: bool

definition strict_peer :: peer_script where
  \<open>strict_peer = \<lparr>skip_lead = \<lambda>_. False, lf_term = \<lambda>_. False, ctl_sp = \<lambda>_ _ _. False, ws_block = \<lambda>_. False, fold_sp = \<lambda>_. None,
    start_ws = False, start_sep = \<lambda>_. False, cl_list_ok = False, te_cl_reject = False\<rparr>\<close>

subsection \<open>The peer's reading of the head\<close>

text \<open>
  Leading empty lines: skipped one at a time while the script says so. A bare LF counts as an empty line only if the peer also accepts it as a line terminator at that offset.
\<close>

fun peer_skip :: \<open>peer_script \<Rightarrow> nat \<Rightarrow> octet list \<Rightarrow> nat \<times> octet list\<close> where
  \<open>peer_skip s off (c1 # c2 # r) =
    (if c1 = cr_octet \<and> c2 = lf_octet \<and> skip_lead s off then peer_skip s (off + 2) r
     else if c1 = lf_octet \<and> lf_term s off \<and> skip_lead s off then peer_skip s (Suc off) (c2 # r)
     else (off, c1 # c2 # r))\<close>
| \<open>peer_skip s off [c1] = (if c1 = lf_octet \<and> lf_term s off \<and> skip_lead s off then (Suc off, []) else (off, [c1]))\<close>
| \<open>peer_skip s off [] = (off, [])\<close>

text \<open>
  The first line of @{text w}, which starts at offset @{text off} (@{text acc} is the reversed part read so far): it ends at the first CRLF, or at a bare LF for which the script says so.
\<close>

primrec peer_take_line :: \<open>(nat \<Rightarrow> bool) \<Rightarrow> nat \<Rightarrow> octet list \<Rightarrow> octet list \<Rightarrow> (octet list \<times> octet list) option\<close> where
  \<open>peer_take_line lf off acc [] = None\<close>
| \<open>peer_take_line lf off acc (c # r) =
    (if c = lf_octet
     then (if acc \<noteq> [] \<and> hd acc = cr_octet then Some (rev (tl acc), r)
           else if lf off then Some (rev acc, r) else peer_take_line lf (Suc off) (c # acc) r)
     else peer_take_line lf (Suc off) (c # acc) r)\<close>

text \<open>
  The lines of the head, each tagged with the offset of its first octet, and the octets after the empty line (@{text None} if there is no empty line yet).
\<close>

primrec peer_split :: \<open>peer_script \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> octet list \<Rightarrow> ((nat \<times> octet list) list \<times> octet list) option\<close> where
  \<open>peer_split s 0 off w = None\<close>
| \<open>peer_split s (Suc n) off w =
    (case peer_take_line (lf_term s) off [] w of
       None \<Rightarrow> None
     | Some (l, r) \<Rightarrow>
         if l = [] then Some ([], r)
         else (case peer_split s n (off + (length w - length r)) r of
                 None \<Rightarrow> None
               | Some (ls, b) \<Rightarrow> Some ((off, l) # ls, b)))\<close>

text \<open>
  Bare CR, LF and NUL inside a line: replaced by SP where the script says so, else the peer rejects.
\<close>

primrec peer_fix_ctl :: \<open>peer_script \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> octet list \<Rightarrow> octet list option\<close> where
  \<open>peer_fix_ctl s off i [] = Some []\<close>
| \<open>peer_fix_ctl s off i (c # r) =
    (if c = cr_octet \<or> c = lf_octet \<or> c = nul_octet
     then (if ctl_sp s c off i then map_option (Cons sp_octet) (peer_fix_ctl s off (Suc i) r) else None)
     else map_option (Cons c) (peer_fix_ctl s off (Suc i) r))\<close>

text \<open>
  The request-line: with @{text start_ws} the peer reads it as three words separated by runs of separators (SP always; HTAB, VT, FF, CR where @{text start_sep} says so); any other number of words is left as it is
  (then the grammar rejects it).
\<close>

primrec peer_words :: \<open>(octet \<Rightarrow> nat \<Rightarrow> bool) \<Rightarrow> nat \<Rightarrow> octet list \<Rightarrow> octet list \<Rightarrow> octet list list\<close> where
  \<open>peer_words sep i cur [] = (if cur = [] then [] else [rev cur])\<close>
| \<open>peer_words sep i cur (c # r) =
    (if sep c i then (if cur = [] then peer_words sep (Suc i) [] r else rev cur # peer_words sep (Suc i) [] r)
     else peer_words sep (Suc i) (c # cur) r)\<close>

definition peer_start_line :: \<open>peer_script \<Rightarrow> octet list \<Rightarrow> octet list\<close> where
  \<open>peer_start_line s l =
    (if start_ws s
     then (case peer_words (\<lambda>c i. c = sp_octet \<or> ((c = htab_octet \<or> c = vt_octet \<or> c = ff_octet \<or> c = cr_octet) \<and> start_sep s i)) 0 [] l of
             [a, b, c] \<Rightarrow> a @ [sp_octet] @ b @ [sp_octet] @ c
           | _ \<Rightarrow> l)
     else l)\<close>

text \<open>
  The field lines after the request-line, tagged with the offset of the line. A whitespace-preceded block right after the request-line is ignored or rejected (R9112-2.2-09); a later
  whitespace-preceded line is an obs-fold, joined to the line before it or rejected (R9112-5.2-02).
\<close>

fun peer_fold :: \<open>peer_script \<Rightarrow> (nat \<times> octet list) list \<Rightarrow> (nat \<times> octet list) list \<Rightarrow> (nat \<times> octet list) list option\<close> where
  \<open>peer_fold s acc [] = Some (rev acc)\<close>
| \<open>peer_fold s acc ((ofs, l) # r) =
    (if starts_ws l \<and> acc \<noteq> []
     then (case fold_sp s ofs of
             None \<Rightarrow> None
           | Some m \<Rightarrow> peer_fold s ((fst (hd acc), rtrim_ows (snd (hd acc)) @ replicate (Suc m) sp_octet @ ltrim_ows l) # tl acc) r)
     else peer_fold s ((ofs, l) # acc) r)\<close>

definition peer_headers :: \<open>peer_script \<Rightarrow> (nat \<times> octet list) list \<Rightarrow> (nat \<times> octet list) list option\<close> where
  \<open>peer_headers s hs =
    (case hs of
       [] \<Rightarrow> Some []
     | (ofs, l) # _ \<Rightarrow>
         if starts_ws l
         then (if ws_block s ofs then peer_fold s [] (dropWhile (\<lambda>x. starts_ws (snd x)) hs) else None)
         else peer_fold s [] hs)\<close>

definition peer_fix_lines :: \<open>peer_script \<Rightarrow> (nat \<times> octet list) list \<Rightarrow> octet list list option\<close> where
  \<open>peer_fix_lines s xs = those (map (\<lambda>(ofs, l). peer_fix_ctl s ofs 0 l) xs)\<close>

text \<open>
  The field lines (header fields or trailer fields), tagged with their offset: whitespace block or obs-fold handled, then bare CR, LF and NUL replaced or rejected.
\<close>

definition peer_field_lines :: \<open>peer_script \<Rightarrow> (nat \<times> octet list) list \<Rightarrow> octet list list option\<close> where
  \<open>peer_field_lines s hs = (case peer_headers s hs of None \<Rightarrow> None | Some hs' \<Rightarrow> peer_fix_lines s hs')\<close>

definition render_lines :: \<open>octet list list \<Rightarrow> octet list\<close> where
  \<open>render_lines ls = concat (map (\<lambda>l. l @ crlf_octets) ls)\<close>

text \<open>
  @{text \<open>peer_head s msg\<close>}: the head of @{text msg} as the peer with script @{text s} reads it. The result is @{text \<open>(head, off, body)\<close>}: @{text head} is the repaired request-line, header
  fields and empty line (as a message of the strict grammar), @{text body} the octets after the empty line, unchanged, and @{text off} the number of raw octets before the body.
  @{text None}: the peer rejects (or has not seen the empty line). A message that starts with an empty line that the peer does not skip has no request-line: rejected.
\<close>

definition peer_head :: \<open>peer_script \<Rightarrow> octet list \<Rightarrow> (octet list \<times> nat \<times> octet list) option\<close> where
  \<open>peer_head s msg =
    (case peer_skip s 0 msg of
       (off0, w) \<Rightarrow>
         (case peer_split s (length w + 1) off0 w of
            None \<Rightarrow> None
          | Some (ls, body) \<Rightarrow>
              (case ls of
                 [] \<Rightarrow> None
               | (ofs, sl) # hs \<Rightarrow>
                   (case peer_field_lines s hs of
                      None \<Rightarrow> None
                    | Some fs \<Rightarrow>
                        (case peer_fix_ctl s ofs 0 (peer_start_line s sl) of
                           None \<Rightarrow> None
                         | Some sl' \<Rightarrow> Some (render_lines (sl' # fs) @ crlf_octets, length msg - length body, body))))))\<close>

text \<open>
  @{text \<open>peer_normalise s msg\<close>}: the message that the peer hands to the grammar when the body is not repaired (every body that is not chunked).
\<close>

definition peer_normalise :: \<open>peer_script \<Rightarrow> octet list \<Rightarrow> octet list option\<close> where
  \<open>peer_normalise s msg = map_option (\<lambda>(h, _, b). h @ b) (peer_head s msg)\<close>

subsection \<open>The peer's reading of a chunked body, with repairs of the trailer section\<close>

text \<open>
  RFC 9112 \<section>7.1.2: a trailer section is a sequence of field lines. The peer's allowances for field lines (bare LF as terminator, obs-fold, bare CR, NUL; decision D3) apply to
  each line of the trailer section. @{text \<open>peer_chunked s off raw repaired\<close>}: the octets @{text raw}, which start at offset @{text off} in the message, are one chunked body as the
  peer reads it, and @{text repaired} is the same body with the repaired trailer section (a message of the strict grammar). The chunk heads and the chunk data are not repaired.
  The trailer section ends at the first empty line, which must be the end of @{text raw}.
\<close>

inductive peer_chunked :: \<open>peer_script \<Rightarrow> nat \<Rightarrow> octet list \<Rightarrow> octet list \<Rightarrow> bool\<close> where
  peer_chunked_last:
    \<open>\<lbrakk> digits \<in> lang chunk_size; hex_value digits = 0; ext \<in> lang chunk_ext;
       peer_split s (length rest + 1) (off + length digits + length ext + 2) rest = Some (ls, []);
       peer_field_lines s ls = Some fs \<rbrakk> \<Longrightarrow>
     peer_chunked s off (digits @ ext @ crlf_octets @ rest) (digits @ ext @ crlf_octets @ render_lines fs @ crlf_octets)\<close>
| peer_chunked_data:
    \<open>\<lbrakk> digits \<in> lang chunk_size; ext \<in> lang chunk_ext; data \<in> lang chunk_data; length data = hex_value digits;
       peer_chunked s (off + length digits + length ext + length data + 4) rest rrest \<rbrakk> \<Longrightarrow>
     peer_chunked s off (digits @ ext @ crlf_octets @ data @ crlf_octets @ rest) (digits @ ext @ crlf_octets @ data @ crlf_octets @ rrest)\<close>

subsection \<open>The peer's reading of a complete request\<close>

text \<open>
  Rows forced on every peer: the MUST and MUST NOT rows. SHOULD, SHOULD NOT and MAY rows are not forced: a peer may or may not enforce them, and when it does it can only reject more, which
  gives no obligation to agree (this is why they are not in the selection). Rows that are alternatives (``MUST reject or replace'') are handled by the script, before this selection is checked.
\<close>

definition peer_forced :: selection where
  \<open>peer_forced r \<longleftrightarrow> rq_level r = MUST \<or> rq_level r = MUST_NOT\<close>

definition peer_config :: \<open>peer_script \<Rightarrow> server_config\<close> where
  \<open>peer_config s = default_config\<lparr>CL_list_of_equal_values := cl_list_ok s\<rparr>\<close>

definition has_te_and_cl :: \<open>http_request \<Rightarrow> bool\<close> where
  \<open>has_te_and_cl req \<longleftrightarrow> field_values req ''Transfer-Encoding'' \<noteq> [] \<and> field_values req ''Content-Length'' \<noteq> []\<close>

text \<open>
  @{text \<open>peer_body s head off body repaired\<close>}: the body of the message whose repaired head is @{text head}. The framing is that of the repaired head (the grammar accepts the head with any
  octets as the body, so the head parses); a chunked body is read with the repairs of its trailer section, any other body is not touched.
\<close>

definition peer_body :: \<open>peer_script \<Rightarrow> octet list \<Rightarrow> nat \<Rightarrow> octet list \<Rightarrow> octet list \<Rightarrow> bool\<close> where
  \<open>peer_body s head off body rbody \<longleftrightarrow>
    (\<exists>req0. parses_request (head @ body) req0 \<and>
      (if body_framing (peer_config s) req0 = Chunked_framing then peer_chunked s off body rbody else rbody = body))\<close>

text \<open>
  @{text \<open>peer_complete s msg req\<close>}: the peer with script @{text s} reads exactly the octets @{text msg} as one complete request, @{text req}. The repaired message is a spec-complete
  request for the strict configuration (so there is no repair other than those of the script) and the MUST rows.
\<close>

definition peer_complete :: \<open>peer_script \<Rightarrow> octet list \<Rightarrow> http_request \<Rightarrow> bool\<close> where
  \<open>peer_complete s msg req \<longleftrightarrow>
    (\<exists>head off body rbody. peer_head s msg = Some (head, off, body) \<and> peer_body s head off body rbody \<and>
      complete_request (peer_config s) peer_forced (head @ rbody) \<and> parses_request (head @ rbody) req \<and>
      \<not> (te_cl_reject s \<and> has_te_and_cl req))\<close>

subsection \<open>Outcomes of a peer on a stream\<close>

datatype peer_outcome =
  Peer_reject
| Peer_wait
| Peer_complete nat http_request

text \<open>
  @{text \<open>peer_reads s raw o\<close>}: the peer with script @{text s} reads the beginning of @{text raw} with outcome @{text o}.
  \<^item> @{text Peer_complete}: the first @{text n} raw octets (including any skipped leading empty lines) are a complete request.
  \<^item> @{text Peer_wait}: no prefix of @{text raw} is a complete request, but some proper extension is (same script, hence the same choices).
  \<^item> @{text Peer_reject}: neither (the peer rejects, or the stream can never be completed).
  It is a relation: that every stream has exactly one outcome and that at most one @{text n} is possible is a lemma, not part of the definition.
\<close>

definition peer_reads :: \<open>peer_script \<Rightarrow> octet list \<Rightarrow> peer_outcome \<Rightarrow> bool\<close> where
  \<open>peer_reads s raw out \<longleftrightarrow>
    (let done = (\<exists>n req. n \<le> length raw \<and> peer_complete s (take n raw) req);
         more = (\<exists>ext req. ext \<noteq> [] \<and> peer_complete s (raw @ ext) req)
     in case out of
          Peer_complete n req \<Rightarrow> n \<le> length raw \<and> peer_complete s (take n raw) req
        | Peer_wait \<Rightarrow> \<not> done \<and> more
        | Peer_reject \<Rightarrow> \<not> done \<and> \<not> more)\<close>

subsection \<open>Sequences: choices made afresh at every request\<close>

text \<open>
  @{text \<open>peer_chain ps rs raw\<close>}: the peer, whose script for the @{text i}-th request is @{text \<open>ps i\<close>}, reads the requests @{text rs} one after the other from the beginning of @{text raw}: the
  next request starts at the octet where the last one ended and is read with the next script. @{text es_chain} is the same for the profile (@{text expected_outcome}).
\<close>

inductive peer_chain :: \<open>(nat \<Rightarrow> peer_script) \<Rightarrow> (nat \<times> http_request) list \<Rightarrow> octet list \<Rightarrow> bool\<close> where
  peer_chain_nil: \<open>peer_chain ps [] raw\<close>
| peer_chain_cons:
    \<open>\<lbrakk> peer_reads (ps 0) raw (Peer_complete n req); peer_chain (\<lambda>k. ps (Suc k)) rs (drop n raw) \<rbrakk> \<Longrightarrow> peer_chain ps ((n, req) # rs) raw\<close>

inductive es_chain :: \<open>(nat \<times> http_request) list \<Rightarrow> octet list \<Rightarrow> bool\<close> where
  es_chain_nil: \<open>es_chain [] raw\<close>
| es_chain_cons: \<open>\<lbrakk> expected_outcome raw = Outcome_complete n req; es_chain rs (drop n raw) \<rbrakk> \<Longrightarrow> es_chain ((n, req) # rs) raw\<close>

text \<open>
  Two readings of a request agree if they consume the same raw octets and have the same body (the head can differ in the number of SP of a folded value, which the framing never looks at).
\<close>

definition request_agree :: \<open>nat \<times> http_request \<Rightarrow> nat \<times> http_request \<Rightarrow> bool\<close> where
  \<open>request_agree a b \<longleftrightarrow> fst a = fst b \<and> req_body (snd a) = req_body (snd b)\<close>

subsection \<open>Fixed leniency as a special case\<close>

text \<open>
  The old model: a @{text leniency} with global flags and a @{text server_config}. The script with constant choices that reads as the flags say. Every flag-reading of a fixed leniency is
  an instance (statement @{text peer_instance_of_config} of theory @{text Peer_Boundary}).
\<close>

definition script_of_config :: \<open>server_config \<Rightarrow> peer_script\<close> where
  \<open>script_of_config cfg =
    \<lparr>skip_lead = \<lambda>_. skip_leading_CRLF (lenient cfg), lf_term = \<lambda>_. bare_LF_terminator (lenient cfg),
      ctl_sp = \<lambda>c _ _. (c = cr_octet \<and> bare_CR_to_SP (lenient cfg)) \<or> (c = nul_octet \<and> NUL_to_SP (lenient cfg)),
      ws_block = \<lambda>_. ignore_ws_lines_after_start_line (lenient cfg),
      fold_sp = \<lambda>_. (if obs_fold_to_SP (lenient cfg) then Some 0 else None),
      start_ws = lenient_request_line_ws (lenient cfg), start_sep = \<lambda>_. True,
      cl_list_ok = CL_list_of_equal_values cfg, te_cl_reject = False\<rparr>\<close>

subsection \<open>Examples: the definitions are not vacuous\<close>

text \<open>
  A peer that reads a message through a given script is easiest to see on @{text peer_normalise}: the message the peer hands to the grammar. Below, with the stream
  @{text mixed_stream} (a head with a whitespace-preceded line, then a field ended by a bare LF), the strict peer rejects, the peer that only ignores whitespace-preceded
  blocks reads the head as an empty header section, and the peer that also takes the bare LF as a terminator keeps the Host field.
\<close>

abbreviation mixed_stream :: \<open>octet list\<close> where
  \<open>mixed_stream \<equiv> ''GET / HTTP/1.1'' @ crlf_octets @ '' X: y'' @ [lf_octet] @ ''Host: a'' @ crlf_octets @ crlf_octets\<close>

definition ignoring_peer :: peer_script where
  \<open>ignoring_peer = strict_peer\<lparr>ws_block := \<lambda>_. True\<rparr>\<close>

definition ignoring_lf_peer :: peer_script where
  \<open>ignoring_lf_peer = ignoring_peer\<lparr>lf_term := \<lambda>_. True\<rparr>\<close>

definition rejecting_peer :: peer_script where
  \<open>rejecting_peer = strict_peer\<lparr>ws_block := \<lambda>_. False, fold_sp := \<lambda>_. None\<rparr>\<close>

definition folding_peer :: peer_script where
  \<open>folding_peer = strict_peer\<lparr>fold_sp := \<lambda>_. Some 0\<rparr>\<close>

lemma strict_peer_rejects_mixed: \<open>peer_normalise strict_peer mixed_stream = None\<close>
  unfolding peer_normalise_def peer_head_def peer_field_lines_def peer_fix_lines_def render_lines_def strict_peer_def by eval

lemma ignoring_peer_mixed:
  \<open>peer_normalise ignoring_peer mixed_stream = Some (''GET / HTTP/1.1'' @ crlf_octets @ crlf_octets)\<close>
  unfolding peer_normalise_def peer_head_def peer_field_lines_def peer_fix_lines_def render_lines_def ignoring_peer_def strict_peer_def by eval

lemma ignoring_lf_peer_mixed:
  \<open>peer_normalise ignoring_lf_peer mixed_stream = Some (''GET / HTTP/1.1'' @ crlf_octets @ ''Host: a'' @ crlf_octets @ crlf_octets)\<close>
  unfolding peer_normalise_def peer_head_def peer_field_lines_def peer_fix_lines_def render_lines_def ignoring_lf_peer_def ignoring_peer_def strict_peer_def by eval

text \<open>
  The strict peer rejects (it does not ignore a whitespace-preceded line). The peer that ignores whitespace-preceded blocks but does not take a bare LF as a terminator sees the line
  @{verbatim \<open> X: y LF Host: a\<close>} as one line and drops it: it reads a request without fields. The peer that also takes the bare LF as a terminator drops only @{verbatim \<open> X: y\<close>} and keeps the Host field.
  Both read the same octets as a request of the same length, with different fields (this is a disagreement between two permitted readings; the stream is not accepted by the profile).
\<close>

lemma lenient_bare_LF_peer:
  \<open>peer_normalise (strict_peer\<lparr>lf_term := \<lambda>_. True\<rparr>) (''GET / HTTP/1.1'' @ [lf_octet] @ ''Host: a'' @ [lf_octet] @ [lf_octet]) =
    Some (''GET / HTTP/1.1'' @ crlf_octets @ ''Host: a'' @ crlf_octets @ crlf_octets)\<close>
  unfolding peer_normalise_def peer_head_def peer_field_lines_def peer_fix_lines_def render_lines_def strict_peer_def by eval

lemma strict_peer_bare_LF_rejects:
  \<open>peer_normalise strict_peer (''GET / HTTP/1.1'' @ [lf_octet] @ ''Host: a'' @ [lf_octet] @ [lf_octet]) = None\<close>
  unfolding peer_normalise_def peer_head_def peer_field_lines_def peer_fix_lines_def render_lines_def strict_peer_def by eval

lemma rejecting_peer_obs_fold:
  \<open>peer_normalise rejecting_peer (''GET / HTTP/1.1'' @ crlf_octets @ ''X: a'' @ crlf_octets @ ''  b'' @ crlf_octets @ crlf_octets) = None\<close>
  unfolding peer_normalise_def peer_head_def peer_field_lines_def peer_fix_lines_def render_lines_def rejecting_peer_def strict_peer_def by eval

lemma folding_peer_obs_fold:
  \<open>peer_normalise folding_peer (''GET / HTTP/1.1'' @ crlf_octets @ ''X: a'' @ crlf_octets @ ''  b'' @ crlf_octets @ crlf_octets) =
    Some (''GET / HTTP/1.1'' @ crlf_octets @ ''X: a b'' @ crlf_octets @ crlf_octets)\<close>
  unfolding peer_normalise_def peer_head_def peer_field_lines_def peer_fix_lines_def render_lines_def folding_peer_def strict_peer_def by eval

lemma folding_peer_obs_fold_three_sp:
  \<open>peer_normalise (folding_peer\<lparr>fold_sp := \<lambda>_. Some 2\<rparr>) (''GET / HTTP/1.1'' @ crlf_octets @ ''X: a'' @ crlf_octets @ ''  b'' @ crlf_octets @ crlf_octets) =
    Some (''GET / HTTP/1.1'' @ crlf_octets @ ''X: a   b'' @ crlf_octets @ crlf_octets)\<close>
  unfolding peer_normalise_def peer_head_def peer_field_lines_def peer_fix_lines_def render_lines_def folding_peer_def strict_peer_def by eval

text \<open>
  The full reading (a complete request, not only the repaired message): the strict peer reads a basic request. The proof uses the generic route of theory @{text Expected_Outcome}
  for the spec part and @{text eval} on the small terms.
\<close>

lemma lenient_peer_config: \<open>lenient (peer_config s) = no_leniency\<close>
  by (simp add: peer_config_def default_config_def)

lemma peer_complete_via_normal:
  assumes \<open>peer_head s msg = Some (head, off, b)\<close> \<open>m' = head @ b\<close> \<open>head_lines no_leniency m' \<noteq> None\<close> \<open>normalise no_leniency m' = render m t v fs b\<close> \<open>m' = render m t v fs b\<close>
    \<open>m \<in> lang method\<close> \<open>t \<in> lang request_target\<close> \<open>v \<in> lang HTTP_version\<close> \<open>\<forall>(n, x) \<in> set fs. n \<in> lang field_name \<and> x \<in> lang field_value\<close>
    \<open>body_complete_ex (body_framing (peer_config s) (mk_req m t v fs b)) b\<close>
    \<open>\<forall>e \<in> set requirement_table. peer_forced (fst e) \<longrightarrow> entry_ok (peer_config s) m' (mk_req m t v fs b) e\<close>
    \<open>body_framing (peer_config s) (mk_req m t v fs b) \<noteq> Chunked_framing\<close>
    \<open>\<not> (te_cl_reject s \<and> has_te_and_cl (mk_req m t v fs b))\<close>
  shows \<open>peer_complete s msg (mk_req m t v fs b)\<close>
proof -
  have c: \<open>complete_request (peer_config s) peer_forced m'\<close>
    by (rule complete_request_via_normal[where m = m and t = t and v = v and fs = fs and b = b])
       (use assms in \<open>simp_all add: lenient_peer_config\<close>)
  have p: \<open>parses_request m' (mk_req m t v fs b)\<close>
    by (subst assms(5), rule render_parses[OF assms(6-9)])
  have pb: \<open>peer_body s head off b b\<close>
    unfolding peer_body_def using p assms(2,12) by auto
  show ?thesis unfolding peer_complete_def by (rule exI[of _ head], use assms(1,2) c p pb assms(13) in auto)
qed

lemma strict_peer_reads_basic:
  \<open>peer_complete strict_peer (''GET / HTTP/1.1'' @ crlf_octets @ ''Host: a'' @ crlf_octets @ crlf_octets) (mk_req ''GET'' ''/'' ''HTTP/1.1'' [(''Host'', ''a'')] [])\<close>
  apply (rule peer_complete_via_normal[where m = \<open>''GET''\<close> and t = \<open>''/''\<close> and v = \<open>''HTTP/1.1''\<close> and fs = \<open>[(''Host'', ''a'')]\<close> and b = \<open>[]\<close> and m' = \<open>''GET / HTTP/1.1'' @ crlf_octets @ ''Host: a'' @ crlf_octets @ crlf_octets\<close> and head = \<open>''GET / HTTP/1.1'' @ crlf_octets @ ''Host: a'' @ crlf_octets @ crlf_octets\<close> and off = \<open>27\<close>])
  subgoal unfolding peer_head_def peer_field_lines_def peer_fix_lines_def render_lines_def strict_peer_def by eval
  subgoal by simp
  subgoal by eval
  subgoal by eval
  subgoal by eval
  subgoal by eval
  subgoal by eval
  subgoal by eval
  subgoal by eval
  subgoal by eval
  subgoal unfolding peer_forced_def peer_config_def default_config_def by eval
  subgoal unfolding peer_config_def default_config_def strict_peer_def by eval
  subgoal unfolding strict_peer_def by simp
  done

end
