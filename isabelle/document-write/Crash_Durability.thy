theory Crash_Durability
  imports Lucene Translog Local_Checkpoint_Tracker Live_Version_Map Auto_Id
begin

section \<open>Durable store\<close>

text \<open>
  M38/M101: what a copy keeps on disk. It is the last Lucene commit, with the
  user data \<^verbatim>\<open>InternalEngine.commitIndexWriter\<close> writes
  (\<^verbatim>\<open>InternalEngine.java:3984-4005\<close>: the processed checkpoint as
  LOCAL_CHECKPOINT_KEY, MAX_SEQ_NO and MAX_UNSAFE_AUTO_ID_TIMESTAMP), and the
  translog up to its last sync. A crash loses unflushed Lucene changes and
  unsynced translog operations.
\<close>

record durable_baseline =
  db_lucene :: lucene_store
  db_translog :: translog
  db_local_checkpoint :: seq_no
  db_max_seq_no :: seq_no
  db_max_unsafe_auto_id :: auto_id_timestamp

record volatile_engine =
  ve_lucene :: lucene_store
  ve_translog :: translog
  ve_version_map :: live_version_map
  ve_lcp :: local_checkpoint_tracker
  ve_auto_id :: auto_id_state

text \<open>
  M101: the commit a flush writes (\<^verbatim>\<open>InternalEngine.flushHoldingLock\<close>,
  \<^verbatim>\<open>InternalEngine.java:3114-3171\<close>). Lucene as of the flush, with the reader
  at the flushed generation; the commit user data; and the synced part of
  the translog. The flush syncs the translog before it commits
  (\<^verbatim>\<open>Translog.rollGeneration\<close>, \<^verbatim>\<open>Translog.java:2065-2066\<close>), so the caller
  passes a synced translog.
\<close>

definition capture_baseline :: "volatile_engine \<Rightarrow> durable_baseline" where
  "capture_baseline ve =
     \<lparr>
       db_lucene =
         (let flushed = lucene_flush (ve_lucene ve)
          in flushed\<lparr>lucene_reader_generation := lucene_flushed_generation flushed\<rparr>),
       db_translog = translog_durable (ve_translog ve),
       db_local_checkpoint = lcp_processed_checkpoint (ve_lcp ve),
       db_max_seq_no = lcp_max_seq_no (ve_lcp ve),
       db_max_unsafe_auto_id = auto_id_commit_userdata (ve_auto_id ve)
     \<rparr>"

lemma capture_baseline_fields:
  "db_translog (capture_baseline ve) = translog_durable (ve_translog ve)"
  "db_local_checkpoint (capture_baseline ve) = lcp_processed_checkpoint (ve_lcp ve)"
  "db_max_seq_no (capture_baseline ve) = lcp_max_seq_no (ve_lcp ve)"
  "db_max_unsafe_auto_id (capture_baseline ve) = auto_id_commit_userdata (ve_auto_id ve)"
  by (simp_all add: capture_baseline_def)

text \<open>
  M97/M101: the store of a new shard (\<^verbatim>\<open>StoreRecovery\<close> on an empty store,
  \<^verbatim>\<open>StoreRecovery.java:452-463\<close>): no documents, an empty translog and
  checkpoints at \<^verbatim>\<open>NO_OPS_PERFORMED\<close>.
\<close>

definition empty_store :: durable_baseline where
  "empty_store =
     \<lparr>
       db_lucene             = lucene_initial,
       db_translog           = translog_initial,
       db_local_checkpoint   = no_ops_performed,
       db_max_seq_no         = no_ops_performed,
       db_max_unsafe_auto_id = unset_auto_generated_timestamp
     \<rparr>"

text \<open>
  M101: a crash keeps the copy's last commit and the synced part of the
  translog the copy was writing.
\<close>

definition store_after_crash :: "durable_baseline \<Rightarrow> translog \<Rightarrow> durable_baseline" where
  "store_after_crash db tr = db\<lparr>db_translog := translog_durable tr\<rparr>"

lemma store_after_crash_fields [simp]:
  "db_lucene (store_after_crash db tr) = db_lucene db"
  "db_translog (store_after_crash db tr) = translog_durable tr"
  "db_local_checkpoint (store_after_crash db tr) = db_local_checkpoint db"
  "db_max_seq_no (store_after_crash db tr) = db_max_seq_no db"
  "db_max_unsafe_auto_id (store_after_crash db tr) = db_max_unsafe_auto_id db"
  by (simp_all add: store_after_crash_def)

end
