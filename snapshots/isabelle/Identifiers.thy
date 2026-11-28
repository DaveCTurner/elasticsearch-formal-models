theory Identifiers
  imports Main
begin

section \<open>Snapshot, index and shard identifiers\<close>

text \<open>
  Opaque identifiers are type declarations: the model never inspects them, it only compares them
  for equality. Names follow the Java classes @{text SnapshotId} and @{text IndexId}.
\<close>

typedecl snapshot_id
typedecl index_id

text \<open>
  The name of a snapshot, the user-chosen string of the Java's @{text "SnapshotId(name, uuid)"}.
  The model keeps @{type snapshot_id} as the identity of a snapshot (the uuid part) and gives it
  its name by a function, rather than turning @{type snapshot_id} into a pair, so that every
  definition and proof about @{type snapshot_id} is unchanged. The function is a constant that the
  model leaves unspecified: every result holds for every assignment of names to snapshots,
  including assignments that give two snapshots one name, which the repository must then reject
  (@{text SnapshotNameAlreadyInUseException}).
\<close>

typedecl snapshot_name

consts snapshot_name_of :: "snapshot_id \<Rightarrow> snapshot_name"

text \<open>A shard number within an index (the Java uses an @{text int}).\<close>

type_synonym shard_id = nat

subsection \<open>Root repository generation\<close>

text \<open>
  The generation of the root blob @{text "index-<generation>"}. The Java uses a @{text long}
  with three negative sentinel values (@{text "RepositoryData.java:58-68"}).
\<close>

type_synonym generation = int

definition empty_repo_gen :: generation
  where "empty_repo_gen = -1"

definition unknown_repo_gen :: generation
  where "unknown_repo_gen = -2"

definition corrupted_repo_gen :: generation
  where "corrupted_repo_gen = -3"

subsection \<open>UUIDs\<close>

text \<open>
  UUIDs name blobs and snapshots. They are modelled as a datatype with an infinite carrier, so a
  fresh one always exists. That freshly generated UUIDs are distinct (assumption A3) is not a
  property of this type: it is stated as a ghost set of used UUIDs in the global state, and the
  rule that generates a UUID chooses one outside that set. A locale assumption could not express
  it, because freshness is relative to the UUIDs generated so far in the run.
\<close>

datatype uuid = Uuid nat

lemma uuid_infinite: "infinite (UNIV :: uuid set)"
proof
  assume "finite (UNIV :: uuid set)"
  then have "finite (range Uuid)" by (rule finite_subset[OF subset_UNIV])
  moreover have "inj Uuid" by (simp add: inj_def)
  ultimately show False using finite_imageD infinite_UNIV_nat by blast
qed

lemma fresh_uuid_exists: "finite (used :: uuid set) \<Longrightarrow> \<exists>uuid. uuid \<notin> used"
  proof (rule ccontr)
  assume "finite used" and "\<not> (\<exists>uuid. uuid \<notin> used)"
  then have "used = UNIV" by blast
  show False using \<open>finite used\<close> \<open>used = UNIV\<close> uuid_infinite by metis
qed

subsection \<open>Shard generation\<close>

text \<open>
  The generation of a shard's @{text "index-<shard generation>"} blob (@{text ShardGeneration.java}).
  It is a random UUID chosen by the data node. @{text New_shard_generation} is the Java's
  @{text "_new"}: the shard has no previous generation, so there is nothing to read.
\<close>

datatype shard_generation = New_shard_generation | Shard_generation uuid

end
