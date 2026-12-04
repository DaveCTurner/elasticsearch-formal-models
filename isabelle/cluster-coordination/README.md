# Cluster coordination working model

The `Elasticsearch_Cluster_Coordination` session covers cluster coordination and client
linearizability. See the [shared Isabelle guide](../CLAUDE.md) for the build
and theory development workflow.

For `node_linkD`, append new conjuncts so existing positional references such as
`node_linkD(10)` still refer to the same facts. Splitting a link proof into
`persisted_link` and `transient_link` can help keep automation bounded.
