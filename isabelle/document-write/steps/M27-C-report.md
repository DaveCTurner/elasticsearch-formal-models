# M27-C report

## Contracts

System: primary write steps require `holds_doc_id_lock` on the request id;
acquire only when not already held. Live_Version_Map rely (A5) discharged at
System LTS for locked writes.

## Ready for M28

Yes.
