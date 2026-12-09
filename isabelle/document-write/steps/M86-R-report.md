# M86-R report

Replication group is now the in-sync allocation set sampled at primary-applied
time; fan-out and responses cannot invent ids outside `rop_targets`. A3
composition for ack/group is closed; replica apply still sits under A5.
