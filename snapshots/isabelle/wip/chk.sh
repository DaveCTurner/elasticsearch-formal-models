#!/bin/sh
# usage: chk.sh THEORY LEMMA... : check only those lemmas of the theory (others sorried); scratch session; restores the file
cd ~/src/elasticsearch-formal-models/snapshots/isabelle
th=$1; shift; cp $th.thy /tmp/chk.orig
python3 wip/blank.py $th.thy "$@"
wip/rest.sh $th
cp /tmp/chk.orig $th.thy
