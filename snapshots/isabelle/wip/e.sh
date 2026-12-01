#!/bin/sh
# usage: e.sh THEORY : check the theory over the base heap, print the first failure compactly
cd ~/src/elasticsearch-formal-models/snapshots/isabelle
N=70 CT=${CT:-20} T=170 sh wip/pt.sh "$@" 2>&1 | cut -c1-220 | grep -v "^\*\*\*   *\(system\|sys\|⦇\|root\|takeover\|then\|else\|if\|generation\|pending\)" | head -${H:-45}
