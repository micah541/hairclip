#!/bin/bash
# order of the whole run. python processes one at a time.
D=$(cd "$(dirname "$0")"; pwd); cd "$D"; echo $$ > log/master.pid
p=$(cat log/chain.pid); while kill -0 $p 2>/dev/null; do sleep 2; done; sleep 2
if [ -f scripts/chain_new.py ]; then cp log/chain.log log/chain_run1.log; mv out/chain.json out/chain_run1.json; sha256sum data/prof_sf.pkl > log/prof_sf_run1.sha; mv scripts/chain.py log/chain_run1.py.txt; mv scripts/chain_new.py scripts/chain.py; fi
[ -f data/prof_sf1.pkl ] || ./run.sh chain scripts/chain.py
for m in badk0 badp0 badtail; do ./run.sh neg_$m scripts/chain.py $m; done
./run.sh contain scripts/contain.py
mkdir -p outA; INDEP_PROF=prof_A.pkl INDEP_ADJ=adj_A.pkl INDEP_OUT=outA ./runall.sh queueA.txt
./runall.sh queue_all.txt
