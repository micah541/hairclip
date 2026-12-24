#!/bin/bash
# accuracy study for route A: radii of the exported tube times fac (centres refined; float study, not a proof) -> which f3 rows and gq rows close
D=$(cd "$(dirname "$0")"; pwd); cd "$D"; echo $$ > log/study.pid; export INDEP_PROF=prof_A.pkl INDEP_ADJ=adj_A.pkl
for f in 1e-6 1e-7 1e-8 1e-9 1e-10 1e-12 1e-16; do export INDEP_OUT=outA_$f; mkdir -p $INDEP_OUT
 ./run.sh S_prof scripts/routeA.py $f; ./run.sh S_f3orig scripts/f3orig.py; ./run.sh S_f3_$f scripts/f3.py; ./run.sh S_gam_$f scripts/nl0.py gam
 echo "$f f3 $(grep -c ^PASS log/S_f3_$f.log) pass $(grep -c '^UNDEC\|^FAIL' log/S_f3_$f.log) not; $(tail -n 1 log/S_f3_$f.log) | gam $(grep -c ^PASS log/S_gam_$f.log) pass $(grep -c '^UNDEC\|^FAIL' log/S_gam_$f.log) not; $(tail -n 1 log/S_gam_$f.log) $(date +%T)" >> log/study.txt; done; echo END >> log/study.txt
for q in $(ps -o pid= --sid $(cat run2/log/runall.pid)); do kill -CONT $q; done
