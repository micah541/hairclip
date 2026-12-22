#!/bin/bash
# sequential: every stage c3_1, c4_1, c4_2 (skips runs that already have args.json)
cd /home/claude/s1spec/step3nl_v4c_c4transfer
PY=/home/micahw/venv/bin/python3
for st in psi3ip bg2_g3 bloop_rem bloop_pair bloop_forms lem_integrals mod_gram2_g1s4 alin_E0_spec cubic_E0fine e0_strip_drift; do
  for mr in "c3 1" "c4 1" "c4 2"; do
    set -- $mr
    if [ -f runs/$st/$1_$2/args.json ]; then continue; fi
    echo "$(date -Is) start $st $1 $2" >> runs/run_all.log
    $PY -I -B stages.py $st $1 $2 >> runs/run_all.log 2>&1 || echo "$(date -Is) FAILED $st $1 $2" >> runs/run_all.log
  done
done
echo "$(date -Is) ALLDONE" >> runs/run_all.log
