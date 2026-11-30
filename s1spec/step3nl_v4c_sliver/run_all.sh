#!/bin/sh
# V-1 sliver stage: two independent runs (out/run_A, out/run_B), sequential children, nice 19, then the byte-identity check.
cd /home/claude/s1spec/step3nl_v4c_sliver || exit 1
export PYTHONHASHSEED=0 PYTHONDONTWRITEBYTECODE=1
mkdir -p logs
for R in run_A run_B; do
  rm -rf out/$R; export SLIVER_OUT=/home/claude/s1spec/step3nl_v4c_sliver/out/$R
  for c in garding c3 n3d res3 c2 collect; do
    /usr/bin/time -f "$R $c rc=%x %e s maxrss_kB=%M" nice -n 19 python3 -B /home/claude/s1spec/step3nl_v4c_sliver/sliver.py $c > logs/${R}_$c.log 2> logs/${R}_$c.time; rc=$?
    tail -1 logs/${R}_$c.time; [ $rc -eq 0 ] || exit $rc
  done
done
nice -n 19 python3 -B /home/claude/s1spec/step3nl_v4c_sliver/compare_runs.py > logs/compare_runs.log; rc=$?; cat logs/compare_runs.log; exit $rc
