#!/usr/bin/env bash
# G1 final double run: same relative argv in two directories -> byte-identical outputs expected
B=/home/claude/s1spec/writeup/lean_wp/UNITM_S2
for r in 1 2; do
  cd $B/out/run$r
  echo "run$r replay start $(date '+%F %T')"; nice -n 19 /usr/bin/time -v python3 ../../tools/g1_replay.py g1_replay.json > $B/logs/g1_replay_run$r.log 2>&1; echo "rc=$? $(date '+%F %T')"
  echo "run$r defs start $(date '+%F %T')"; nice -n 19 /usr/bin/time -v python3 ../../tools/g1_defs.py g1_defs.json 6 > $B/logs/g1_defs_run$r.log 2>&1; echo "rc=$? $(date '+%F %T')"
done
cd $B/out; for f in g1_replay.json g1_defs.json; do cmp run1/$f run2/$f && echo "$f IDENTICAL" || echo "$f DIFFER"; done
