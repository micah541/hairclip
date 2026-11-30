#!/usr/bin/env bash
cd /home/claude/s1spec/writeup/lean_wp/UNITM_S2/out
for r in 1 2; do echo "run$r start $(date '+%F %T')"; nice -n 19 /usr/bin/time -v python3 ../tools/g1_replay.py g1_replay_run$r.json > ../logs/g1_run$r.log 2>&1; echo "run$r rc=$? end $(date '+%F %T')"; done
cmp g1_replay_run1.json g1_replay_run2.json && echo IDENTICAL || echo DIFFER
