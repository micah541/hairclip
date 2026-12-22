#!/bin/bash
# double run (out, out_run2), one process at a time, watchdog 800 MB; then exact comparison
set -e; cd /home/claude/s1spec/step3nl_v4c_premises; export PYTHONHASHSEED=0 PYTHONDONTWRITEBYTECODE=1
for O in out out_run2; do for s in s1_arms step4_clock misc_checks mk_tags; do
  PREM_OUT=$PWD/$O python3 -I -B tools/watchdog.py python3 -I -B $s.py > logs/${O}_$s.log 2> logs/${O}_$s.err; done; done
diff -r out out_run2 && for s in s1_arms step4_clock misc_checks mk_tags; do diff logs/out_$s.log logs/out_run2_$s.log; done && echo "DOUBLE RUN IDENTICAL"
sha256sum *.py run_all.sh tools/*.py out/*.json out/PROPOSED_TAGS.txt > SHA256SUMS
