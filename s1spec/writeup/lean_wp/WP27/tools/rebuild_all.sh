#!/bin/bash
# sequential recompile of all P3 files in dependency order (queue, 1 thread)
for f in P3Statement Fields Evolution Energy EIInt Gronwall Sob StepsPt Close StepsAlg Steps Glue InductionA InductionB Step7 Step7Poly Step7Conv Main All; do
  /home/claude/s1spec/writeup/lean_bridge/tools/lq.sh CWFlow/Hairclip/P3/$f.lean 4000 > /home/claude/s1spec/writeup/lean_wp/WP27/logs/final_$f.log 2>&1
  echo "$f: $(grep -o 'rc=[0-9]*' /home/claude/s1spec/writeup/lean_wp/WP27/logs/final_$f.log | tail -1) errors=$(grep -c 'error' /home/claude/s1spec/writeup/lean_wp/WP27/logs/final_$f.log)"
done
