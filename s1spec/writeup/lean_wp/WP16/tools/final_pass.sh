#!/usr/bin/env bash
# final ordered compile of the WP-16 files with sha256 and lint; logs in WP16/logs/final_*.log
cd /home/claude/s1spec/writeup/lean_wp/WP16
R=/mnt/c/Users/micahw/agents/lean/CWFlow
for f in GraphOpDefs GraphOpAlgebra GraphOpStatement GraphOpAssemble GraphOpKssStages GraphOpFrenet GraphOpKss GraphOpReparam GraphOpMain; do
  sha=$(sha256sum $R/CWFlow/Hairclip/$f.lean | cut -d' ' -f1)
  lint=$(cd $R && python3 /home/claude/s1spec/writeup/lean_plan/tools/import_closure.py CWFlow.Hairclip.$f 2>&1 | tail -1 | grep -o "[0-9]* MB total.*heavy=.*" | sed 's/mathlib.*heavy/heavy/')
  /home/claude/s1spec/writeup/lean_bridge/tools/lq.sh CWFlow/Hairclip/$f.lean 4000 | grep -v "lock busy" > logs/final_$f.log 2>&1
  echo "$f sha256=$sha lint=[$lint] $(tail -1 logs/final_$f.log) errors=$(grep -c 'error' logs/final_$f.log)"
done
