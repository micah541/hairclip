#!/usr/bin/env bash
cd /mnt/c/Users/micahw/agents/lean/CWFlow || exit 2
L=/home/claude/s1spec/writeup/lean_wp/WP5/logs
for f in NumbersCore NumbersCone NumbersFar NumbersHeadline; do
  p=CWFlow/Hairclip/LemmaO/$f.lean
  { echo "# $p sha256 $(sha256sum $p | cut -d' ' -f1)  $(date -Iseconds)"
    python3 /home/claude/s1spec/writeup/lean_plan/tools/import_closure.py CWFlow.Hairclip.LemmaO.$f | tail -1
    /home/claude/s1spec/writeup/lean_bridge/tools/lq.sh $p 4000 2>&1 | grep -v "lock busy"; } > $L/compile_$f.log
done
echo ALLDONE > $L/final_done
