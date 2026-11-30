#!/usr/bin/env bash
# usage: compile.sh X   (X = file stem in CWFlow/Hairclip/LemmaO/) ; lint, then lq.sh 4000, log with sha256
X=$1; R=/mnt/c/Users/micahw/agents/lean/CWFlow; F=CWFlow/Hairclip/LemmaO/$X.lean
L=/home/claude/s1spec/writeup/lean_wp/WP4/logs/compile_$X.log
{ echo "== $(date '+%F %T %Z') $F"; echo "sha256 $(sha256sum $R/$F | cut -c1-64)"; echo "lines $(wc -l < $R/$F)"
  python3 /home/claude/s1spec/writeup/lean_plan/tools/import_closure.py CWFlow.Hairclip.LemmaO.$X 2>&1 | tail -3
  t0=$(date +%s); nice -n 19 /home/claude/s1spec/writeup/lean_bridge/tools/lq.sh $F 4000; echo "wall=$(( $(date +%s)-t0 ))s"; } > $L 2>&1
tail -60 $L
