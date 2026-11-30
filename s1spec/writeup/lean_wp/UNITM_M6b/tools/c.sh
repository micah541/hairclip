#!/usr/bin/env bash
# compile one ModM file via lq.sh 4000, log to UNITM_M6b/logs/c_<name>_<tag>.log
n=$1; t=$2
/home/claude/s1spec/writeup/lean_bridge/tools/lq.sh CWFlow/Hairclip/ModM/$n.lean 4000 > /home/claude/s1spec/writeup/lean_wp/UNITM_M6b/logs/c_${n}_${t}.log 2>&1
grep -v "^warning\|linter\|^Note\|set_option" /home/claude/s1spec/writeup/lean_wp/UNITM_M6b/logs/c_${n}_${t}.log | grep -A7 "error" | head -${3:-60}
tail -1 /home/claude/s1spec/writeup/lean_wp/UNITM_M6b/logs/c_${n}_${t}.log
