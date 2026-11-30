#!/usr/bin/env bash
# lint + token scan + guard count over the D1_PW0 files; pre-existing hash check
H=/mnt/c/Users/micahw/agents/lean/CWFlow/CWFlow/Hairclip; W=/home/claude/s1spec/writeup/lean_wp/D1_PW0
F="$H/SAProof/LemmaLPw.lean"
for f in PW0Gen PW0Coef PW0Base PW0Num PW0Ytil PW0Ramp PW0Pt PW0Int PW0Piece PW0PieceR PW0Rate PW0Rate2 PW0Split PW0Final; do F="$F $H/SAD1/$f.lean"; done
python3 /home/claude/s1spec/writeup/lean_wp/R_K6/tools/int_lint.py $F | tail -1
python3 /home/claude/s1spec/writeup/lean_wp/WP23a_L2/tools/int_plus_lint.py $F | tail -1
echo "token scan: $(grep -nE '\bsorry\b|\baxiom\b|native_decide|implemented_by|maxHeartbeats|\badmit\b' $F | grep -v ':\s*--' | wc -l) hits"
echo "bare import Mathlib: $(grep -nE '^import Mathlib\s*$' $F | wc -l)"
echo "guards: $(grep -c '#guard_msgs' $F | awk -F: '{s+=$2} END {print s}')"
echo "lines: $(cat $F | wc -l)"
cd $H && sha256sum -c $W/logs/pre_existing_SHA256SUMS.txt 2>&1 | grep -v ': OK$' | head; echo "pre-existing check done"
