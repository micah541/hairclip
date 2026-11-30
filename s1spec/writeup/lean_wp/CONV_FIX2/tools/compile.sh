#!/usr/bin/env bash
# usage: compile.sh SA/Defs.lean RUN   -- lint (import closure + int_lint + token scan), lq.sh 4000, log with sha256 at start and end
f=$1; run=$2; R=/mnt/c/Users/micahw/agents/lean/CWFlow; W=/home/claude/s1spec/writeup/lean_wp/CONV_FIX2
base=$(basename $f .lean); log=$W/logs/raw_${base}_${run}.log
mod=CWFlow.Hairclip.$(echo ${f%.lean} | tr / .)
{
echo "== $(date -Is) $f run $run"
echo "sha256 start $(sha256sum $R/CWFlow/Hairclip/$f | cut -c1-64)"
python3 /home/claude/s1spec/writeup/lean_plan/tools/import_closure.py $mod | tail -1
python3 /home/claude/s1spec/writeup/lean_wp/R_K6/tools/int_lint.py $R/CWFlow/Hairclip/$f
python3 /home/claude/s1spec/writeup/lean_wp/WP23a_L2/tools/int_plus_lint.py $R/CWFlow/Hairclip/$f | tail -2
echo "token scan: $(grep -nE '\bsorry\b|\baxiom\b|native_decide|implemented_by|maxHeartbeats|\badmit\b' $R/CWFlow/Hairclip/$f | grep -v '^\s*--' | wc -l) hits (lines: $(grep -nE '\bsorry\b|\baxiom\b|native_decide|implemented_by|maxHeartbeats|\badmit\b' $R/CWFlow/Hairclip/$f | cut -d: -f1 | tr '\n' ' '))"
nice -n 19 /home/claude/s1spec/writeup/lean_bridge/tools/lq.sh CWFlow/Hairclip/$f 4000
echo "rc=$?"
echo "sha256 end $(sha256sum $R/CWFlow/Hairclip/$f | cut -c1-64)"
} > $log 2>&1
tail -40 $log
