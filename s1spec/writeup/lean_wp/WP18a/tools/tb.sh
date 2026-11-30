#!/usr/bin/env bash
# usage: tb.sh <Name> <run#>   compiles CWFlow/Hairclip/Toolkit/<Name>.lean: import lint, int_lint, token scan,
# sha256 before/after, lq.sh 4000 (one at a time), log to WP18a/logs/raw_<Name>_<run>.log
set -u
N=$1; R=$2; REPO=/mnt/c/Users/micahw/agents/lean/CWFlow; F=CWFlow/Hairclip/Toolkit/$N.lean
LOG=/home/claude/s1spec/writeup/lean_wp/WP18a/logs/raw_${N}_${R}.log
{
echo "== $(date -Is) WP18a compile $F run $R"
echo "sha256_start $(sha256sum $REPO/$F | cut -c1-64)"
nice -n 19 python3 /home/claude/s1spec/writeup/lean_plan/tools/import_closure.py CWFlow.Hairclip.Toolkit.$N 2>&1 | tail -1
echo "int_lint: $(python3 /home/claude/s1spec/writeup/lean_wp/R_K6/tools/int_lint.py $REPO/$F >/dev/null 2>&1; echo rc=$?)"
python3 /home/claude/s1spec/writeup/lean_wp/R_K6/tools/int_lint.py $REPO/$F 2>&1 | tail -5
echo "token scan: $(grep -nE '\bsorry\b|\baxiom\b|native_decide|implemented_by|maxHeartbeats|\badmit\b|\bunsafe\b' $REPO/$F | wc -l) hits"
grep -nE '\bsorry\b|\baxiom\b|native_decide|implemented_by|maxHeartbeats|\badmit\b|\bunsafe\b' $REPO/$F
/home/claude/s1spec/writeup/lean_bridge/tools/lq.sh $F 4000
echo "sha256_end $(sha256sum $REPO/$F | cut -c1-64)"
echo "== $(date -Is) done"
} 2>&1 | tee $LOG | grep -vE "^lock busy|^free commit" | tail -60
