#!/usr/bin/env bash
# usage: rc.sh <EIS|SA> <Name> <run>   compiles CWFlow/Hairclip/<pkg>/<Name>.lean: import-closure lint, int_lint, token scan,
# sha256 before/after, lq.sh 4000 (one at a time), log in RC1_FIX/logs/raw_<pkg>_<Name>_<run>.log  (from WP21S/tools/kb.sh)
set -u
P=$1; N=$2; R=$3; REPO=/mnt/c/Users/micahw/agents/lean/CWFlow; F=CWFlow/Hairclip/$P/$N.lean
LOG=/home/claude/s1spec/writeup/lean_wp/RC1_FIX/logs/raw_${P}_${N}_${R}.log
{
echo "== $(date -Is) RC1_FIX compile $F run $R"
echo "sha256_start $(sha256sum $REPO/$F | cut -c1-64)"
python3 /home/claude/s1spec/writeup/lean_plan/tools/import_closure.py CWFlow.Hairclip.$P.$N 2>&1 | tail -1
echo "int_lint: $(python3 /home/claude/s1spec/writeup/lean_wp/R_K6/tools/int_lint.py $REPO/$F 2>&1 | tail -3)"
echo "token scan: $(grep -nE '\bsorry\b|\baxiom\b|native_decide|implemented_by|maxHeartbeats|\badmit\b|\bunsafe\b' $REPO/$F | wc -l) hits"
grep -nE '\bsorry\b|\baxiom\b|native_decide|implemented_by|maxHeartbeats|\badmit\b|\bunsafe\b' $REPO/$F
nice -n 19 /home/claude/s1spec/writeup/lean_bridge/tools/lq.sh $F 4000
echo "sha256_end $(sha256sum $REPO/$F | cut -c1-64)"
echo "== $(date -Is) done"
} 2>&1 | tee $LOG | grep -vE "^lock busy|^free commit" | tail -60
