#!/usr/bin/env bash
# usage: kb.sh <Name> <run#>   compiles CWFlow/Hairclip/K6/<Name>.lean: lint, sha256 before/after, lq.sh 4000, log
set -u
N=$1; R=$2; REPO=/mnt/c/Users/micahw/agents/lean/CWFlow; F=CWFlow/Hairclip/K6/$N.lean
LOG=/home/claude/s1spec/writeup/lean_wp/K6/logs/raw_${N}_${R}.log
{
echo "== $(date -Is) K6 compile $F run $R"
echo "sha256_start $(sha256sum $REPO/$F | cut -c1-64)"
python3 /home/claude/s1spec/writeup/lean_plan/tools/import_closure.py CWFlow.Hairclip.K6.$N 2>&1 | tail -1
echo "token scan: $(grep -nE '\bsorry\b|\baxiom\b|native_decide|implemented_by|maxHeartbeats|\badmit\b|\bunsafe\b' $REPO/$F | grep -v '^\s*[0-9]*:\s*--' | wc -l) hits"
grep -nE '\bsorry\b|\baxiom\b|native_decide|implemented_by|maxHeartbeats|\badmit\b|\bunsafe\b' $REPO/$F
/home/claude/s1spec/writeup/lean_bridge/tools/lq.sh $F 4000
echo "sha256_end $(sha256sum $REPO/$F | cut -c1-64)"
echo "== $(date -Is) done"
} 2>&1 | tee $LOG | grep -vE "^lock busy|^free commit" | tail -60
