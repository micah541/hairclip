#!/usr/bin/env bash
# usage: cc.sh <Name> <tag>   compile CWFlow/Hairclip/EI/<Name>.lean, log to logs/raw_<Name>_<tag>.log with sha256 start/end + lint
set -u
D=/home/claude/s1spec/writeup/lean_wp/WP21d; R=/mnt/c/Users/micahw/agents/lean/CWFlow
f=CWFlow/Hairclip/EI/$1.lean; L=$D/logs/raw_$1_$2.log; mkdir -p $D/logs
{ echo "# $(date -Is) $f"; echo "sha256_start $(sha256sum $R/$f | cut -c1-64)";
  cd $R; python3 /home/claude/s1spec/writeup/lean_plan/tools/import_closure.py CWFlow.Hairclip.EI.$1 2>&1 | tail -2;
  python3 /home/claude/s1spec/writeup/lean_wp/R_K6/tools/int_lint.py $R/$f; echo "int_lint rc=$?";
  grep -nE "\bsorry\b|^axiom|native_decide|implemented_by|maxHeartbeats" $R/$f && echo TOKENS_FOUND || echo "token scan 0";
  /home/claude/s1spec/writeup/lean_bridge/tools/lq.sh $f 4000;
  echo "sha256_end $(sha256sum $R/$f | cut -c1-64)"; } > $L 2>&1
grep -E "error|rc=|heavy|int_lint|token|sha256" $L | head -40
