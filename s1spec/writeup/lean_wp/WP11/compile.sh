#!/usr/bin/env bash
# usage: compile.sh X   (X relative to CWFlow/Hairclip, no .lean) -> lint + lq.sh 4000, log logs/raw_X_<n>.log with sha256
W=/home/claude/s1spec/writeup/lean_wp/WP11; R=/mnt/c/Users/micahw/agents/lean/CWFlow
f=CWFlow/Hairclip/$1.lean; b=$(echo $1 | tr '/' '_'); n=1; while [ -e $W/logs/raw_${b}_$n.log ]; do n=$((n+1)); done
L=$W/logs/raw_${b}_$n.log
sha=$(sha256sum $R/$f | cut -d' ' -f1)
lint=$(nice -n 19 python3 /home/claude/s1spec/writeup/lean_plan/tools/import_closure.py CWFlow.Hairclip.$(echo $1 | tr '/' '.') 2>&1 | tail -3)
echo "# lint: $lint" > $L
case "$lint" in *"heavy=[]"*) ;; *) echo "LINT FAIL: $lint"; exit 3;; esac
{ echo "# $(date -Is) compile $f sha256=$sha"; nice -n 19 /home/claude/s1spec/writeup/lean_bridge/tools/lq.sh $f 4000; echo "# end $(date -Is) source sha256 at end=$(sha256sum $R/$f | cut -d' ' -f1)"; } >> $L 2>&1
grep -v "^lock busy\|^free commit" $L | tail -${2:-45}; echo "LOG: $L"
