#!/usr/bin/env bash
# usage: compile.sh Sub/X   -> lint + compile CWFlow/Hairclip/Sub/X.lean via lq.sh 4000; log logs/raw_<X>_<n>.log with sha256
W=/home/claude/s1spec/writeup/lean_wp/WP19e; R=/mnt/c/Users/micahw/agents/lean/CWFlow
f=CWFlow/Hairclip/$1.lean; b=$(echo $1 | tr '/' '_'); n=1; while [ -e $W/logs/raw_${b}_$n.log ]; do n=$((n+1)); done
L=$W/logs/raw_${b}_$n.log
mod=CWFlow.Hairclip.$(echo $1 | tr '/' '.')
lint=$(nice -n 19 python3 /home/claude/s1spec/writeup/lean_plan/tools/import_closure.py $mod 2>&1 | tail -3)
sha=$(sha256sum $R/$f | cut -d' ' -f1)
{ echo "# $(date -Is) compile $f sha256=$sha"; echo "# lint: $lint"; nice -n 19 /home/claude/s1spec/writeup/lean_bridge/tools/lq.sh $f 4000; echo "# end $(date -Is) source sha256 at end=$(sha256sum $R/$f | cut -d' ' -f1)"; } > $L 2>&1
grep -v "^lock busy\|^free commit" $L | head -80; echo "LOG: $L"
