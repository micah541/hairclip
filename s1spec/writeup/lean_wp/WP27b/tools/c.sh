#!/bin/bash
# usage: c.sh <P3 module name> <tag>  -- logs sha256 + timestamps to LOG.md, compiles via the shared queue
R=/home/claude/s1spec/writeup/lean_wp/WP27b; f=$1; tag=$2
src=/mnt/c/Users/micahw/agents/lean/CWFlow/CWFlow/Hairclip/P3/$f.lean
echo "$(date -Is) start $f ($tag) sha256 $(sha256sum $src | cut -c1-64)" >> $R/LOG.md
nice -n 19 /home/claude/s1spec/writeup/lean_bridge/tools/lq.sh CWFlow/Hairclip/P3/$f.lean 4000 | grep -v "lock busy\|waiting" > $R/logs/${f}_$tag.log 2>&1
echo "$(date -Is) end $f ($tag) $(grep -o 'rc=[0-9]* killed=[A-Za-z]*' $R/logs/${f}_$tag.log | tail -1) errors=$(grep -c ': error' $R/logs/${f}_$tag.log) sha256 $(sha256sum $src | cut -c1-64)" >> $R/LOG.md
tail -1 $R/LOG.md
