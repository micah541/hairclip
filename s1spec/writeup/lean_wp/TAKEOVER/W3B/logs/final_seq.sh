#!/bin/bash
cd /home/claude/s1spec/writeup/lean_wp/TAKEOVER/W3B
for f in FluxM/Num FluxM/Norm FluxM/OneTime FluxM/Bridge FluxM/Producer FluxM/Canon Glue/EndgameCanon4; do
  n=$(basename $f)
  /mnt/c/Users/micahw/hc_tools/lq_hc.sh CWFlow/Hairclip/$f.lean > logs/final_$n.log 2>&1
  echo "$f: $(tail -1 logs/final_$n.log)"
done
