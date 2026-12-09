#!/usr/bin/env bash
cd /home/claude/s1spec/writeup/lean_wp/TAKEOVER/W1D
for f in Traj/RepSlice Traj/ModState Traj/EnergyRate Traj/AlphaODE TipRay/Gen TipRay/Crude TipRay/JetsShrinker; do
  n=${f//\//_}
  echo "$(date +%T) start $f" >> logs/recompile_seq.log
  /mnt/c/Users/micahw/hc_tools/lq_hc.sh CWFlow/Hairclip/$f.lean > logs/r_$n.log 2>&1 < /dev/null
  echo "$(date +%T) done $f: $(tail -3 logs/r_$n.log | tr '\n' ' ')" >> logs/recompile_seq.log
done
