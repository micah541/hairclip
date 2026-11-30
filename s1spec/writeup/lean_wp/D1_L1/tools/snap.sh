#!/usr/bin/env bash
# snapshot the final D1_L1 Lean files into snap/ with SHA256SUMS (overwrites the snapshot set)
H=/mnt/c/Users/micahw/agents/lean/CWFlow/CWFlow/Hairclip/SAD1; W=/home/claude/s1spec/writeup/lean_wp/D1_L1
for f in $(python3 $W/tools/order.py); do cp $H/$f.lean $W/snap/; done
cd $W/snap && sha256sum $(python3 $W/tools/order.py | sed 's/\([A-Za-z0-9]*\)/\1.lean/g') > SHA256SUMS_final.txt && wc -l SHA256SUMS_final.txt
