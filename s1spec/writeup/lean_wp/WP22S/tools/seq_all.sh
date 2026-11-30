#!/bin/bash
# sequential compile of all Cells files in dependency order; source sha256 logged before each compile
OUT=/home/claude/s1spec/writeup/lean_wp/WP22S/logs/compile_seq_final2.txt; : > $OUT
D=/mnt/c/Users/micahw/agents/lean/CWFlow/CWFlow/Hairclip/Cells
for f in ExpQ Defs Table TableCheck Statement Compare Reflected MarchStep Tail Transfer CellsB1 BSBridge Sanity E02SLink All; do
  echo "$(date '+%F %T') sha256 $(sha256sum $D/$f.lean | cut -c1-64) $f.lean" >> $OUT
  /home/claude/s1spec/writeup/lean_wp/WP22S/tools/cc.sh $f 8 40 >> $OUT
done
echo "$(date '+%F %T') done" >> $OUT
