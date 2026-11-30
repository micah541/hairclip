#!/usr/bin/env bash
# recompile ModM files whose import closure contains E02S.Hyp (coordinator note), dependency order
L=/home/claude/s1spec/writeup/lean_bridge/tools/lq.sh
for f in Statement Exports Pieces Bridges E0Facts FromHyp E02Hair ContSetM FFields FFDerive All; do
  echo "=== $f $(date '+%H:%M:%S')"
  $L CWFlow/Hairclip/ModM/$f.lean 4000
  echo "=== rc=$? $f $(date '+%H:%M:%S')"
done
