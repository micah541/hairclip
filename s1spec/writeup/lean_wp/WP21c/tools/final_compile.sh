#!/usr/bin/env bash
# WP-21c: final per-file compile pass in dependency order, with source sha256 before/after.
R=/mnt/c/Users/micahw/agents/lean/CWFlow
L=/home/claude/s1spec/writeup/lean_wp/WP21c/logs
for f in Statement T1 EnergyV2 Common HairT138 IRT246 ModL2 ModL2b Coef9 NlowD T5Prim T5Z1L2 T5IRL2 JoinL2 Level2 All; do
  src=$R/CWFlow/Hairclip/EI2/$f.lean
  { echo "sha256_start $(sha256sum $src | cut -c1-64) $(date -Iseconds)";
    /home/claude/s1spec/writeup/lean_bridge/tools/lq.sh CWFlow/Hairclip/EI2/$f.lean 4000;
    echo "sha256_end $(sha256sum $src | cut -c1-64) $(date -Iseconds)"; } > $L/final_$f.log 2>&1
done
echo DONE > $L/final_DONE
