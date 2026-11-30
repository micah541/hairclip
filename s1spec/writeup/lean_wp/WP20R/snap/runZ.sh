#!/usr/bin/env bash
# WP20R clean run Z: compile the new E02S files one at a time in dependency order (lq.sh, 4000 MB), with source hashes
cd /home/claude/s1spec/writeup/lean_wp/WP20R
L=/mnt/c/Users/micahw/agents/lean/CWFlow/CWFlow/Hairclip/E02S
for f in NlJet NlCurvJet NlCurvFun NlLine NlIBPCurv NlTaylor NlLin NlDrift NlHair NlIdent NlCub NlCubData NlCore NlStrip NlAsm1 NlAsm2 NlAsm3 All; do
  sha256sum $L/$f.lean > logs/sha_${f}_Z_pre.txt
  /home/claude/s1spec/writeup/lean_bridge/tools/lq.sh CWFlow/Hairclip/E02S/$f.lean 4000 > logs/raw_${f}_Z.log 2>&1
  sha256sum $L/$f.lean > logs/sha_${f}_Z_post.txt
  echo "$f $(grep -o 'rc=[0-9]*' logs/raw_${f}_Z.log | tail -1) $(cmp -s logs/sha_${f}_Z_pre.txt logs/sha_${f}_Z_post.txt && echo same || echo CHANGED)" >> logs/cc_Z.txt
done
echo DONE >> logs/cc_Z.txt
