#!/usr/bin/env bash
# WP20R run Y: recompile E02S.Hyp and its 22 E02S dependants in topological order
cd /home/claude/s1spec/writeup/lean_wp/WP20R
L=/mnt/c/Users/micahw/agents/lean/CWFlow/CWFlow/Hairclip/E02S
for f in Hyp Statement B1c16 ProofsA ProofsSpec Drho ProofsSups Sanity Split E2Comm E0CommDefs E0Comm Gard2 NlHair NlIdent NlCub NlCubData NlCore NlStrip NlAsm1 NlAsm2 NlAsm3 All; do
  sha256sum $L/$f.lean > logs/sha_${f}_Y_pre.txt
  /home/claude/s1spec/writeup/lean_bridge/tools/lq.sh CWFlow/Hairclip/E02S/$f.lean 4000 > logs/raw_${f}_Y.log 2>&1
  sha256sum $L/$f.lean > logs/sha_${f}_Y_post.txt
  r=$(grep -o 'rc=[0-9]*' logs/raw_${f}_Y.log | tail -1)
  echo "$f $r $(cmp -s logs/sha_${f}_Y_pre.txt logs/sha_${f}_Y_post.txt && echo same || echo CHANGED)" >> logs/cc_Y.txt
  [ "$r" = "rc=0" ] || { echo STOP >> logs/cc_Y.txt; exit 1; }
done
echo DONE >> logs/cc_Y.txt
