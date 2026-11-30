#!/usr/bin/env bash
# WP20R run X: clean compile of the round-2 files (E2) and All, one at a time, with source hashes
cd /home/claude/s1spec/writeup/lean_wp/WP20R
L=/mnt/c/Users/micahw/agents/lean/CWFlow/CWFlow/Hairclip/E02S
for f in NlAsm3 E2D000 E2Nl1 E2Nl2 E2Nl3 All; do
  sha256sum $L/$f.lean > logs/sha_${f}_X_pre.txt
  /home/claude/s1spec/writeup/lean_bridge/tools/lq.sh CWFlow/Hairclip/E02S/$f.lean 4000 > logs/raw_${f}_X.log 2>&1
  sha256sum $L/$f.lean > logs/sha_${f}_X_post.txt
  echo "$f $(grep -o 'rc=[0-9]*' logs/raw_${f}_X.log | tail -1) $(cmp -s logs/sha_${f}_X_pre.txt logs/sha_${f}_X_post.txt && echo same || echo CHANGED)" >> logs/cc_X.txt
done
echo DONE >> logs/cc_X.txt
