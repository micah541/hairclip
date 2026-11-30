#!/usr/bin/env bash
# R_OUT2 recompile pass: regenerated NumD1L2* and every already-compiled level-2 dependent, dependency order, one at a time; run tag $1
cd /home/claude/s1spec/writeup/lean_wp/R_OUT2/lean/tools
for f in NumD1L2Basis NumD1L2Comps NumD1L2 NumD1L2Link PW2Q PW2W Asm2Stmt Asm2Main PW2Spec PW2CrossCore PW2Cross Asm2LBDiv Asm2LBId PW2L4Gen PW2L4Defs PW2Ytil PW2Split PW2Rate; do
  ./compile.sh SAD1/$f.lean $1 > /dev/null 2>&1
  echo "$f: $(grep -E '^rc=' ../logs/raw_${f}_$1.log) | errors $(grep -c 'error' ../logs/raw_${f}_$1.log) | warnings $(grep -c 'warning' ../logs/raw_${f}_$1.log) | $(date -Is)"
done
echo PASS_DONE
