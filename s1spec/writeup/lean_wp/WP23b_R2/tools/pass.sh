#!/usr/bin/env bash
# WP23b_R2 recompile pass of the changed files and their dependents, dependency order, run tag $1
cd /home/claude/s1spec/writeup/lean_wp/WP23b_R2/tools
for f in NumD1L2Basis NumD1L2Comps NumD1L2 NumD1L2Link Asm2Stmt PW2Spec Asm2Main; do
  ./compile.sh SAD1/$f.lean $1 > /dev/null 2>&1
  echo "$f: $(grep -E '^rc=' ../logs/raw_${f}_$1.log) | errors $(grep -c 'error' ../logs/raw_${f}_$1.log) | warnings $(grep -c 'warning' ../logs/raw_${f}_$1.log)"
done
echo PASS_DONE
