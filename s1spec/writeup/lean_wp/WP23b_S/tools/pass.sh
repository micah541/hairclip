#!/usr/bin/env bash
# final recompile pass, dependency order, run tag $1
for f in NumD1L2Basis NumD1L2Comps NumD1L2 NumD1L2Link DivAlg2 PW2Q PW2W Asm2Stmt Asm2Main PW2Spec; do
  ./compile.sh SAD1/$f.lean $1 > /dev/null 2>&1
  echo "$f: $(grep -E '^== CWFlow' ../logs/raw_${f}_$1.log) | errors $(grep -c 'error' ../logs/raw_${f}_$1.log) | warnings $(grep -c 'warning' ../logs/raw_${f}_$1.log)"
done
