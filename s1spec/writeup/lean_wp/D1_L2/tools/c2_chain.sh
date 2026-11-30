#!/usr/bin/env bash
# usage: c2_chain.sh RUN file1 file2 ...  -- compile in order, stop at the first rc!=0
W=/home/claude/s1spec/writeup/lean_wp/D1_L2; run=$1; shift
for f in "$@"; do
  $W/tools/compile.sh SAD1/$f.lean $run >/dev/null 2>&1
  if ! grep -q "rc=0 killed" $W/logs/raw_${f}_${run}.log; then echo "FAIL $f"; exit 1; fi
  echo "OK $f"
done
