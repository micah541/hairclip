#!/usr/bin/env bash
# compile modules in order, stop at first failure; prints error summary
cd /home/claude/s1spec/writeup/lean_wp/WP15b
for m in "$@"; do
  ./compile.sh $m > /dev/null 2>&1
  b=$(echo $m | tr '/' '_'); L=$(ls -t logs/raw_${b}_*.log | head -1)
  echo "== $L"; grep -v "^lock\|^free" $L | grep -A14 -E "error" | head -60; grep "rc=" $L | tail -1
  grep -q "rc=0" $L || exit 1
done
