#!/usr/bin/env bash
# usage: chain.sh RUN name1 name2 ...  (compile in order, print errors, stop at first failure)
R=$1; shift; cd /home/claude/s1spec/writeup/lean_wp/K6
for f in "$@"; do tools/kb.sh $f $R > /dev/null 2>&1; echo "== $f"; grep -E "^CWFlow.*error|rc=" logs/raw_${f}_${R}.log | head -12
  grep -q "rc=0" logs/raw_${f}_${R}.log || { echo "STOP at $f"; break; }; done
