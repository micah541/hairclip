#!/usr/bin/env bash
# final recompile pass of all D1_L1 files in dependency order (retry once on a transient missing-olean error)
W=/home/claude/s1spec/writeup/lean_wp/D1_L1
for f in $(python3 $W/tools/order.py); do
  for t in 1 2 3; do
    $W/tools/compile.sh SAD1/$f.lean final$t >/dev/null 2>&1
    log=$W/logs/raw_${f}_final$t.log
    if grep -q "does not exist" $log; then echo "$f try $t: transient olean, retry"; sleep 30; continue; fi
    break
  done
  echo "$f $(grep -o 'rc=[0-9]' $log | head -1) errors=$(grep -c ': error' $log) sorry=$(grep -c 'declaration uses .sorry' $log) $(grep 'sha256 end' $log | cut -c12-27)"
done
