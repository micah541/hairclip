#!/usr/bin/env bash
# robust final pass: before each compile wait until no lake.exe is running; retry on a transient missing olean
W=/home/claude/s1spec/writeup/lean_wp/D1_L1
for f in $(python3 $W/tools/order.py); do
  t=0
  while true; do
    t=$((t+1))
    until ! tasklist.exe 2>/dev/null | grep -qi "lake.exe"; do sleep 30; done
    $W/tools/compile.sh SAD1/$f.lean p$t >/dev/null 2>&1
    log=$W/logs/raw_${f}_p$t.log
    if grep -q "does not exist" $log && [ $t -lt 8 ]; then sleep 30; continue; fi
    break
  done
  echo "$f try$t $(grep -o 'rc=[0-9]' $log | head -1) errors=$(grep -c ': error' $log) sorry=$(grep -c 'declaration uses .sorry' $log) $(grep 'sha256 end' $log | cut -c12-27)"
done
echo "pass done $(date -Is)"
