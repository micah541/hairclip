#!/usr/bin/env bash
# usage: compile_seq.sh listfile [start_index]  -- compile files in order via lq_hc.sh; stop at first failure.
W=/home/claude/s1spec/writeup/lean_wp/TAKEOVER/WAVE0; L=$1; s=${2:-1}; i=0
while read -r f; do
  i=$((i+1)); [ $i -lt $s ] && continue
  n=$(echo $f | sed 's#CWFlow/Hairclip/##; s#/#_#g; s#\.lean##')
  t0=$(date +%s)
  /mnt/c/Users/micahw/hc_tools/lq_hc.sh $f 4000 < /dev/null > $W/logs/c_$n.log 2>&1
  last=$(grep "^== " $W/logs/c_$n.log | tail -1)
  echo "$(date '+%F %T') [$i] $f :: $last ($(( $(date +%s)-t0 ))s wall)" >> $W/logs/compile_seq.log
  echo "$last" | grep -q "rc=0 killed=False" || { echo "STOP at $i $f" >> $W/logs/compile_seq.log; exit 1; }
  if grep -qiE "error|declaration uses 'sorry'" $W/logs/c_$n.log; then echo "STOP (error/sorry text) at $i $f" >> $W/logs/compile_seq.log; exit 1; fi
done < $L
echo "ALL DONE" >> $W/logs/compile_seq.log
