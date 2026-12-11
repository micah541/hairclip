#!/usr/bin/env bash
# resumable: skips files listed in done.txt; stops at first rc!=0
R=/home/claude/s1spec/writeup/lean_wp/TAKEOVER/SPECP
touch $R/done.txt
while read -r f; do
  grep -qxF "$f" $R/done.txt && continue
  echo "### $(date -Is) $f" >> $R/compile.log
  out=$(/mnt/c/Users/micahw/hc_tools/lq_hc.sh "$f" 4000 </dev/null)
  echo "$out" >> $R/compile.log
  line=$(echo "$out" | grep "^== " | tail -1)
  echo "$line" >> $R/summary.txt
  if echo "$line" | grep -q "rc=0 killed=False"; then
    if echo "$out" | grep -q "error"; then echo "STOP(error text) $f" >> $R/summary.txt; exit 1; fi
    echo "$f" >> $R/done.txt
  else echo "STOP $f" >> $R/summary.txt; exit 1; fi
done < $R/order.txt
echo "ALL DONE" >> $R/summary.txt
