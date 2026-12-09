#!/usr/bin/env bash
# compile Flux3 files in order via lq_hc.sh; skip while a lake build runs; stop on first failure
cd /mnt/c/Users/micahw
LOG=/home/claude/s1spec/writeup/lean_wp/TAKEOVER/W1C/compile_$(date +%H%M).log
for f in "$@"; do
  while cmd.exe /c tasklist 2>/dev/null | grep -qi lake.exe; do sleep 30; done
  out=$(/mnt/c/Users/micahw/hc_tools/lq_hc.sh CWFlow/Hairclip/Flux3/$f.lean 2>&1 | tr -d '\r' | grep -v "UNC\|CMD.EXE\|wsl.localhost\|lock busy\|free commit")
  echo "$out" >> $LOG
  echo "$out" | tail -40
  echo "$out" | grep -q "rc=0 " || { echo "STOP at $f"; exit 1; }
  echo "$out" | grep -q "error" && { echo "STOP (error text) at $f"; exit 1; }
done
echo ALLOK
