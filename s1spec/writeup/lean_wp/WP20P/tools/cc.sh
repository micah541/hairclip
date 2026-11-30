#!/usr/bin/env bash
# usage: cc.sh TAG Name1 Name2 ...   (E02S module names; compiles one at a time via lq.sh 4000; stops on first error)
tag=$1; shift
L=/home/claude/s1spec/writeup/lean_wp/WP20P/logs; mkdir -p $L
for n in "$@"; do
  f=CWFlow/Hairclip/E02S/$n.lean
  case $n in */*) f=CWFlow/Hairclip/$n.lean;; esac
  b=$(basename $n)
  sha256sum /mnt/c/Users/micahw/agents/lean/CWFlow/$f > $L/sha_${b}_$tag.txt
  /home/claude/s1spec/writeup/lean_bridge/tools/lq.sh $f 4000 > $L/raw_${b}_$tag.log 2>&1


  rc=$(grep -o "rc=[0-9-]*" $L/raw_${b}_$tag.log | tail -1)
  echo "$(date +%H:%M:%S) $n $rc" >> $L/cc_$tag.txt
  if ! grep -q "rc=0" $L/raw_${b}_$tag.log || grep -q "error:" $L/raw_${b}_$tag.log; then echo "STOP at $n" >> $L/cc_$tag.txt; exit 1; fi
done
echo DONE >> $L/cc_$tag.txt
