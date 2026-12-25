#!/bin/bash
# lean.sh File1 File2 ... : queued compile, logs out/raw_X.log, stops at first failure
O=/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/P1X/out
for f in "$@"; do bash /mnt/c/Users/micahw/hc_tools/lq_hc.sh CWFlow/Hairclip/P1X/$f.lean 4000 > $O/raw_$f.log 2>&1; grep -q "rc=0 killed" $O/raw_$f.log || { echo "$f FAIL"; exit 1; }; echo "$f OK"; done
