#!/usr/bin/env bash
# sequential recompile of HJW/* after the Defs/Bridge docstring + F-4 edits
for f in HJW/Defs HJW/Phi HJW/Num HJW/Window HJW/Bridge HJW/All; do
  /mnt/c/Users/micahw/hc_tools/lq_hc.sh CWFlow/Hairclip/$f.lean > logs/$(echo $f | tr / _).log 2>&1
  tail -1 logs/$(echo $f | tr / _).log
  grep -q "rc=0 killed=False" logs/$(echo $f | tr / _).log || { echo "STOP at $f"; exit 1; }
done
