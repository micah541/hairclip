#!/usr/bin/env bash
# compile the named P2 files one after another; stop at the first failure
cd /mnt/c/Users/micahw/hairclip; T=s1spec/writeup/lean_wp/TAKEOVER/P2L1
for f in "$@"; do bash /mnt/c/Users/micahw/hc_tools/lq_hc.sh CWFlow/Hairclip/P2/$f.lean 4000 > $T/raw/$f.log 2>&1; echo "== $f"; grep -v "lock busy" $T/raw/$f.log | head -${LN:-70}; grep -q "rc=0" $T/raw/$f.log || exit 1; done
