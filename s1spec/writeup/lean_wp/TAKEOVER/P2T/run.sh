#!/usr/bin/env bash
# run.sh X  -> compiles CWFlow/Hairclip/P2T/X.lean through the shared queue, log in raw/X.log (lock/wait lines dropped)
D=/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/P2T
nice -n 19 bash /mnt/c/Users/micahw/hc_tools/lq_hc.sh CWFlow/Hairclip/P2T/$1.lean 4000 | grep -v 'lock busy\|waiting' > $D/raw/$1.log
sha256sum /mnt/c/Users/micahw/hairclip/lean/CWFlow/Hairclip/P2T/$1.lean >> $D/raw/$1.log
