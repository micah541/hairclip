#!/bin/bash
# c.sh Name  -> compile Cert4Split/Name.lean, log raw_Name.log
bash /mnt/c/Users/micahw/hc_tools/lq_hc.sh CWFlow/Hairclip/Cert4Split/$1.lean 4000 > /mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/GAUGEL/raw_$1.log 2>&1
grep -q "rc=0" $(dirname $0)/raw_$1.log
