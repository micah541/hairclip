#!/bin/bash
D=$(dirname $0); rm -f $D/heavy.done
for f in ${@:-Cert4Split Cert4SplitFinal}; do
bash /mnt/c/Users/micahw/hc_tools/lq_hc.sh CWFlow/HairclipGlue/$f.lean 6000 > $D/raw_HG_$f.log 2>&1
grep -q "rc=0" $D/raw_HG_$f.log || break; done; echo done > $D/heavy.done
