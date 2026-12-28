#!/bin/bash
# seq.sh Name... : compile S1Fine files in order (shared lock), logs in log/lean
D=$(cd "$(dirname "$0")"; pwd)/log/lean
for n in "$@"; do rm -f $D/$n.done; /usr/bin/time -f "wall %e s" bash /mnt/c/Users/micahw/hc_tools/lq_hc.sh CWFlow/Hairclip/S1Fine/$n.lean 4000 > $D/$n.log 2>&1; date > $D/$n.done; done
