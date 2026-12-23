#!/usr/bin/env bash
# cq.sh X Y ...  compile S1Ex/X.lean, S1Ex/Y.lean in turn; logs/X.log; stop at the first failure
D=$(cd "$(dirname "$0")/.." && pwd)
for x in "$@"; do
  sha=$(sha256sum "$D/../../../../../lean/CWFlow/Hairclip/S1Ex/$x.lean" | cut -c1-16)
  bash /mnt/c/Users/micahw/hc_tools/lq_hc.sh CWFlow/Hairclip/S1Ex/$x.lean 4000 2>&1 | grep -v "lock busy\|waiting" > "$D/logs/$x.log"
  echo "sha $sha" >> "$D/logs/$x.log"
  head -c 6000 "$D/logs/$x.log"
  grep -q "rc=0" "$D/logs/$x.log" || exit 1
done
