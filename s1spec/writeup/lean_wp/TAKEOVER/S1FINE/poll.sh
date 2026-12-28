#!/bin/bash
D=$(cd "$(dirname "$0")"; pwd)/log/lean
for i in $(seq 1 10); do a=1; for n in "$@"; do [ -f $D/$n.done ] || a=0; done; [ $a = 1 ] && break; sleep 10; done
for n in "$@"; do echo "== $n"; [ -f $D/$n.done ] && grep -v busy $D/$n.log | cut -c1-1300 | head -${H:-70}; done
