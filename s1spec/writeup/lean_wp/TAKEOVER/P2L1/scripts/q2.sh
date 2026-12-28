#!/usr/bin/env bash
# q2.sh <pid|0> Name...: wait for my earlier queue, then compile in order; stop at the first failure
D=$(cd "$(dirname "$0")" && pwd); P=$1; shift
while [ "$P" != 0 ] && kill -0 $P 2>/dev/null; do sleep 3; done
for f in "$@"; do bash $D/run.sh $f > $D/../raw/q_$f.txt 2>&1 || exit 1; done
