#!/usr/bin/env bash
# w.sh <seconds> : wait for my running job, then print the q_ files named
T=$(cd "$(dirname "$0")/.." && pwd); n=$1; shift
for ((i=0;i<n;i+=5)); do kill -0 $(cat $T/raw/run.pid) 2>/dev/null || break; sleep 5; done
kill -0 $(cat $T/raw/run.pid) 2>/dev/null && echo "[running]"
for f in "$@"; do cut -c1-${C:-400} $T/raw/q_$f.txt; done
