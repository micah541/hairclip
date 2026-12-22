#!/bin/bash
# runj.sh NAME cmd... : background, nice 19, RSS watchdog 800 MB; pid in NAME.pid, log NAME.log, rc NAME.rc
cd /home/claude/s1spec/step4/p2/v43; N=$1; shift; rm -f logs/$N.rc
nohup bash -c 'export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1; nice -n 19 "${@:2}" > logs/$1.log 2>&1 & P=$!; echo $P > logs/$1.pid; M=0
while kill -0 $P 2>/dev/null; do R=$(awk "/VmRSS/{print \$2}" /proc/$P/status 2>/dev/null); [ "${R:-0}" -gt $M ] && M=$R; [ "${R:-0}" -gt 800000 ] && kill -9 $P; sleep 0.5; done; wait $P; echo "$? maxrss_kB $M" > logs/$1.rc' _ $N "$@" >/dev/null 2>&1 &
