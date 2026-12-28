#!/bin/bash
# run.sh name script args : nice 19, RSS watchdog 650 MB, pid file, log
n=$1; shift; D=$(cd "$(dirname "$0")"; pwd); cd "$D"; export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
nice -n 19 $HOME/venv/bin/python3 -I -B "$@" > log/$n.log 2>&1 & p=$!; echo $p > log/$n.pid
while kill -0 $p 2>/dev/null; do r=$(awk '/VmRSS/{print $2}' /proc/$p/status 2>/dev/null); if [ "${r:-0}" -gt 650000 ]; then echo "WATCHDOG rss $r" >> log/$n.log; kill $p; fi; sleep 0.5; done
wait $p; echo "rc=$?" >> log/$n.log
