#!/bin/bash
# start.sh RUNDIR [--init k=v ...] : detached start (survives the shell); pid in RUNDIR/driver.pid, log RUNDIR/drive.log.  Resume: start.sh RUNDIR.  End after the current slab: touch RUNDIR/STOP
D=$(cd "$(dirname "$0")" && pwd); mkdir -p "$1"; R=$(cd "$1" && pwd); shift
setsid nohup nice -n 19 /home/micahw/venv/bin/python3 -I -u $D/drive.py "$R" "$@" >> "$R/drive.log" 2>&1 < /dev/null &
sleep 3; echo "pid $(cat $R/driver.pid 2>/dev/null)"; tail -2 "$R/drive.log"
