#!/bin/bash
# py.sh SCRIPT ARGS : detached, nice 19, PID file, RSS watchdog 700 MB
D=/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/R_WITN5; n=$(basename $1 .py)
setsid nohup nice -n 19 ~/venv/bin/python3 -I -B $D/scripts/$1 "${@:2}" > $D/out/$n.log 2>&1 &
p=$!; echo $p > $D/tmp/$n.pid
( while kill -0 $p 2>/dev/null; do r=$(awk '/VmRSS/{print $2}' /proc/$p/status 2>/dev/null); [ "${r:-0}" -gt 716800 ] && { echo "RSS $r KILLED" >> $D/out/$n.log; kill $p; }; sleep 1; done ) >/dev/null 2>&1 &
