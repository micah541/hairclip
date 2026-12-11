#!/bin/bash
# run a python script at nice 19 with a VmRSS watchdog (kill at 800 MB); usage: run_watch.sh script.py log
nice -n 19 python3 "$1" > "$2" 2>&1 &
PID=$!; PEAK=0
while kill -0 $PID 2>/dev/null; do
  R=$(awk '/VmRSS/{print $2}' /proc/$PID/status 2>/dev/null); R=${R:-0}
  [ "$R" -gt "$PEAK" ] && PEAK=$R
  if [ "$R" -gt 819200 ]; then kill $PID; echo "KILLED RSS $R kB" >> "$2"; fi
  sleep 0.5
done
wait $PID; echo "rc=$? peak_kB=$PEAK" >> "$2"
