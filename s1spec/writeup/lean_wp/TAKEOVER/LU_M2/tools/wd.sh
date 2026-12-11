#!/bin/bash
# usage: wd.sh logfile cmd...   (nice 19, RSS <= 800 MB watchdog by PID)
log=$1; shift
nice -n 19 "$@" > "$log" 2>&1 &
pid=$!; echo $pid > "$log.pid"; peak=0
while kill -0 $pid 2>/dev/null; do
  r=$(awk '/VmRSS/{print $2}' /proc/$pid/status 2>/dev/null); r=${r:-0}
  [ $r -gt $peak ] && peak=$r
  if [ $r -gt 819200 ]; then kill -9 $pid; echo "KILLED rss=${r}kB" >> "$log"; fi
  sleep 0.5
done
wait $pid; echo "rc=$? peak_rss_kB=$peak" >> "$log"
