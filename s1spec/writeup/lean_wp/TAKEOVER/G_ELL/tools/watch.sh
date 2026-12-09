#!/bin/bash
# run "$@" at nice 19; kill if RSS > 800 MB (poll 0.5 s)
nice -n 19 "$@" &
P=$!
while kill -0 $P 2>/dev/null; do
  R=$(awk '/VmRSS/{print $2}' /proc/$P/status 2>/dev/null)
  if [ -n "$R" ] && [ "$R" -gt 819200 ]; then echo "WATCHDOG: RSS ${R} kB > 800 MB, killing" >&2; kill -9 $P; exit 99; fi
  sleep 0.5
done
wait $P
