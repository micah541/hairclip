#!/bin/bash
# waits (by PID) for the first ladder, then runs the extended one
S=/home/claude/s1spec/step4_indep_scratch
while kill -0 "$1" 2>/dev/null; do sleep 5; done
rm -f $S/ladder.done; exec "$(dirname "$0")/ladder2.sh"
