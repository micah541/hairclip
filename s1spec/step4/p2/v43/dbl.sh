#!/bin/bash
# second run of the whole chain and two runs of the downstream reruns (double run)
cd /home/claude/s1spec/step4/p2/v43; A=$PWD/out/amp43.json; S=/tmp/claude-1000/s/232534144914/scratchpad
unshare -rm python3 -I down43.py final $A && ./run43.sh $S/r2 && unshare -rm python3 -I down43.py finalb $A
