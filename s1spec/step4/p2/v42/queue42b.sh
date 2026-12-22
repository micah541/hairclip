#!/bin/bash
# queue42b.sh: phases pin, final, finalb again: in the first pass (queue42.sh) h2f_balls.py / m9_balls.py reused the existing per-ball files; now removed in the overlay first
cd /home/claude/s1spec/step4/p2/v42; SC=/tmp/claude-1000/s/232534144914/scratchpad; A=$SC/ov42_v43/res/step4/p2/v43/out/amp43.json
r() { T=$1; shift; rm -f logs/q_$T.rc; nice -n 19 unshare -rm python3 -I -B rerun42.py "$@" > logs/q_$T.log 2>&1; echo $? > logs/q_$T.rc; }
r pin pin; r final final $A final; r finalb final $A finalb; echo done > logs/queueb.done
