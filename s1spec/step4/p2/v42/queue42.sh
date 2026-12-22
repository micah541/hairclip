#!/bin/bash
# queue42.sh T6CPID : waits for the t6c rerun, then all rerun phases one after the other (one job at a time); logs/q_<tag>.log/.rc
cd /home/claude/s1spec/step4/p2/v42; SC=/tmp/claude-1000/s/232534144914/scratchpad; A=$SC/ov42_v43/res/step4/p2/v43/out/amp43.json
while kill -0 $1 2>/dev/null; do sleep 10; done
r() { T=$1; shift; nice -n 19 unshare -rm python3 -I -B rerun42.py "$@" > logs/q_$T.log 2>&1; echo $? > logs/q_$T.rc; }
r cloud cloud; r pin pin; r v43 v43; r final final $A final; r v43b v43 v43b; r finalb final $A finalb; r h1 h1; echo done > logs/queue.done
