#!/bin/bash
# runall.sh queuefile : one job at a time through run.sh; finished jobs (rc=0 in log/done.txt) are skipped, so it is resumable
D=$(cd "$(dirname "$0")"; pwd); cd "$D"; echo $$ > log/runall.pid; touch log/done.txt
while read -r n s a; do [ -z "$n" ] && continue; grep -q "^$n rc=0" log/done.txt && continue; ./run.sh $n scripts/$s $a; echo "$n $(tail -1 log/$n.log) $(date +%T)" >> log/done.txt; done < "$1"
echo "ALL $(date +%T)" >> log/done.txt
