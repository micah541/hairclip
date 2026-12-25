#!/bin/bash
# c1x twice, negative test, then the rest of the link run, then c1 with the new guards; one process at a time, resumable
cd "$(dirname "$0")"; O=../out; echo $$ > $O/chain6.pid; P="nice -n19 $HOME/venv/bin/python3 -I -B"
$P c1x.py $O/c1x_run1.jsonl 2 180 >> $O/c1x_run1.log 2>&1
[ -s $O/c1x_neg.jsonl ] || $P c1x.py $O/c1x_neg.jsonl 3 3 --shrink .98 > /dev/null 2>&1
$P c1x.py $O/c1x_run2.jsonl 2 180 >> $O/c1x_run2.log 2>&1
$P lean_link.py $O/link.jsonl 2 180 >> $O/link.log 2>&1; echo done > $O/link.done
mkdir -p $O/guard2; $P c1.py $O/guard2/c1.jsonl 2 180 >> $O/guard2/c1.log 2>&1; echo done > $O/chain6.done
