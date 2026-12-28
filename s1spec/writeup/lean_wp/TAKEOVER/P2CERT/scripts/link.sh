#!/bin/bash
cd "$(dirname "$0")"; O=../out; echo $$ > $O/link.pid; P="nice -n19 $HOME/venv/bin/python3 -I -B"
for k in 1 2 3 4 5; do [ -s $O/link_neg$k.jsonl ] || $P lean_link.py $O/link_neg$k.jsonl 100 100 --neg $k > $O/link_neg$k.log 2>&1; done
$P lean_link.py $O/link.jsonl 2 180 >> $O/link.log 2>&1
echo done > $O/link.done
