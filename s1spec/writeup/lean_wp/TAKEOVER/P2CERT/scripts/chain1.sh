#!/bin/bash
# C3 production (twice), then C5 second run; resumable
cd "$(dirname "$0")"; echo $$ > ../out/chain1.pid; P="nice -n19 $HOME/venv/bin/python3 -I -B"
$P c3.py ../out/c3_run1.jsonl 2 180 > ../out/c3_run1.log 2>&1
$P c5.py ../out/c5_run2.json > ../out/c5_run2.log 2>&1
$P c3.py ../out/c3_run2.jsonl 2 180 > ../out/c3_run2.log 2>&1
echo done > ../out/chain1.done
