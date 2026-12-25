#!/bin/bash
# C4 cell by cell: second run and negative test
cd "$(dirname "$0")"; echo $$ > ../out/chain3.pid; P="nice -n19 $HOME/venv/bin/python3 -I -B"
[ -f ../out/c4a_run2.json ] || $P c4a.py ../out/c4a_run2.json --Kp 10 > ../out/c4a_run2.log 2>&1
[ -f ../out/c4a_neg.json ] || $P c4a.py ../out/c4a_neg.json --Kp 10 --s1 1.5 > ../out/c4a_neg.log 2>&1
echo done > ../out/chain3.done
