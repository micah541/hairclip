#!/bin/bash
# negative tests of C5, C3, C7; C1 production twice, C1 negative test; resumable
cd "$(dirname "$0")"; echo $$ > ../out/chain2.pid; P="nice -n19 $HOME/venv/bin/python3 -I -B"
[ -f ../out/c5_neg1.json ] || $P c5.py ../out/c5_neg1.json --shift 0.02 > ../out/c5_neg1.log 2>&1
[ -f ../out/c5_neg2.json ] || $P c5.py ../out/c5_neg2.json --shift -0.02 > ../out/c5_neg2.log 2>&1
$P c3.py ../out/c3_neg.jsonl 3 3 --scale 1.000001 > ../out/c3_neg.log 2>&1
[ -f ../out/c7_neg.done ] || { $P c7.py ../out/c7_neg.json --mode 3 1e-13 > ../out/c7_neg.log 2>&1; $P c7.py ../out/c7_neg4.json --mode 60 1e-9 > ../out/c7_neg4.log 2>&1; touch ../out/c7_neg.done; }
$P c1.py ../out/c1_run1.jsonl 2 180 >> ../out/c1_run1.log 2>&1
$P c4a.py ../out/c4a.json --Kp 10 > ../out/c4a.log 2>&1
$P c1j.py ../out/c1j_run1.jsonl 2 179 >> ../out/c1j_run1.log 2>&1
$P c1j.py ../out/c1j_neg.jsonl 100 100 --bump 1e-30 > ../out/c1j_neg.log 2>&1
$P c1.py ../out/c1_neg.jsonl 2 2 --shrink 0.99 > ../out/c1_neg.log 2>&1
$P c1.py ../out/c1_run2.jsonl 2 180 >> ../out/c1_run2.log 2>&1
$P c1j.py ../out/c1j_run2.jsonl 2 179 >> ../out/c1j_run2.log 2>&1
echo done > ../out/chain2.done
