#!/bin/bash
# after the finiteness guards (scripts/pre_nan = programs before): run everything once, outputs must be byte-identical to out/<name>; resumable
cd "$(dirname "$0")"; mkdir -p ../out/guard; O=../out/guard; echo $$ > $O/chain5.pid; P="nice -n19 $HOME/venv/bin/python3 -I -B"
r() { o=$1; s=$2; shift 2; [ -f $O/$o ] || $P $s.py $O/$o "$@" > $O/$o.log 2>&1; }
r c0.json c0; r c1w.json c1w; r c5.json c5; r c4_boot.json c4 --boot; r c4_final.json c4 --final; r c7.json c7; r c4a.json c4a --Kp 10
r c6tip.json c6tip; r c6ray.json c6ray; r c6cyl.json c6cyl
$P c1j.py $O/c1j.jsonl 2 179 >> $O/c1j.log 2>&1
$P c3.py $O/c3.jsonl 2 180 >> $O/c3.log 2>&1
$P c1.py $O/c1.jsonl 2 180 >> $O/c1.log 2>&1
echo done > $O/chain5.done
