#!/bin/bash
# C0 and C6: second runs and negative tests (order matters: c6tip -> c6ray -> c6cyl)
cd "$(dirname "$0")"; echo $$ > ../out/chain4.pid; P="nice -n19 $HOME/venv/bin/python3 -I -B"; O=../out
$P c6tip.py $O/c6tip_run2.json > $O/c6tip_run2.log 2>&1; $P c6ray.py $O/c6ray_run2.json > $O/c6ray_run2.log 2>&1; $P c6cyl.py $O/c6cyl_run2.json > $O/c6cyl_run2.log 2>&1
$P c6tip.py $O/c6tip_neg.json --dal 1e-9 > $O/c6tip_neg.log 2>&1; $P c6ray.py $O/c6ray_neg.json --dal -2e-5 > $O/c6ray_neg.log 2>&1; $P c6cyl.py $O/c6cyl_neg.json --k0 2.2 > $O/c6cyl_neg.log 2>&1
$P c0.py $O/c0_run2.json > $O/c0_run2.log 2>&1; $P c0.py $O/c0_neg.json --knot 5 > $O/c0_neg.log 2>&1
echo done > $O/chain4.done
