#!/bin/bash
# third round: rows of the S1FINE programs in the new shapes; reruns first (short groups), then controls.  Resumable: a finished step leaves its log with 'done'.
cd "$(dirname "$0")/../.."; . REDUX2/scripts/env.sh; o=REDUX2/out
st(){ l=$o/n3_$1${2:+_neg_${2/\//o}}.log; grep -qs '^done' $l && return; nice -n 19 ~/venv/bin/python3 -I -B REDUX2/scripts/neg_s1f.py $1 $2 > $l 2>&1; echo "rc $? $l"; }
for g in alin alin2 c3s envl ramp; do st $g; done
for g in alin alin2 c3s ramp; do st $g 97/100; done
st envl 1/2; st sl 2/5; st lin 1/2; st gam 97/100; st strip5 1/2; st strip3 1/2; st strip4 1/2; st rem 97/100
st alin; st lin; st sl; st gam; st strip3; st strip4; st strip5; st rem
echo all done
