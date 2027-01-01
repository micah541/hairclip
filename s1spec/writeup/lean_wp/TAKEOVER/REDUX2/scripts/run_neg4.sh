#!/bin/bash
# fourth round: waits for PID $1 (run_neg3.sh), then controls with factors below the real room.  Resumable.
cd "$(dirname "$0")/../.."; . REDUX2/scripts/env.sh; o=REDUX2/out; while kill -0 $1 2>/dev/null; do sleep 5; done
py="nice -n 19 $HOME/venv/bin/python3 -I -B REDUX2/scripts"
st(){ l=$o/n3_$1_neg_${2/\//o}.log; grep -qs '^done' $l || { $py/neg_s1f.py $1 $2 > $l 2>&1; echo "rc $? $l"; }; }
rp(){ l=$o/n3_ramp_neg_$1.log; grep -qs '^done' $l || { $py/neg_ramp.py $1 $2 > $l 2>&1; echo "rc $? $l"; }; }
st alin 1/2; st alin2 1/2; st c3s 1/2; st envl 1/100; rp chi 1/4; rp rest 1/4
echo all done 4
