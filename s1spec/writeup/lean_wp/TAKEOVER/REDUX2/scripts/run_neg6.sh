#!/bin/bash
# sixth round: factors below (true value)/(literal) for the rows that still passed in rounds 3-5.  Resumable.
cd "$(dirname "$0")/../.."; . REDUX2/scripts/env.sh; o=REDUX2/out; py="nice -n 19 $HOME/venv/bin/python3 -I -B REDUX2/scripts"
st(){ l=$o/n3_$1_neg_${2/\//o}.log; grep -qs '^done' $l || { $py/neg_s1f.py $1 $2 > $l 2>&1; echo "rc $? $l"; }; }
st c3s 1/20; st alin 1/10; st lin 1/10; st strip5 1/2000; st gam 1/2; st rem 1/100
l=$o/n6_dprof_neg.log; grep -qs '^done' $l || { NEG=1 NEGF=1/100000 INDEP_OUT=$o/neg6 $py/pform.py dprof > $l 2>&1 && echo done >> $l; echo "rc $? $l"; }
echo all done 6
