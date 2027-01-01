#!/bin/bash
# after PID $1: box5 gate, then the dprof control with an absolute output folder
cd "$(dirname "$0")/../.."; o=REDUX3/out; [ -n "$1" ] && while kill -0 $1 2>/dev/null; do sleep 3; done
. REDUX3/scripts/env.sh; grep -qs '^done' $o/box5.log || nice -n 19 $HOME/venv/bin/python3 -I -B REDUX3/scripts/box5.py > $o/box5.log 2>&1; echo "rc $? box5"
. REDUX2/scripts/env.sh; l=REDUX2/out/n6_dprof_neg.log; mkdir -p REDUX2/out/neg6; grep -qs '^done' $l || { NEG=1 NEGF=1/100000 INDEP_OUT=$PWD/REDUX2/out/neg6/ nice -n 19 $HOME/venv/bin/python3 -I -B REDUX2/scripts/pform.py dprof > $l 2>&1 && echo done >> $l; echo "rc $? $l"; }
echo all done q2
