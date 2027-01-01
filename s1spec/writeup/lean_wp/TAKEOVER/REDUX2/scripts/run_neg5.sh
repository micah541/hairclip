#!/bin/bash
# fifth round, after PID $1: ra2/rb2 on the Lean S1 + control, controls of ST_* (literals*0.985) and DProfFacts.  Resumable.
cd "$(dirname "$0")/../.."; . REDUX2/scripts/env.sh; o=REDUX2/out; while kill -0 $1 2>/dev/null; do sleep 5; done
py="nice -n 19 $HOME/venv/bin/python3 -I -B"
r(){ l=$o/n5_$1.log; shift; grep -qs '^done' $l || { "$@" > $l 2>&1 && echo done >> $l; echo "rc $? $l"; }; }
r quot $py REDUX2/scripts/quot_s1f.py run1
r quot_neg $py REDUX2/scripts/quot_s1f.py neg neg
r st_neg env NEG=1 $py REDUX/scripts/rdx_numu.py tails
r dprof_neg env NEG=1 $py REDUX2/scripts/pform.py dprof
echo all done 5
