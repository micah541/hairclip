#!/bin/bash
# second round: ufin c3..sw, zone, and controls with sharper factors
cd "$(dirname "$0")/../.."; . REDUX2/scripts/env.sh; py="nice -n 19 $HOME/venv/bin/python3 -I -B REDUX2/scripts"; o=REDUX2/out
$py/ufin.py c3 qd intw sw > $o/ufin2.log 2>&1; echo "rc $?" >> $o/ufin2.log
NEG=1 $py/ufin.py c3 qd intw sw > $o/ufin2_neg.log 2>&1
$py/pform.py zone > $o/pzone.log 2>&1
NEG=1 NEGF=0.95 $py/pform.py zone gs2 > $o/pform_neg_b.log 2>&1
NEG=1 NEGF=0.5 $py/pform.py eiw drift shell > $o/pform_neg_c.log 2>&1
NEG=1 $py/acell.py > $o/acell_neg.log 2>&1
NEG=1 $py/gab.py 63.769 1.275 6.59 > $o/gab_neg.log 2>&1
echo done > $o/run_new.done
