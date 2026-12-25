#!/bin/bash
# all rows of rdx_numu.py (argument: output directory name relative to S1LINK, default ../REDUX/out)
cd "$(dirname "$0")"; export INDEP_OUT=${1:-../REDUX/out}
for t in launch closed gamma1 tails "sweep inn 0 9999" "sweep rs 0 9999" "sweep E 0 9999" "sweep X 0 9999"; do nice -n 19 $HOME/venv/bin/python3 -I -B -W ignore rdx_numu.py $t || exit 1; done
echo DONE
