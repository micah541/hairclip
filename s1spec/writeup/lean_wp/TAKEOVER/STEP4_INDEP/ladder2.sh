#!/bin/bash
# one process at a time
cd "$(dirname "$0")"; export OPENBLAS_NUM_THREADS=1
S=/home/claude/s1spec/step4_indep_scratch
r(){ tag=$2; [ -f $S/$tag.ok ] && return; nice -n 19 python3 -I -c "import sys;sys.path.insert(0,'.');sys.argv=['cdf.py']+'$*'.split();import cdf;cdf.main()" >> $S/$tag.log 2>&1 && touch $S/$tag.ok; }
r run    M2   7 0.12 0.04 1e-9 24000
# time ladder on mesh 0.15/0.05
r run    T7   7 0.15 0.05 1e-7 24000
r replay T7x2 T7 7 0.15 0.05 2 24000
r replay T7x4 T7 7 0.15 0.05 4 24000
# coarse time ladder (order visible above the round-off/mesh floor)
r run    T5   7 0.15 0.05 1e-5 24000
r replay T5x2 T5 7 0.15 0.05 2 24000
r replay T5x4 T5 7 0.15 0.05 4 24000
r replay T5x8 T5 7 0.15 0.05 8 24000
# mesh ladder on the steps of M2
r replay M1   M2 7 0.18 0.06 1 24000
r replay M3   M2 7 0.08 0.0266666666666667 1 24000
r replay M0   M2 7 0.27 0.09 1 24000
r replay M2x2 M2 7 0.12 0.04 2 24000
# other degree
r replay P9   M2 9 0.12 0.04 1 24000
r replay M3x2 M2 7 0.08 0.0266666666666667 2 24000
echo ALLDONE > $S/ladder.done
