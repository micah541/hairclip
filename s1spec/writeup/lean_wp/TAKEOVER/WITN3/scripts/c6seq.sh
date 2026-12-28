#!/bin/bash
# all C6 parts on S1FINE data, one process at a time
cd "$(dirname "$0")/.."; P="nice -n 19 $HOME/venv/bin/python3 -I -B"
sha256sum ../S1FINE/data/prof_A.pkl ../S1FINE/data/adj_A.pkl ../S1FINE/scripts/base.py > out/s1_inputs.sha256
for p in tip ray cyl; do $P scripts/run_c6.py c6$p.py out/c6$p.json > out/c6$p.log 2>&1 || echo "FAIL $p" >> out/c6seq.txt; done
for r in 1 2; do $P scripts/c6cylb.py out/c6cylb_run$r.json > out/c6cylb.log 2>&1; $P scripts/c6rayb.py out/c6rayb_run$r.json > out/c6rayb.log 2>&1; $P scripts/c6tipb.py out/c6tipb_run$r.json > out/c6tipb.log 2>&1; done
date >> out/c6seq.txt
