#!/bin/bash
# GATES: full run into $GATES_OUT (default GATES/out). nice 19, 800 MB virtual cap per process, one process at a time.
set -e
cd /home/claude/s1spec/writeup/lean_wp/TAKEOVER/GATES
O=${GATES_OUT:-out}; mkdir -p "$O"
ulimit -v 800000
export PYTHONHASHSEED=0 PYTHONUNBUFFERED=1
for v in wide cert6 hairK; do GATE_K0=$v nice -n 19 python3 -B tools/flux_gate.py > "$O/flux_gate_$v.log" 2>&1; done
nice -n 19 python3 -B tools/flux_cross.py > "$O/flux_cross.log" 2>&1
nice -n 19 python3 -B tools/gen_chart.py > "$O/gen_chart.log" 2>&1
for v in n1 lean4 members; do CHART_BOX=$v nice -n 19 python3 -B tools/replay_chart.py > "$O/replay_chart_$v.log" 2>&1; done
nice -n 19 python3 -B tools/k_decide.py > "$O/k_decide.log" 2>&1
echo ALLDONE
