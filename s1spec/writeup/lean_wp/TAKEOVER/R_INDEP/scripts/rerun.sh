#!/bin/bash
# rerun of the checker groups with ONE code version, in a copy. usage: rerun.sh COPYDIR
cd $1/scripts; mkdir -p ../log; export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
one(){ n=$1; shift; nice -n 19 python3 -I -B "$@" > ../log/$n.log 2>&1 & p=$!
 while kill -0 $p 2>/dev/null; do r=$(awk '/VmRSS/{print $2}' /proc/$p/status 2>/dev/null); [ "${r:-0}" -gt 800000 ] && { echo WATCHDOG >> ../log/$n.log; kill $p; }; sleep 1; done
 wait $p; echo "$n rc=$? $(date +%T)" >> ../log/ALL; }
one cert1 cert1.py; one eiw eiw.py; one theta theta.py; one f3 f3.py; one numu numu.py; one shell shell.py; one chart chart.py; one chartj chart.py ramp_jet
one e02 e02.py; one eit2 eit2.py; one eit eit.py; one nd1 nd1.py; one nl0lin nl0.py lin; one cells cells.py --all; echo DONE >> ../log/ALL
