#!/bin/bash
# short programs, one after the other, after the process $1
cd "$(dirname "$0")"; O=../out; P="nice -n19 $HOME/venv/bin/python3 -I -B"; while kill -0 $1 2>/dev/null; do sleep 5; done
$P c4.py $O/c4_boot_run2.json --boot > /dev/null; $P c4.py $O/c4_final_run2.json --final > /dev/null
$P w4.py $O/w4_run2.json > /dev/null; $P c4a.py $O/c4a.json > $O/c4a.log 2>&1; $P c4a.py $O/c4a_run2.json > $O/c4a_run2.log 2>&1; $P c1k.py $O/c1k_run2.json > $O/c1k_run2.log 2>&1; echo done > $O/small.done
