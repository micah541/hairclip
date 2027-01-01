#!/bin/bash
# waits for PID $1 (own job), then all new-shape rows and their negative controls, one process at a time
cd /mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER; . REDUX2/scripts/env.sh; while kill -0 $1 2>/dev/null; do sleep 5; done
py="nice -n 19 /home/micahw/venv/bin/python3 -I -B REDUX2/scripts"
$py/ufin.py wt cpr c3 qd intw sw > REDUX2/out/ufin.log 2>&1
$py/cftab.py > REDUX2/out/cftab.log 2>&1
$py/pform.py zone > REDUX2/out/pform_zone.log 2>&1
NEG=1 $py/ufin.py wt cpr c3 qd intw sw > REDUX2/out/ufin_neg.log 2>&1
NEG=1 $py/cftab.py > REDUX2/out/cftab_neg.log 2>&1
NEG=1 $py/pform.py gs2 eiw drift shell zone > REDUX2/out/pform_neg.log 2>&1
echo done >> REDUX2/out/run_new.done
