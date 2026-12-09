#!/bin/bash
# GATES2: rerun the pinned n1_chart.py (fix13_v37chain, sha c29f4d77) unmodified, output redirected with its own --out flag into GATES2/out/run$1.
# No ulimit -v. RSS watchdog 800 MB (tools/rsswatch.py, 2 s poll), nice 19, one process.
set -e
cd /home/claude/s1spec/writeup/lean_wp/TAKEOVER/GATES2
R=out/run$1; mkdir -p $R
env -i PATH=/home/micahw/venv/bin:/usr/bin:/bin LC_ALL=C.UTF-8 PYTHONHASHSEED=0 PYTHONDONTWRITEBYTECODE=1 V36_VER=fin13v4c V36_R3=1 V36_R2=1 \
  nice -n 19 /home/micahw/venv/bin/python3 -I -B tools/rsswatch.py $R/watch.json 800 -- \
  /home/micahw/venv/bin/python3 -I -B /home/claude/s1spec/writeup/lemmaU/bulk/fix13_v37chain/n1/n1_chart.py --out $PWD/$R/n1_chart.json > $R/n1_chart.log 2>&1
echo rc=$?
