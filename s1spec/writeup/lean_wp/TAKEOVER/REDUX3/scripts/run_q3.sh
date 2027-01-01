#!/bin/bash
# after PID $1: sqrows and control
cd "$(dirname "$0")/../.."; . REDUX3/scripts/env.sh; o=REDUX3/out; [ -n "$1" ] && while kill -0 $1 2>/dev/null; do sleep 3; done
for n in "" 1; do l=$o/sqrows${n:+_neg}.log; grep -qs '^done' $l || { NEG=$n nice -n 19 $HOME/venv/bin/python3 -I -B REDUX3/scripts/sqrows.py > $l 2>&1; echo "rc $? $l"; }; done; echo all done q3
