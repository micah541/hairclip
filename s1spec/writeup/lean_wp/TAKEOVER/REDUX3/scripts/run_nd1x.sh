#!/bin/bash
# items 3, 4 (rows and controls), after PID $1.  Resumable.
cd "$(dirname "$0")/../.."; . REDUX3/scripts/env.sh; o=REDUX3/out; [ -n "$1" ] && while kill -0 $1 2>/dev/null; do sleep 3; done
for a in "iint" "feps 0" "feps 1" "feps 2" "q22"; do for n in "" 1; do l="$o/nd1x_${a// /}${n:+_neg}.log"; grep -qs '^done' "$l" || { NEG=$n nice -n 19 $HOME/venv/bin/python3 -I -B REDUX3/scripts/nd1x.py $a > "$l" 2>&1; echo "rc $? $l"; }; done; done; echo all done
