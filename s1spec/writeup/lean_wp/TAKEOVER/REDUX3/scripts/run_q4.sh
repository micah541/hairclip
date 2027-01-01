#!/bin/bash
cd "$(dirname "$0")/../.."; . REDUX3/scripts/env.sh; while kill -0 $1 2>/dev/null; do sleep 2; done
nice -n 19 $HOME/venv/bin/python3 -I -B $2 > REDUX3/out/tt.log 2>&1; grep -qs '^done' REDUX3/out/box5.log || nice -n 19 $HOME/venv/bin/python3 -I -B REDUX3/scripts/box5.py > REDUX3/out/box5.log 2>&1; echo "rc $? box5"; echo all done q4
