#!/bin/bash
# c1 once more with the finite test inside rng and the lk clause recorded on failure; starts when link.sh is finished
cd "$(dirname "$0")"; mkdir -p ../out/guard2; O=../out/guard2; echo $$ > $O/c1b.pid; L=$(cat ../out/link.pid)
while kill -0 $L 2>/dev/null; do sleep 20; done
nice -n19 $HOME/venv/bin/python3 -I -B c1.py $O/c1.jsonl 2 180 >> $O/c1.log 2>&1; echo done > $O/c1b.done
