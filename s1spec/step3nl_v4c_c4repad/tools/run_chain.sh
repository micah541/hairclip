#!/bin/bash
# usage: tools/run_chain.sh "<mode> <rep>" ...   sequential
cd /home/claude/s1spec/step3nl_v4c_c4repad
for mr in "$@"; do set -- $mr; unshare -rm nice -n 19 /home/micahw/venv/bin/python3 -I -B chain.py $1 $2 >> runs/chain_$1_$2.out 2>&1 || echo "rc=$? $mr" >> runs/chain_$1_$2.out; done
