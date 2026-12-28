#!/bin/bash
# run.sh SCRIPT ARGS : background, pid file
cd "$(dirname "$0")"; s=$1; shift
setsid nohup nice -n 19 ~/venv/bin/python3 -I -B -c "import sys; sys.path.insert(0,'.'); sys.argv=['$s']+sys.argv[1:]; __file__='$PWD/$s'; exec(compile(open('$s').read(),'$s','exec'))" "$@" >> ../out/${s%.py}.log 2>&1 < /dev/null &
echo $! > ../tmp/${s%.py}.pid
