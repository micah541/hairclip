#!/bin/bash
# run_bg.sh NAME driver.py args... : background, nice 19, in a private mount namespace; logs/NAME.pid .log .rc
cd /home/claude/s1spec/step4/p2/v42; N=$1; shift; rm -f logs/$N.rc
nohup bash -c 'nice -n 19 unshare -rm python3 -I -B "${@:2}" > logs/$1.log 2>&1 & P=$!; echo $P > logs/$1.pid; wait $P; echo $? > logs/$1.rc' _ $N "$@" >/dev/null 2>&1 &
