#!/bin/bash
# two driver passes; logs/drv{1,2}.log, logs/drv.rc
cd /home/claude/s1spec/step4/p2/v42; O=/home/claude/s1spec/step4/p2/out_v42; rm -f logs/drv.rc
nice -n 19 python3 -I -B final_tail_v42.py --final $O/pass1.json > logs/drv1.log 2>&1 && nice -n 19 python3 -I -B final_tail_v42.py > logs/drv2.log 2>&1; echo $? > logs/drv.rc
