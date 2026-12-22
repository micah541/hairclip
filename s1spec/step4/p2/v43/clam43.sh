#!/bin/bash
cd /home/claude/s1spec/step4/p2/t9h; export COHERENT=1 S1PROF=/home/claude/s1_tight/ext_tip/prof_tip.txt S1TT=10.249077651120778,10.249077651121361 T8CONSTS=/home/claude/s1spec/step4/p2/t8se/constants/constants_b1.json WIDEN=$1
exec python3 -I -B ../v43/clam_wide.py
