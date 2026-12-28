#!/bin/bash
# run.sh NAME: compile one file, output raw/NAME.log
cd "$(dirname "$0")"; bash /mnt/c/Users/micahw/hc_tools/lq_hc.sh CWFlow/Hairclip/P2B/$1.lean 4000 > raw/$1.log 2>&1; tail -1 raw/$1.log
