#!/bin/bash
# camp43.sh OUT [--off]  : the pinned stage "camp --n3 n3_b1 --window 180-180 (T9WIN)" with the v43 program
cd /home/claude/s1spec/step4/p2/t8se
export T9JSON=../out/t9_cone_kch.json T9WIN=../out/h1slab/win_summary.json T6DIR=../t6c OMP_NUM_THREADS=1
exec python3 -I /home/claude/s1spec/step4/p2/v43/camp43.py --consts constants/constants_b1.json --F0 4e-23,3e-22,5e-19,3.4e-15 --n3 constants/n3_b1.json --window 180-180 --out /home/claude/s1spec/step4/p2/v43/out/$1 ${@:2}
