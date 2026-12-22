#!/bin/bash
# run43.sh DIR : the whole v43 chain in order (writes to v43/out), then copies out/ to DIR for the double-run comparison
set -e; cd /home/claude/s1spec/step4/p2/v43; S4=/home/claude/s1spec/step4
python3 -I sym43.py
python3 -I nlterms43.py --work $S4/t7/run_v2se --n3 $S4/p2/t8se/constants/n3_b1.json --Ybox 1.7e-12 --out $S4/p2/v43/out/nl_terms43.json
python3 -I lin43.py
python3 -I closure43.py --off; python3 -I closure43.py
python3 -I ycomp43.py --off 6.21e-13; python3 -I ycomp43.py 6.21e-13
./camp43.sh amp43_off.json --off; ./camp43.sh amp43.json
python3 -I h1check43.py
(cd ../t8se; python3 -I n3boxes.py constants/n3_b1.json ../v43/out/amp43.json constants/constants_b1.json 1e-12)
./clam43.sh 0; ./clam43.sh 1e-10
mkdir -p $1; cp out/*.json $1/
