#!/bin/bash
# full run into directory $1 (tables.json must exist in out/)
cd "$(dirname "$0")/.."; mkdir -p $1; : > $1/inner.jsonl; : > $1/outer.jsonl
export OPENBLAS_NUM_THREADS=1
nice -n 19 python3 -I scripts/run.py $1/inner.jsonl 0.06 2-180 && nice -n 19 python3 -I scripts/outer.py $1/outer.jsonl $1/inner.jsonl 2-180
echo ALLDONE rc=$?
