#!/usr/bin/env bash
# compile the P2 files given, each on its own (no stop on failure)
D=$(cd "$(dirname "$0")" && pwd)
for f in "$@"; do bash $D/run.sh $f > $D/../raw/q_$f.txt 2>&1; done
