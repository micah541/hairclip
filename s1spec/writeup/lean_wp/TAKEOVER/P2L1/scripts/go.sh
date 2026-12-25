#!/usr/bin/env bash
# go.sh Name...: start the queue in the background
T=$(cd "$(dirname "$0")/.." && pwd)
nohup bash $T/scripts/q2.sh 0 "$@" >/dev/null 2>&1 & echo $! > $T/raw/run.pid
