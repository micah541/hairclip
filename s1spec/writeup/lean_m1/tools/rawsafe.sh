#!/usr/bin/env bash
# usage: rawsafe.sh CWFlow/Curve/X.lean [min_commit_MB]   -- like lean_bridge/tools/raw.sh, but watchdog kills lean below min_commit_MB (default 2500)
cd /mnt/c/Users/micahw/agents/lean/CWFlow || exit 2
f=${1//\//\\}
m=${2:-2500}
cmd.exe /c "cd /d C:\\Users\\micahw\\agents\\lean\\CWFlow && set RAW_MIN_MB=$m&& python scratch_curve\\rawlean.py $f" 2>&1 | tr -d '\r'
