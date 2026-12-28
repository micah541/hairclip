#!/usr/bin/env bash
# chain.sh: after the running w.sh is DONE, compile the rest
T=/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/P2T
p=$(cat $T/raw/pid); while kill -0 $p 2>/dev/null; do sleep 5; done
grep -q DONE $T/raw/STATE && exec bash $T/w.sh "$@"
