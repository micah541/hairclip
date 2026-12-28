#!/bin/bash
# run a program of this directory: nice 19, isolated
cd "$(dirname "$0")/.."; exec nice -n 19 $HOME/venv/bin/python3 -I -B scripts/"$@"
