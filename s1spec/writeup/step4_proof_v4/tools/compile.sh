#!/bin/bash
# usage: compile.sh <tex file>  (MiKTeX, scratch dir on Windows)
B=/mnt/c/Users/micahw/hairclip_texbuild2/v4; mkdir -p $B; cp "$1" $B/; n=$(basename "$1" .tex); cd $B
P=$(find /mnt/c/Users/micahw/AppData/Local/Programs/MiKTeX -name pdflatex.exe | head -1)
for k in 1 2 3; do "$P" -interaction=nonstopmode "$n.tex" > run$k.txt 2>&1; done
echo errors $(grep -c '^!' $n.log) undef $(grep -c 'undefined' $n.log) multiply $(grep -c 'multiply' $n.log) overfull $(grep -c '^Overfull' $n.log)
grep -A4 '^!' $n.log | head -60; grep 'undefined\|multiply' $n.log | head -20; grep 'Output written' $n.log
