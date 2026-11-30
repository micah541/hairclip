#!/usr/bin/env bash
# usage: c.sh X   (X = file stem in CWFlow/Hairclip/LemmaO/) -- lint, then queued compile; log with sha256
X=$1; R=/mnt/c/Users/micahw/agents/lean/CWFlow; F=CWFlow/Hairclip/LemmaO/$X.lean
L=/home/claude/s1spec/writeup/lean_wp/WP2/logs/compile_$X.log
{ echo "# $F sha256 $(sha256sum $R/$F | cut -d' ' -f1)  $(date -Iseconds)"
  python3 /home/claude/s1spec/writeup/lean_plan/tools/import_closure.py CWFlow.Hairclip.LemmaO.$X
} > $L 2>&1
grep -q "heavy=\[\]" $L || { echo LINT FAIL; cat $L; exit 1; }
nice -n 19 /home/claude/s1spec/writeup/lean_bridge/tools/lq.sh $F 4000 >> $L 2>&1
tail -c 6000 $L
