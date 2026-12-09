#!/bin/bash
# W3P: run the two main scripts twice under the RSS watchdog (800 MB, no ulimit -v), nice 19, one process at a time; compare byte for byte.
set -e
ST=/home/claude/s1spec/writeup/lean_wp/TAKEOVER/W3P
cd $ST
export PYTHONHASHSEED=0
for r in 1 2; do
  for t in pf1_spn n1_sym; do
    nice -n 19 python3 -B tools/rsswatch.py logs/$t.run$r.watch.json 800 -- python3 -B tools/$t.py > logs/$t.run$r.log 2>&1
  done
  for f in n1_sym spn_literals pf1_exact; do cp out/$f.json logs/$f.run$r.json; done
done
for f in n1_sym spn_literals pf1_exact; do
  if cmp -s logs/$f.run1.json logs/$f.run2.json; then echo "IDENTICAL $(sha256sum out/$f.json)"; else echo "DIFFER $f"; exit 1; fi
done
