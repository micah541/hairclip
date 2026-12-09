#!/bin/bash
# Chart addendum stage: run twice under the RSS watchdog (800 MB, no ulimit -v), nice 19, one process at a time; compare outputs byte for byte.
set -e
ST=/home/claude/s1spec/step3nl_v4c_chart_addendum
cd $ST
export PYTHONHASHSEED=0
for r in 1 2; do
  nice -n 19 python3 -B code/rsswatch.py logs/run$r.watch.json 800 -- python3 -B code/chart_addendum.py > logs/run$r.log 2>&1
  cp out/chart_addendum.json logs/chart_addendum.run$r.json
  cp out/chart_addendum.timing.json logs/chart_addendum.run$r.timing.json
done
if cmp -s logs/chart_addendum.run1.json logs/chart_addendum.run2.json; then echo "IDENTICAL $(sha256sum out/chart_addendum.json)"; else echo "DIFFER"; exit 1; fi
