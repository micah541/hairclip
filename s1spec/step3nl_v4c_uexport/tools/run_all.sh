#!/bin/bash
# sequential production chain (one process at a time; nice 19 + RSS watchdog 800 MB via wd.py)
set -e
cd /home/claude/s1spec/step3nl_v4c_uexport/tools
export PYTHONHASHSEED=0
for r in 1 2; do
  python3 wd.py 800 ../logs/u_export_run$r.log -- python3 -B u_export.py --out ../out/u_export_run$r.json
  grep -q "rc=0" ../logs/u_export_run$r.log
done
cp ../out/u_export_run1.json ../out/u_export.json
for r in 1 2; do
  python3 wd.py 800 ../logs/replay_v2_run$r.log -- python3 -B replay_v2.py --inp ../out/u_export.json --out ../out/replay_v2_run$r.json
  nice -n 19 python3 -B gen_numu.py --inp ../out/u_export.json --outdir ../out/lean_run$r > ../logs/gen_numu_run$r.log
done
cp ../out/replay_v2_run1.json ../out/replay_v2.json; rm -rf ../out/lean; cp -r ../out/lean_run1 ../out/lean
nice -n 19 python3 -B make_spec_patch.py --inp ../out/u_export.json --out ../out/Spec_lean.patch > ../logs/make_spec_patch.log
echo ALLDONE
