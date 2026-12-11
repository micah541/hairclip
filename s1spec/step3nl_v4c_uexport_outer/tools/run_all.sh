#!/bin/bash
# sequential production chain (one process at a time; nice 19 + RSS watchdog 800 MB, 0.5 s poll, via wd.py)
set -e
cd /home/claude/s1spec/step3nl_v4c_uexport_outer/tools
export PYTHONHASHSEED=0
UXT=/home/claude/s1spec/step3nl_v4c_uexport/tools
for r in 1 2; do
  python3 wd.py 800 ../logs/u_outer_run$r.log -- python3 -B u_outer.py --out ../out/u_outer_run$r.json
  grep -q "rc=0" ../logs/u_outer_run$r.log
done
cp ../out/u_outer_run1.json ../out/u_outer.json
for r in 1 2; do nice -n 19 python3 -B gen_lean.py --inp ../out/u_outer.json --outdir ../out/lean_run$r > ../logs/gen_lean_run$r.log; done
rm -rf ../out/lean; cp -r ../out/lean_run1 ../out/lean
# replay_v2 (frozen, u_export stage) on the unchanged export (literals kept) and on the patched copy (tighter outer literals, informational)
nice -n 19 python3 -B patch_export.py --exp /home/claude/s1spec/step3nl_v4c_uexport/out/u_export.json --outer ../out/u_outer.json --out ../out/u_export_outerpatched.json > ../logs/patch_export.log
cd $UXT
for r in 1 2; do
  python3 wd.py 800 /home/claude/s1spec/step3nl_v4c_uexport_outer/logs/replay_v2_keep_run$r.log -- python3 -B replay_v2.py --inp ../out/u_export.json --out /home/claude/s1spec/step3nl_v4c_uexport_outer/out/replay_v2_keep_run$r.json
done
python3 wd.py 800 /home/claude/s1spec/step3nl_v4c_uexport_outer/logs/replay_v2_patched.log -- python3 -B replay_v2.py --inp /home/claude/s1spec/step3nl_v4c_uexport_outer/out/u_export_outerpatched.json --out /home/claude/s1spec/step3nl_v4c_uexport_outer/out/replay_v2_patched.json
echo ALLDONE
