# LOG R_WITN4 (Dec 27)
Run: `scripts/py.sh NAME.py` (detached, nice 19, PID in tmp/, RSS limit 700 MB). Results out/NAME.json, .log. Uses R_WITN3/scripts/{lb,s1}.py (own evaluators of the Lean base and S1).
- joint.py: item 1. tipx.py: tip, all cells; tipz.py: the 7 cells left (424 450 536 549 584 752 754) with degree 20 and 60 pieces. raycyl.py, raycyl60.py (60 pieces): U, cylinders, ray. c7x.py: C7. rowx.py: RowData. dOx.py: dOs.
- Fixes in my scripts: angle offset; suprema by splitting instead of sum of absolute values; chi/zeta argument clipped to [0,1]; FA has the factor chi twice (f1, f2 contain chi), checked against DefsEnergy.lean:171-174.
- c7x.py uses the pads as ball allowance 1e-28.
Reviewed hashes (Lean): CertE 1b68f6e5, Foot e44090bf, Main d60df8dd, Tay 88c0ba17, TimeE f98bb71c, TipE 032bcb60 (= snap4). Scripts: c6base 43d0e1e4, c6cyl2 13e74f3e, c6ray2 5c415748, c6tip3 7cfd5b06, c7c 6aae832b, dO 9023fff3, tab eee10309, utab c3b21d66, utab2 2ed1fa7f, gen_E 910be10e.
Tables: c6U fc3720cb, c6tipE 5cf82267, c6ray 7ee6d7ac, c6cyl 803fa3fc, c7 0f0c631d. RowData.lean sha in out/rowx.json.
- dOx.py was stopped by me after the point part (out/dOx_points.log): its time balls were too wide to compare c with the author's C (3e-6 relative); replaced by dOb.py (C x 0.99, 64 balls), 0 failures.
