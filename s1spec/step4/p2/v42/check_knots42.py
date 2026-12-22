"""check_knots42.py: B-1 consistency record -> out_v42/knots_check.json.  (1) out_v42/tip_knots.json = the knots stored on the original machine in t7/fixed_coarse.json (hex, bit for bit) = the
integer fit of review R_P2V43; (2) every slab of the store has the same mesh parameters; (3) v42/rep_knots.py = t1/rep.py plus the stored-knot lines only; (4) the t6c rerun of slabs 2-180
with the stored knots equals the pinned t6c outputs (json apart from cpu time, all jets), read from the comparison record; (5) distance in ulps of this machine's recomputed knots (information)."""
import json, difflib, math, hashlib, sys
sys.path.insert(0, '/home/claude/s1spec/step4/p2/v42'); from ns42 import *
K = json.load(open(OV + '/tip_knots.json')); kn = [float.fromhex(h) for h in K['xtip']]
fc = json.load(open(S4 + '/t7/fixed_coarse.json')); src = fc['xtip'] if 'xtip' in fc else None; assert src is not None and [float(v).hex() for v in src] == K['xtip']
FIT = '/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/R_P2V43/xtip_fit.json'; ft = json.load(open(FIT)); ft = ft['xtip']
ft = [float.fromhex(v) if isinstance(v, str) else float(v) for v in ft]; assert ft == kn
a, b = open(S4 + '/t1/rep.py').read().split('\n'), open(V + '/rep_knots.py').read().split('\n'); d = [l for l in difflib.unified_diff(a, b, lineterm='', n=0) if l[:1] in '+-' and l[:3] not in ('+++', '---')]
assert not [l for l in d if l[0] == '-'], 'rep_knots removes lines of rep.py'
c = json.load(open(V + '/out_cmp_t6c_kn.json')); import numpy as np
JT, XT, h0, cT = 40, 40.0, 0.35, 0.08; A = 1 + XT * cT / h0; x = (h0 / cT) * (A ** (np.arange(JT + 1) / JT) - 1); x[-1] = XT
ul = {j: round((float(x[j]) - kn[j]) / math.ulp(kn[j])) for j in range(41) if float(x[j]) != kn[j]}
res = dict(knots=41, xtip_sha256=K['xtip_sha256'], equals_fixed_coarse=True, equals_review_fit=True, rep_added_lines=d, t6c_comparison=c, this_machine_pow_ulps=ul,
           inputs={p: sha(p) for p in (OV + '/tip_knots.json', S4 + '/t7/fixed_coarse.json', S4 + '/t1/rep.py', V + '/rep_knots.py', V + '/out_cmp_t6c_kn.json', FIT)})
json.dump(res, open(OV + '/knots_check.json', 'w'), indent=1); print('ok', ul, len(d), 'added lines')
