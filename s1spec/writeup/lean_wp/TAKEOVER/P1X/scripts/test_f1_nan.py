"""Negative test for R_P1X F-1: verify that non-finite arb balls (nan, +inf, -inf, 0 +/- inf)
in C or h are rejected with ArithmeticError by ub, l2, residual, residual2, tails, residual3, sups, lengthdata."""
import sys, os, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from core2 import *

setprec(128)
K, M = 4, 8
C_ok = [[arb(1, 0) * arb(2) ** (-20 - k - n) for n in range(M)] for k in range(K + 1)]
h_ok = arb(2) ** -20

# Sanity check: valid finite C_ok succeeds
r1 = residual(C_ok, h_ok)
r2, _ = residual2(C_ok, h_ok)
r3, _, _, _ = residual3(C_ok, h_ok, {0: 1e-3, 3: 1e3})
tl = tails(C_ok)
_, sp = sups(C_ok)
Li, w = lengthdata(C_ok, h_ok)
assert all(math.isfinite(x) and x > 0 for x in [r1[0], r2[0], r3[0], sp[0], w]) and Li.is_finite()

bad_balls = {
    'nan': arb(float('nan')),
    'pos_inf': arb(float('inf')),
    'neg_inf': arb(float('-inf')),
    'inf_rad': arb(0, float('inf')),
}

results = {}
for bname, bval in bad_balls.items():
    C_bad = [list(row) for row in C_ok]
    C_bad[2][3] = bval
    calls = {
        'ub': lambda bval=bval: ub(bval),
        'l2': lambda C_bad=C_bad: l2(C_bad[2], 0),
        'residual_C': lambda C_bad=C_bad: residual(C_bad, h_ok),
        'residual_h': lambda bval=bval: residual(C_ok, bval),
        'residual2_C': lambda C_bad=C_bad: residual2(C_bad, h_ok),
        'residual2_h': lambda bval=bval: residual2(C_ok, bval),
        'tails_C': lambda C_bad=C_bad: tails(C_bad),
        'residual3_C': lambda C_bad=C_bad: residual3(C_bad, h_ok, {0: 1e-3, 3: 1e3}),
        'residual3_h': lambda bval=bval: residual3(C_ok, bval, {0: 1e-3, 3: 1e3}),
        'sups_C': lambda C_bad=C_bad: sups(C_bad),
        'lengthdata_C': lambda C_bad=C_bad: lengthdata(C_bad, h_ok),
        'lengthdata_h': lambda bval=bval: lengthdata(C_ok, bval),
    }
    for cname, fn in calls.items():
        key = f'{bname}:{cname}'
        try:
            got = fn()
            results[key] = f'ACCEPTED:{got}'
        except ArithmeticError:
            results[key] = 'refused'

all_refused = all(v == 'refused' for v in results.values())
out = dict(test='R_P1X F-1 non-finite ball rejection', cases=len(results), all=all_refused, tests=results)
out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'out', 'f1_nan_test.json')
json.dump(out, open(out_path, 'w'), indent=1)
print(json.dumps(dict(all=all_refused, cases=len(results))))
if not all_refused:
    sys.exit(1)
