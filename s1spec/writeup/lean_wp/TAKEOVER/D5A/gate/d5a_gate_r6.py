#!/usr/bin/env python3
"""D5A gate, route R6 (proposed Lean route for intIII): no mu grid.  Cells = cone pieces [253-eps,331.5], [331.5,379.5]
(sup part global: b0/b1/bz caps) + each far piece split in NSUB sub-cells (local Fb, U1, D1).  For a window W = [lo, hi]
(hand-off radius) of the zone-III integral, lo >= 253 - eps, hi <= 700 + eps, hi <= 2 lo + 3 eps.  Case = the cell c that
contains lo: W c [a_c, min(2 b_c + 3 eps, 700 + eps)]; every cell meeting that container contributes its clipped log-length
(upper bound ln(min(b,hi)/max(a,lo))) to ||B||^2 and every piece met contributes A_P.  Sum over pieces of (A_P + ||B||_P)^2,
then Minkowski with deltaU and the (1+1e-6) safety factor.  Lean: one norm_num inequality per case (2 + 2 NSUB cases)."""
import sys, os, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import d5a_gate as G
from d5a_gate import arb, A, Q, upf, dec, str_
NSUB = int(sys.argv[1]) if len(sys.argv) > 1 else 4
S = G.variant(os.environ.get('D5A_VAR', 'R2')); p = G.p
mf, far = G.GZ.members_fixedL(S); z1, _ = G.GZ.scan(S, 253, Q('379.5'), mf)
b0, b1, bz = z1['b0'][0], z1['b1'][0], z1['bz'][0]
eps = dec('1e-5'); cut = A(Q('331.5'))
PC = G.pieces(S, b0, b1, bz, cut, eps)
k0 = A(Q('0.04')) / 113
cells = []   # (piece index, a, b, B[k])
for P in (0, 1):
    a, b, Aa, Bb = PC[P]; cells.append((P, a, b, Bb))
for P in (2, 3):
    a, b, Aa, Bb = PC[P]
    for i in range(NSUB):
        ai = a + (b - a) * i / NSUB; bi = a + (b - a) * (i + 1) / NSUB
        psi = S['WIN'][-1]['F0'].atan() + k0 * (1 + A(Q('0.25'))).sqrt() * (bi - A(Q('379.5'))); Fb = (psi + S['FAR']['d1']).tan()
        Ub = S['U1'](bi); sf = 1 + Fb * Fb; kap2 = S['FAR']['m2'] + S['FAR']['d2']
        D1 = sf ** A(Q('1.5')) * (bi / S['FAR']['L']) * kap2
        cells.append((P, ai, bi, [Fb + Ub, D1 + p * Ub, D1 + p * p * Ub]))
TOP = arb(700) + eps
best = [arb(0)] * 3; arg = [None] * 3; rows = []
for c, (Pc, ac, bc, _) in enumerate(cells):
    lo = ac; hi = 2 * bc + 3 * eps
    hi = hi if hi.upper() < TOP.lower() else TOP
    l2 = {}; met = set()
    for (P, a, b, Bk) in cells:
        x0 = a if a.lower() >= lo.upper() else lo; x1 = b if b.upper() <= hi.lower() else hi
        if x1.upper() <= x0.lower(): continue
        el = (arb(upf(x1)) / arb(float(x0.lower()))).log(); met.add(P)
        for k in range(3): l2[(P, k)] = l2.get((P, k), arb(0)) + Bk[k] ** 2 * el
    tot = [sum(((PC[P][2][k] + l2[(P, k)].sqrt()) ** 2 for P in sorted(met)), arb(0)) for k in range(3)]
    rows.append(dict(case=c, lo=str_(lo, 8), hi=str_(hi, 8), pieces=sorted(met), tot=[str_(x, 10) for x in tot]))
    for k in range(3):
        if best[k].upper() < tot[k].upper(): best[k] = arb(upf(tot[k])); arg[k] = c
SAFE = 1 + dec('1e-6')
nI = [(best[k].sqrt() + G.dU(k)) ** 2 * SAFE for k in range(3)]
R = dict(route='R6', NSUB=NSUB, ncases=len(cells), nIII=[str_(x, 20) for x in nI],
         room_rel=[str_(G.NEED2[k] / nI[k] - 1, 6) for k in range(3)], ok=[bool(nI[k].upper() <= G.NEED2[k].lower()) for k in range(3)],
         worst_case=arg, cases=rows,
         lean_literal_proposal='per case: closed sum <= NEED2_k (17-digit, lower); see D5A_SCOPE.md')
print({k: v for k, v in R.items() if k != 'cases'})
json.dump(R, open(os.path.join(G.OUT, 'd5a_gate_r6_%s_%d.json' % (os.environ.get('D5A_VAR', 'R2'), NSUB)), 'w'), indent=1)
