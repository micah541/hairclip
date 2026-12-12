#!/usr/bin/env python3
"""LU_Z3D gate.  G1: exact (Fraction) Lean-shaped arithmetic of the reductions Seg/BoxOut (every literal as in Lean).
G2: route rooms of the still-open fields at the CURRENT repo literals (LemmaU/Spec.lean padded box + rampN2; new
boxOutIII literals), read from the D5A arb outputs (route R1 = repo devC/devF; R6 for intIII).  G2 is NOT an exact
Lean-shaped replay (that is unit U0b, owed before U5-U8 proofs)."""
import json, os, sys
from fractions import Fraction as F
H = os.path.dirname(os.path.abspath(__file__)); OUT = os.path.join(H, 'out'); os.makedirs(OUT, exist_ok=True)
D5 = os.path.join(H, '..', '..', 'D5A', 'gate', 'out')
p = F(5123, 5000); cU = F(816, 625); a1 = F(3, 20000)
rows = []
def chk(name, lhs, rhs):
    ok = lhs <= rhs; rows.append(dict(row=name, lhs=float(lhs), rhs=float(rhs), room_rel=float(rhs / lhs - 1) if lhs else None, ok=ok)); return ok
# seg3 (Lean: LU_Z3D Seg.lean)
c350 = F(1202, 1000)
chk('seg.rpow 350 <= 1.202^32', F(350), c350 ** 32)
chk('seg.M0 0.10032 <= 3/20', F('0.10032'), F(3, 20))
chk('seg.M1 0.42016 <= 13/25', F('0.42016'), F(13, 25))
chk('seg.Z0 0.014306 + 1.46343e-8*350*1.202 <= 161/1000', F('0.014306') + F('1.46343e-8') * 350 * c350, F(161, 1000))
chk('seg.pU p*cU*a1*350*1.202 <= 0.09', p * cU * a1 * 350 * c350, F('0.09'))
chk('seg.Z1 0.42016 + 0.09 <= 61/100', F('0.42016') + F('0.09'), F(61, 100))
chk('seg.domain 350 <= 379.5', F(350), F('379.5'))
# box_out (Lean: BoxOut.lean); U700_le: Uprof alpha1 700 <= cU*alpha1*(700*11748690/10^7)  (Zone3V2/AxisAngle.lean:69)
U7 = cU * a1 * (700 * F(11748690, 10 ** 7))
for nm, f0, f1 in (('B3Ubc', F('0.15'), F('0.52')), ('III', F(2, 5), F(9, 10))):
    chk('out.%s M0 <= 1/2' % nm, f0, F(1, 2))
    chk('out.%s M1 <= 1' % nm, f1, F(1))
    chk('out.%s Z0 f0 + U700 <= 331/500' % nm, f0 + U7, F(331, 500))
    chk('out.%s Z1 f1 + p*U700 <= 1166/1000' % nm, f1 + p * U7, F(1166, 1000))
# Lean route of BoxOut.lean (boxOut_pt): U700 <= 0.1611, p*0.1611 <= 0.1651, then the two branches
chk('out.hnum U700 <= 0.1611', U7, F('0.1611'))
chk('out.h2 p*0.1611 <= 0.1651', p * F('0.1611'), F('0.1651'))
for nm, f0, f1 in (('B3Ubc', F('0.15'), F('0.52')), ('III', F(2, 5), F(9, 10))):
    chk('out.lean.%s Z0 f0 + 0.1611 <= 331/500' % nm, f0 + F('0.1611'), F(331, 500))
    chk('out.lean.%s Z1 f1 + 0.1651 <= 1166/1000' % nm, f1 + F('0.1651'), F(1166, 1000))
g1_ok = all(r['ok'] for r in rows)
# G2
d = json.load(open(os.path.join(D5, 'd5a_gate.json')))
R1 = d['routes']['R1']; R0 = d['routes']['R0']
lit_box = dict(b0=F('0.10032'), b1=F('0.42016'), bz=F('0.014306'))
lit_N2 = [F('8.289e-5'), F('0.1016'), F('1.35806'), F(25350)]
g2 = []
for k in ('b0', 'b1', 'bz'):
    v = F(R1['Z1'][k]); g2.append(dict(row='boxIII.' + k, route='R1 arb (chain 1/4-cell scan)', val=float(v), lit=float(lit_box[k]), room_rel=float(lit_box[k] / v - 1), ok=v < lit_box[k]))
for k in range(4):
    v = F(R1['rampN2'][k]); g2.append(dict(row='ramp.N2_%d' % k, route='R1 arb whole pieces' + (' (needs Lemma R; horizon costs 3.1e-6 rel)' if k == 3 else ''), val=float(v), lit=float(lit_N2[k]), room_rel=float(lit_N2[k] / v - 1), ok=v < lit_N2[k]))
b7 = R0['box700']
for k, L in (('b0', F(2, 5)), ('b1', F(9, 10))):
    v = F(b7[k]); g2.append(dict(row='boxOutIII.' + k, route='R0 arb 700-box (chained far scan)', val=float(v), lit=float(L), room_rel=float(L / v - 1), ok=v < L))
r6 = json.load(open(os.path.join(D5, 'd5a_gate_r6_R1_4.json')))
for k in range(3):
    g2.append(dict(row='intIII.k%d' % k, route='R6 R1 arb, 4 far sub-cells', val=float(F(r6['nIII'][k])), lit='nIIIneed2', room_rel=float(F(r6['room_rel'][k])), ok=r6['ok'][k]))
res = dict(G1=rows, G1_ok=g1_ok, G2=g2, G2_ok=all(r['ok'] for r in g2), note=__doc__)
json.dump(res, open(os.path.join(OUT, 'z3d_gate.json'), 'w'), indent=1, default=str)
for r in rows: print('G1', 'PASS' if r['ok'] else 'FAIL', r['row'], '%.6g' % r['room_rel'])
for r in g2: print('G2', 'PASS' if r['ok'] else 'FAIL', r['row'], '%.3g' % r['room_rel'], r['route'])
print('G1_ok', g1_ok, 'G2_ok', res['G2_ok'])
