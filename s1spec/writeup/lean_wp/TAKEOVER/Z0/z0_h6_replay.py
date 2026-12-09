#!/usr/bin/env python3
"""Z0 review: replay of the H6 closure numbers (zone3.py:161-207) in python-flint arb, with Lean's literals,
and of the robust restatement proposed in Z0_REVIEW.md.  Read-only on all inputs (no file is read: every
number below is typed from Lean sources / certified JSON and cited in Z0_REVIEW.md).
usage: nice -n 19 python3 -B z0_h6_replay.py   (RSS watchdog 800 MB via resource polling, no ulimit -v)"""
import sys, json, resource, threading, os, time
from flint import arb, ctx
ctx.prec = 160
def _wd():
    while True:
        if resource.getrusage(resource.RUSAGE_SELF).ru_maxrss > 800*1024: os._exit(99)
        time.sleep(0.2)
threading.Thread(target=_wd, daemon=True).start()
A = arb
def up(x): return float(x.upper())
sq = lambda s: 1 + s*s
tan_add = lambda a, d: (a.atan() + d).tan()
p = A('1.0246'); al = A('1.5e-4'); c13 = A('1.3056'); ell = A('1.5').log()
U1 = lambda y: c13*al*A(y)**p
# Lean: H6/Arc.lean devC, devF (upper bounds of Lemma O deviations at the horizon)
C1c, C2c, G3c = A('0.007481'), A('0.03956'), A('0.023915')
C1f, C2f, G3f = A('0.0043727'), A('0.038095'), A('0.028771')
s0, m2c, n3c, m2f, n3f = A('0.08'), A('0.03'), A('0.004'), A('0.04'), A('0.004')
Lc, Lf = A(50), A(113)
dAng, dCurv = A('1.6e-5'), A('8e-5')          # H6/EndFace.lean drift constants
def W(sig): return 1/((-(4*(sig + A('0.3')))).exp() + 1 + (4*(sig - ell - A('0.3'))).exp())
def wmin_on(eps):
    # 1/W is convex in sigma: max of 1/W on [-eps, ell] is at an endpoint
    a, b = 1/W(-A(eps)), 1/W(ell)
    return 1/(a if a.upper() > b.upper() else b)
def piece(Lx, s_x, kx, Lm, n3m, g3m, sm, length):
    return sq(s_x)**2*(sq(sm)**A('0.25')*(Lx/Lm)**A('1.5')*(n3m + g3m) + 3*(s_x + sm)*kx**2*(A(length)/Lx).sqrt())
def run(Bh, lo=A(150), eps=0, route='A', extra_ang=A(0), F0data=None, cone_len=(97, 79, 102), far_len=((97, 79), (226, 226)), drift=True, label=''):
    wm = wmin_on(eps)
    Eu = [A(x)/wm for x in Bh]
    ellw = ell + A(eps)*0                      # Sobolev constant kept at length ln 1.5 (shorter length is the worse case)
    S0 = (Eu[0]/ellw + 2*(Eu[0]*Eu[1]).sqrt()).sqrt(); S1 = (Eu[1]/ellw + 2*(Eu[1]*Eu[2]).sqrt()).sqrt()
    WINF = [(A(150), A(225), lo, A(253)/A('1.5')), (A(253)/A('1.5'), A(253), A(253)/A('1.5'), A(253))]
    ws = [dict(y0=y0, y1=y1, F0=U1(yb) + S0, D1=p*U1(yb) + S1, Ub=U1(yb)) for (rho, yb, y0, y1) in WINF]
    F0s = max((w['F0'] for w in ws), key=up)
    dA = dAng if drift else A(0); dC = dCurv if drift else A(0)
    s_cov = tan_add(s0, max(C1c, C1f, key=up) + dA)
    if route == 'A': s_str = tan_add(s0, 2*S0 + extra_ang)
    else:            s_str = (F0s.atan() + A(F0data).atan() + extra_ang).tan()
    sm_c, sm_f = tan_add(s0, C1c), tan_add(s0, C1f)
    k_cov = sq(s0)**A('1.5')*m2c + max(C2c, (Lc/Lf)*C2f, key=up) + dC
    K2_cov = sq(s_cov)**A('1.5')*k_cov
    k_str = max((Lc*w['D1']/w['y0'] for w in ws), key=up); K2_str = sq(s_str)**A('1.5')*k_str
    acc = A(0)
    for w in ws:
        pw = ((w['y0']**-3 - w['y1']**-3)/3).sqrt()
        nw = w['y0']**A('-1.5')*(Eu[2].sqrt() + Eu[1].sqrt()) + ((p*p - p)*w['Ub'] + 3*(w['F0'] + s_str)*w['D1']**2)*pw
        acc += nw**2
    K3_str = sq(s_str)**2*sq(F0s)**A('0.25')*Lc**A('1.5')*acc.sqrt()
    partsC = [K3_str, piece(Lc, s_cov, k_cov, Lc, n3c, G3c, sm_c, cone_len[0]), piece(Lc, s_cov, k_cov, Lc, n3c, G3c, sm_c, cone_len[1]),
              piece(Lc, s_cov, k_cov, Lf, n3f, G3f, sm_f, cone_len[2])]
    K3c = sum((v*v for v in partsC), A(0)).sqrt()
    kf_cov = sq(s0)**A('1.5')*m2f + max(C2f, (Lf/Lc)*C2c, key=up) + (Lf/Lc)*dC
    K2f = sq(s_cov)**A('1.5')*kf_cov
    partsF = [piece(Lf, s_cov, kf_cov, Lc, n3c, G3c, sm_c, l) for l in far_len[0]] + [piece(Lf, s_cov, kf_cov, Lf, n3f, G3f, sm_f, l) for l in far_len[1]]
    K3f = sum((v*v for v in partsF), A(0)).sqrt()
    out = dict(label=label, wmin=up(wm), S0=up(S0), S1=up(S1), F0s=up(F0s),
               strip=dict(sS=up(s_str), kS=up(K2_str), nS=up(K3_str)),
               cone=dict(slope=up(max(s_cov, s_str, key=up)), K2=up(max(K2_cov, K2_str, key=up)), K3=up(K3c)),
               far=dict(slope=up(s_cov), K2=up(K2f), K3=up(K3f)))
    out['margins'] = dict(cone=[0.25/out['cone']['slope'], 0.18/out['cone']['K2'], 0.18/out['cone']['K3']],
                          far=[0.25/out['far']['slope'], 0.3/out['far']['K2'], 0.3/out['far']['K3']])
    return out
BF = ('4.87165e-6', '2.62614e-4', '0.02582')            # Lean LemmaU.Bfine / BhFine after re-tune bhat101
BF_OLD = ('4.8722e-6', '2.6267e-4', '0.025848')
BH2 = tuple(repr(2*float(x)) for x in ('4.92217e-6', '5.64998e-4', '0.370787'))   # 2*Bhat_new (B3U(a) crude)
R = []
R.append(run(BF, drift=False, label='R1 chain replica (zone3.py H6), Lean devC/devF, new BhFine, no drift'))
R.append(run(BF, drift=True, label='R2 as Lean h6Closure_drift (drift 1.6e-5, 8e-5), new BhFine'))
R.append(run(BF_OLD, drift=True, label='R3 as R2 at the old BhFine (gate F-2 situation)'))
# robust restatement: strip window extended down to 147 lambda_1 (eps = ln(150/147)), honest piece lengths, 3 far pieces
import math
eps147 = A(150).log() - A(147).log()
R.append(run(BF, lo=A(147), eps=eps147, route='A', extra_ang=A('1e-3'), cone_len=(100, 85, 115), far_len=((100, 85), (232, 120, 120)),
             label='R4 robust, route A (H5 at t1 + 2 S0 + 1e-3 end-face allowance), strip [147,253], pieces 100/85/115, far 100/85 + 232/120/120'))
R.append(run(BF, lo=A(147), eps=eps147, route='B', F0data='0.0928', cone_len=(100, 85, 115), far_len=((100, 85), (232, 120, 120)),
             label='R5 robust, route B (ray angle + axis angle, t1 data |f| <= 0.0928 on centres [300,380] [v3.2 text value, est for v44])'))
R.append(run(BF, lo=A(147), eps=eps147, route='B', F0data='0.12855', cone_len=(100, 85, 115), far_len=((100, 85), (232, 120, 120)),
             label='R6 robust, route B with the (H4)-audit axis angle tan(0.12782) = 0.12855'))
for f in (2, 4, 10, 20, 28.7):
    Bx = tuple(repr(float(x)*f) for x in BF)
    R.append(run(Bx, lo=A(147), eps=eps147, route='A', extra_ang=A('1e-3'), cone_len=(100, 85, 115), far_len=((100, 85), (232, 120, 120)), label='R7 robust route A, strip energies x%s' % f))
R.append(run(BH2, drift=True, label='R8 chain formulas with the crude 2*Bhat_new on the whole strip (does NOT close: shows U-fine is needed)'))
for r in R:
    print(r['label']); print('   wmin %.9f S0 %.8f S1 %.8f F0s %.6f' % (r['wmin'], r['S0'], r['S1'], r['F0s']))
    print('   strip (sS,kS,nS) = %.8f %.8f %.8f' % (r['strip']['sS'], r['strip']['kS'], r['strip']['nS']))
    print('   cone  %.6f %.6f %.6f   margins %s' % (r['cone']['slope'], r['cone']['K2'], r['cone']['K3'], ['%.3f' % m for m in r['margins']['cone']]))
    print('   far   %.6f %.6f %.6f   margins %s' % (r['far']['slope'], r['far']['K2'], r['far']['K3'], ['%.3f' % m for m in r['margins']['far']]))
json.dump(R, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'z0_h6_replay.json'), 'w'), indent=1)
# exact arithmetic facts quoted in the review
from fractions import Fraction as Fr
print('h6_strict_drift products:', float(Fr('0.1016')*Fr('2.46')), float(Fr('0.0708')*Fr('2.54')), float(Fr('0.0719')*Fr('2.50')), float(Fr('0.0876')*Fr('2.85')), float(Fr('0.1316')*Fr('2.27')), float(Fr('0.1616')*Fr('1.85')))
print('real requirement ratios K/bound:', 0.25/0.1016, 0.18/0.0708, 0.18/0.0719, 0.25/0.0876, 0.3/0.1316, 0.3/0.1616)
print('maxrss MB', resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1024)
