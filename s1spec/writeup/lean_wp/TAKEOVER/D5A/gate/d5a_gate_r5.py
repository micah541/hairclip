#!/usr/bin/env python3
"""D5A gate, route R5: R3 (clipped windows, sharp Lean Lemma O constants, eps = 1e-5 drift, (1+1e-6) safety) with the
sup part B of the two FAR pieces replaced by a step-function majorant on NSUB sub-cells (local slope Fb(b_i), U1(b_i),
D1(b_i)); per piece  int_{W cap P} z_k^2 <= (A_P,k + ||B_k||_{L^2(W cap P, ds)})^2.  Imports d5a_gate (no side effects)."""
import sys, os, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import d5a_gate as G
from d5a_gate import arb, A, Q, upf, dec, str_
NSUB = int(sys.argv[1]) if len(sys.argv) > 1 else 64
S = G.variant('R2'); p = G.p
mf, far = G.GZ.members_fixedL(S); z1, _ = G.GZ.scan(S, 253, Q('379.5'), mf)
b0, b1, bz = z1['b0'][0], z1['b1'][0], z1['bz'][0]
eps = dec('1e-5'); cut = A(Q('331.5'))
PC = G.pieces(S, b0, b1, bz, cut, eps)
k0 = A(Q('0.04')) / 113
def far_steps(a, b):
    out = []
    for i in range(NSUB):
        ai = a + (b - a) * i / NSUB; bi = a + (b - a) * (i + 1) / NSUB
        psi = S['WIN'][-1]['F0'].atan() + k0 * (1 + A(Q('0.25'))).sqrt() * (bi - A(Q('379.5'))); Fb = (psi + S['FAR']['d1']).tan()
        Ub = S['U1'](bi); sf = 1 + Fb * Fb; kap2 = S['FAR']['m2'] + S['FAR']['d2']
        D1 = sf ** A(Q('1.5')) * (bi / S['FAR']['L']) * kap2
        out.append((ai, bi, [Fb + Ub, D1 + p * Ub, D1 + p * p * Ub]))
    return out
STEPS = [None, None, far_steps(PC[2][0], PC[2][1]), far_steps(PC[3][0], PC[3][1])]
def l2B(k, P, lo, hi):
    a, b, Aa, Bb = PC[P]
    if STEPS[P] is None:
        x0 = a if a.lower() >= lo.upper() else lo; x1 = b if b.upper() <= hi.lower() else hi
        if x1.upper() <= x0.lower(): return None
        el = (arb(upf(x1)) / arb(float(x0.lower()))).log(); return Bb[k] ** 2 * el
    tot = arb(0); hit = False
    for ai, bi, Bi in STEPS[P]:
        x0 = ai if ai.lower() >= lo.upper() else lo; x1 = bi if bi.upper() <= hi.lower() else hi
        if x1.upper() <= x0.lower(): continue
        hit = True; el = (arb(upf(x1)) / arb(float(x0.lower()))).log(); tot += Bi[k] ** 2 * el
    return tot if hit else None
NMU = 4000; mu_lo = arb(253) / 700; Sx = [arb(0)] * 3; worst = [None] * 3
for i in range(NMU):
    m_a = mu_lo + (1 - mu_lo) * i / NMU; m_b = mu_lo + (1 - mu_lo) * (i + 1) / NMU
    lo = 350 * m_a; lo = lo if lo.lower() > 253 else arb(253); lo = lo - eps; hi = 700 * m_b + eps
    tot = [arb(0)] * 3
    for P in range(4):
        for k in range(3):
            l2 = l2B(k, P, lo, hi)
            if l2 is None: continue
            tot[k] += (PC[P][2][k] + (l2 if l2.lower() > 0 else arb(upf(l2))).sqrt()) ** 2
    for k in range(3):
        if Sx[k].upper() < tot[k].upper(): Sx[k] = arb(upf(tot[k])); worst[k] = float(m_a)
SAFE = 1 + dec('1e-6')
nI = [(Sx[k].sqrt() + G.dU(k)) ** 2 * SAFE for k in range(3)]
R = dict(route='R5', NSUB=NSUB, nIII=[str_(x, 20) for x in nI], room_rel=[str_(G.NEED2[k] / nI[k] - 1, 6) for k in range(3)],
         ok=[bool(nI[k].upper() <= G.NEED2[k].lower()) for k in range(3)], worst_mu=worst)
print(R); json.dump(R, open(os.path.join(G.OUT, 'd5a_gate_r5_%d.json' % NSUB), 'w'), indent=1)
