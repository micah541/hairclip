#!/usr/bin/env python3
"""D5A gate: Z1 box (boxIII literals) and ramp norms (rampN2 literals) in Lean shape, with the sharp Lemma O constants (R2)
and with the present repo literals (R1).
 (i)  Z1 box, CELL form: GZ.scan (1/4 cells, = chain) -- rigorous sup over [253,379.5].
 (ii) Z1 box, CELL form, 1/64 cells (rigorous, finer: the pointwise Lean route is at least as good as any cell form).
 (iii) ramp N_k^2 with step-function sup parts: cone pieces split in NSUB sub-cells, local (b0_i,b1_i,bz_i) from
      GZ.point_bounds on the sub-cell, local U1(b_i), D1_i = min(b1_i, sf^1.5 (b_i/L) kap2); A parts unchanged (global).
      per piece N_k += (A_P,k + sqrt(sum_i B_i,k^2 l_i))^2."""
import sys, os, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import d5a_gate as G
from d5a_gate import arb, A, Q, upf, dec, str_
GZ = G.GZ; p = G.p
out = {}
for V in ('R2', 'R1'):
    S = G.variant(V); mf, far = GZ.members_fixedL(S)
    R = {}
    for step, tag in ((Q(1, 4), 'cells_1/4'), (Q(1, 64), 'cells_1/64')):
        z, n = GZ.scan(S, 253, Q('379.5'), mf, step=step)
        R[tag] = dict(b0=str_(z['b0'][0], 10), b1=str_(z['b1'][0], 10), bz=str_(z['bz'][0], 10),
                      room=[str_(G.LIT_BOX[i] / z[k][0] - 1, 5) for i, k in enumerate(('b0', 'b1', 'bz'))],
                      ok=[bool(z[k][0].upper() <= G.LIT_BOX[i].lower()) for i, k in enumerate(('b0', 'b1', 'bz'))])
    z, n = GZ.scan(S, 253, Q('379.5'), mf)
    b0, b1, bz = z['b0'][0], z['b1'][0], z['bz'][0]
    cut = A(Q('331.5'))
    for NSUB in (1, 8, 32):
        N = [arb(0)] * 4
        for a, b in ((arb(253), cut), (cut, A(Q('379.5')))):
            Aa, Bb = G.piece_AB(S, a, b, S['CONE'], b0, b1cap=b1, z0cap=bz)
            l2 = [arb(0)] * 4
            for i in range(NSUB):
                ai = a + (b - a) * i / NSUB; bi = a + (b - a) * (i + 1) / NSUB
                c0, c1, cz = GZ.point_bounds(S, ai, bi, S['CONE'])
                Ub = S['U1'](bi); kap2 = S['CONE']['m2'] + S['CONE']['d2']; sf = 1 + b0 * b0
                D1 = sf ** A(Q('1.5')) * (bi / S['CONE']['L']) * kap2
                D1 = D1 if D1.upper() < c1.upper() else c1
                z0 = c0 + Ub; z0 = z0 if z0.upper() < cz.upper() else cz
                Bi = [z0, D1 + p * Ub, D1 + p * p * Ub, D1 + p ** 3 * Ub]
                el = (bi / ai).log()
                for k in range(4): l2[k] += Bi[k] ** 2 * el
            for k in range(4): N[k] += (Aa[k] + l2[k].sqrt()) ** 2
        R['ramp_NSUB%d' % NSUB] = dict(N=[str_(x, 10) for x in N], room=[str_(G.LIT_N2[k] / N[k] - 1, 5) for k in range(4)],
                                       ok=[bool(N[k].upper() <= G.LIT_N2[k].lower()) for k in range(4)])
    out[V] = R
    print(V, json.dumps(R, indent=0))
json.dump(out, open(os.path.join(G.OUT, 'd5a_gate_box.json'), 'w'), indent=1)
