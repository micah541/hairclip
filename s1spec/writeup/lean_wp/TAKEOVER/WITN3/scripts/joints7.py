"""[cert] Joints of the base of slab 2 at tc = TCA (C7): bounds of the differences of the neighbouring polynomials of theta~ and kappa~''' at most r = 1e-24 beyond a joint, against the pads 1e-20, 1e-16 of c7c.py; at the
reflection point l the reflected polynomials are compared.   usage: joints7.py OUT.json      (statement of joints.py: the true jumps are 0; clause `end` of c7c.py: every printed end is within 1e-25 of the element end)"""
import sys, os, json
OUTF = os.path.abspath(sys.argv[1]); sys.argv = ['x']; HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE + '/../../P2CERT/scripts')
from quad import *
import slabc as SC
B = base(2); st = st0(); ELS = []; r = arb('1e-24'); mx = [arb(0)] * 2; m0 = [arb(0)] * 2
for e in range(B.N):
    A = SC.std_element(B, e, st); st = nxt(A); ELS.append((B.x[e](TCA), B.h[e](TCA), [sum((q * TCA ** m for m, q in enumerate(A[n].P)), arb_poly([0])) for n in ('th', 'kxxx')]))
the = st['the'](TCA)
def upd(j, d):
    c = [abs(v).upper() for v in d.coeffs()]; v = sum((c[i] * r ** i for i in range(len(c))), arb(0)).upper(); mx[j] = mx[j].max(v); m0[j] = m0[j].max(c[0]) if c else m0[j]
for (x0, h0, P), (x1, h1, Q) in zip(ELS, ELS[1:]):
    for j in range(2): upd(j, P[j](arb_poly([1, 2 / h0])) - Q[j](arb_poly([-1, 2 / h1])))
x0, h0, P = ELS[-1]
for j in range(2): p, q = P[j](arb_poly([1, 2 / h0])), P[j](arb_poly([1, -2 / h0])); upd(j, p - ((2 * the - q) if j == 0 else -q))
rows = [dict(quantity=n, at_joint=up(a, 3), certified_max=up(v, 3), pad=p, ok=bool(v <= arb(p)), place='c7c S%d' % k) for n, a, v, p, k in (('theta~', m0[0], mx[0], '1e-20', 0), ("kappa~'''", m0[1], mx[1], '1e-16', 4))]
o = dict(all=all(w['ok'] for w in rows), joints=B.N, r='1e-24', rows=rows); json.dump(o, open(OUTF, 'w'), indent=1); print(json.dumps(o))
