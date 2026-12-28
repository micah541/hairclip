"""[cert] Joints of the base: jumps, overhang of the cells, and the pads JT, PJ, JP and the pads of C7.   usage: joints.py OUT.json
Exact statement (Lean, P2K.SlabData.fixed: jet, jetk): theta~, kappa~ .. kappa~'''' of the base are continuous, so every jump at a joint is 0.  The programs know the two neighbouring polynomials only as balls; the numbers
"jump" below are upper bounds of |difference| of these balls (0 is inside).
A program that uses the polynomial of element e at a point up to r beyond a joint makes an error  D(x) = p_e(x) - p_(e+-1)(x),  |D^(j)(x)| <= sum_i |D_i| i!/(i-j)! r^(i-j)  (D_i: Taylor coefficients at the joint, balls,
complete: the polynomials are finite).  Position: |difference of g~| <= r sup |D|  (same value at the joint).
The overhang r is computed from the tables: tip: hull of the ball xI of the feet (all frames of B') and of X(s) +- sx; ray: [xl_i, xh_i]; C7: end balls + rounding (2^-100)."""
import sys, os
OUTF = os.path.abspath(sys.argv[1]); sys.argv = ['x']; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from utab2 import *
from tab import Tab, fr, A as AQ
import time
from math import perm
from c6ray import cells
t0 = time.time(); z1 = arb(0, 1); O = {}
def diffpol(E, e):
    """coefficients (in x) of theta_(e-1) - theta_e at the joint x_e"""
    x = E.el[e][0]; h0, h1 = E.el[e - 1][1], E.el[e][1]; a = E.el[e - 1][2](arb_poly([E.loc(e - 1, x), 2 / h0])); b = E.el[e][2](arb_poly([E.loc(e, x), 2 / h1])); d = a - b; return [abs(v).upper() for v in d.coeffs()]
def jump(c, j, r): return sum((c[i] * perm(i, j) * (r ** (i - j) if i > j else 1) for i in range(j, len(c))), arb(0)).upper()
def tab_(E, es, r):
    """sup over joints of |D^(j)|, j = 0..4 (theta~, kappa~ .. kappa~''') at distance <= r, and of the position"""
    J = [arb(0)] * 5
    for e in es:
        c = diffpol(E, e); J = [a.max(jump(c, j, r)) for j, a in enumerate(J)]
    return J, (r * J[0]).upper()
s_ = lambda v: up(v, 3) if bool(v > 0) else '0'
nm = ('theta', 'kappa', "kappa'", "kappa''", "kappa'''"); rowsO = []; ok = True
def row(q, need, pad, where):
    global ok; g = bool(need <= pad); ok &= g; rowsO.append(dict(quantity=q, certified_max=s_(need), pad=s_(arb(pad)), ok=g, ratio='%.3g' % float((arb(pad) / need).lower()) if bool(need > 0) else 'inf', place=where))
# ---- tip
Z = arb(0); T_ = Tab('check', os.path.join(OUT, 'c6tipE_table.json')); g_ = lambda k: AQ(fr(T_.d[k])); R = arb(2) ** -32; Q0 = [g_('q0.%d' % i) for i in range(3)]; QB = [p + z1 * R for p in Q0]; E = End(75); TB = Tip(E, QB[0], QB[1]); X1c = sb.xChi1; rf3, LF = f3obj()
CE = list(Cells(TB, 0, 60, 1 / 16, [LF, sb.xChi0, X1c])); assert len(CE) == int(T_.d['sizes'].split()[0]) + 1; ov = Z; used = set(); sens = Z; kE = int(T_.d['sizes'].split()[1]); sT = Z
tk = lambda c: X1c if T_.d['t.%d' % c] == 'xChi1' else g_('t.%d' % c)
for c, (_a, _b, e, x0) in enumerate(CE):
    a, b = tk(c), tk(c + 1); m = g_('%d.m' % c); I = ball(a, b); r = arb(I.rad()).upper(); _m, _r, _p, (xI, uI, dI) = TB.cell(a, b, e, x0, 8)
    v = arb_series([g_('%d.X.7' % c)], 8); zs = arb_series([z1 * r, 1], 8)
    for i in range(6, -1, -1): v = v * zs + g_('%d.X.%d' % (c, i))
    Xr = v[0]; Xr = (_p[0][0] + z1 * abs(v[1]).upper() * r); H = [xI[0], Xr + z1 * g_('%d.sx' % c)]; xl, h = E.el[e][0], E.el[e][1]
    for y in H:
        lo, hi = y.lower(), y.upper(); o1, o2 = (xl - lo).upper(), (hi - xl - h).upper()
        if e == 0: assert bool(lo >= -1) ; o1 = arb(0)                                    # x < 0: same polynomial (odd extension), no joint
        if bool(o1 > 0): used.add(e); ov = ov.max(o1)
        if bool(o2 > 0): used.add(e + 1); ov = ov.max(o2)
    if c <= kE: ta = g_('%d.ta' % c); sens = sens.max(((1 + (ta + arb('1e-6')) ** 2) * fmax([g_('%d.s1' % c), g_('%d.s2' % c)]) * F(1001, 1000) / (Q0[1] - R)).upper()); sT = sT.max((1 + (ta + arb('1e-6')) ** 2).upper())
rT = ov; es = range(1, len(E.el)); Jm, _ = tab_(E, es, Z); J, G = tab_(E, es, rT); J6, G6 = tab_(E, es, arb('1e-6')); L = Q0[1] + R; Lm = Q0[1] - R
O['tip'] = dict(overhang=s_(rT), joints=len(E.el) - 1, crossed=len(used), jump_at_joint=dict(zip(nm, map(s_, Jm))), at_overhang=dict(zip(nm + ('position',), map(s_, J + [G]))), at_1em6=dict(zip(nm + ('position',), map(s_, J6 + [G6]))))
JT, PJ = arb('1e-28'), arb('1e-14')
for lab, J_, G_ in (('actual overhang', J, G), ('r = 1e-6', J6, G6)):
    row('position / L in footF, footV [%s]' % lab, (G_ / Lm).upper(), JT, 'c6tip3 res (eps0, eps0_, eps, eps_), nrm (dist)'); row('angle d [%s]' % lab, J_[0], JT, 'c6tip3 dsup (eta, mc, ms)'); row('tan d [%s]' % lab, (sT * J_[0]).upper(), JT, 'c6tip3 ta')
    row('frame derivatives (1+t^2) max(s1,s2) d + position [%s]' % lab, (sens * J_[0] + G_ / Lm).upper(), JT, 'c6tip3 e0, e1'); row('V - psi3 al - h2 al^2 (no base term)', Z, JT, 'c6tip3 ew')
    row('t = tan d at the exact foot [%s]' % lab, (arb('3.25') * F(1001, 1000) * J_[0]).upper(), PJ, 'c6tip3 tb, BX, W0'); row('K0 = L kappa [%s]' % lab, (L * J_[1]).upper(), PJ, 'c6tip3 BX, W0'); row("K1 = L^2 kappa' [%s]" % lab, (L * L * J_[2]).upper(), PJ, 'c6tip3 BX, W0'); row('U [%s]' % lab, (G_ / Lm).upper(), PJ, 'c6tip3 BX, W0')
# ---- ray
Y_ = Tab('check', os.path.join(OUT, 'c6ray_table.json')); E = End(900); C = cells(E, 16.0, 712.); ov = Z; JPm = None
for i, (a, b, e) in enumerate(C):
    xl, h = E.el[e][0], E.el[e][1]; lo, hi = AQ(fr(Y_.d['%d.xl' % i])), AQ(fr(Y_.d['%d.xh' % i])); ov = ov.max((xl - lo).upper()).max((hi - xl - h).upper()); p = (kbd(4, lo - F(1, 1000)) * 2 * (3 * arb('1e-6')) ** 2).upper(); JPm = p if JPm is None else JPm.min(p.lower())
es = [e for e in range(1, len(E.el)) if 15 < E.xl[e] < 720]; Jm, _ = tab_(E, es, Z); J, G = tab_(E, es, ov); O['ray'] = dict(overhang=s_(ov), joints=len(es), jump_at_joint=dict(zip(nm, map(s_, Jm))), at_overhang=dict(zip(nm + ('position',), map(s_, J + [G]))))
row('angle', J[0], JT, 'c6ray2 psi, p0, v_'); row('position (yB)', G, JT, 'c6ray2 y0, yL, y1, lo, hi, v_')
for j in (1, 2, 3): row(nm[j], J[j], JPm.lower(), 'c6ray2 W[%d] (JP, smallest value)' % j)
O['ray']['JP_min'] = dn(JPm, 3)
json.dump(dict(all=ok, tables={'c6tipE_table.json': T_.sha(), 'c6ray_table.json': Y_.sha()}, **O, rows=rowsO), open(OUTF, 'w'), indent=1)
for k in O: print(k, json.dumps(O[k]))
for w in rowsO: print(w['ok'], '|', w['quantity'], '|', w['certified_max'], '|', w['pad'], '|', w['ratio'], '|', w['place'])
print('all', ok, round(time.time() - t0, 1), 's')
