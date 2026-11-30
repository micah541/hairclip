"""fork D1 pre-check (exact rationals): Lean's merged pointwise bound of the ramp integrand Fi (after the FTC) against the
NumD1L2Comps lists.  Slots: P02 z0z2, P12 z1z2, P22' z2^2 (a1_2 -> a1_2 - b(V) z3, a2_3 -> a2_3 - a'(V) z3), P24 z2z4, kappa'/3 z2^3.
Folds |z0| <= 1/50, |z1| <= 9/10.  Outputs: z0^2 vs q00, z1^2 vs q11, z2^2 vs q21+top2+cls22, |z2z3| vs cls23_2_1,
|z2||z4| vs cls24_young_1, P24 vs topY_1, |z2|^3 vs cls222+top222+(4 x 223)/3.  Writes out/d1_pt.json."""
import json, re, sys
from fractions import Fraction as F
import sympy as sp
exec(open('/home/claude/s1spec/writeup/lean_wp/D1_L2/tools/d1_comps.py').read().split('# q tables')[0].split('jf = {}; cls = {}')[0])
At = {k: v for k, v in At.items() if k[1] <= 3}
SUP0, SUP1 = F(1, 50), F(9, 10)
ex = json.load(open('/home/claude/s1spec/writeup/lean_wp/D1_L2/out/d1_expr.json'))
syms = {}
def S(n):
    return syms.setdefault(n, sp.Symbol(n))
P = {k: sp.sympify(v) for k, v in ex.items()}
keyrho = lambda s: (int(s.name[1]), int(s.name[2]))
def slot(expr, mod=None):
    """per rho key: (c0, {jet X: c}) with |L| <= c0 + sum c |z_X|"""
    e = sp.expand(expr); out = {}
    for t in sp.Add.make_args(e):
        c, rest = t.as_coeff_Mul()
        fs = sp.Mul.make_args(rest)
        rh = [f for f in fs if f.name[0] == 'p']; aa = [f for f in fs if f.name[0] == 'a']
        assert len(rh) == 1 and len(aa) == 1 and len(fs) == 2, t
        i, r = map(int, aa[0].name[1:].split('_')); k = keyrho(rh[0])
        tab = dict(At[(i, r)])
        if mod and (i, r) in mod: del tab[(3,)]
        c = abs(F(int(sp.Rational(c).p), int(sp.Rational(c).q)))
        o = out.setdefault(k, [F(0), {}])
        for X, v in tab.items():
            if not X: o[0] += c * v
            else: o[1][X] = o[1].get(X, F(0)) + c * v
    return out
s02 = slot(P['(0, 2)']); s12 = slot(P['(1, 2)']); s22 = slot(P['(2, 2)'], mod={(1, 2), (2, 3)}); s24 = slot(P['(2, 4)'])
print('jets', {nm: sorted(set(X for v in sl.values() for X in v[1])) for nm, sl in (('02', s02), ('12', s12), ('22', s22), ('24', s24))})
tot = {nm: {} for nm in ('z0', 'z1', 'z2', 'z23', 'z24', 'cub', 'top')}
def add(nm, k, v): tot[nm][k] = tot[nm].get(k, F(0)) + v
for k, (c0, J) in s02.items():
    add('z0', k, c0 / 2); add('z2', k, c0 / 2)
    for X, v in J.items():
        if X == (2,): add('z2', k, v * SUP0)
        elif X == (3,): add('z23', k, v * SUP0)
        else: raise ValueError(X)
for k, (c0, J) in s12.items():
    add('z1', k, c0 / 2); add('z2', k, c0 / 2)
    for X, v in J.items():
        if X == (2,): add('z2', k, v * SUP1)
        elif X == (3,): add('z23', k, v * SUP1)
        elif X == (4,): add('z24', k, v * SUP1)
        elif X == (2, 2): add('cub', k, v * SUP1)
        else: raise ValueError(X)
for k, (c0, J) in s22.items():
    add('z2', k, c0)
    for X, v in J.items():
        if X == (2,): add('cub', k, v)
        else: raise ValueError(X)
for k, (c0, J) in s24.items():
    assert not J; add('top', k, c0)
fb0, fb1, fa1, fa2 = F1[('ramp', 'b', 0)], F1[('ramp', 'b', 1)], F1[('ramp', 'a', 1)], F1[('ramp', 'a', 2)]
kq = F(5, 2) * fb0 + fa1
add('cub', (1, 1), kq / 3); add('cub', (1, 0), (4 * kq + SUP1 * (F(5, 2) * fb1 + fa2)) / 3)
def lit(*names, w=None):
    out = {}
    for n in names:
        wt = (w or {}).get(n, F(1))
        for k, v in COMPS['c_F2_ramp_2_' + n].items(): out[k] = out.get(k, F(0)) + wt * v
    return out
targets = {'z0': lit('q_0_0'), 'z1': lit('q_1_1'), 'z2': lit('q_2_1', 'top2_1', 'cls22_data_2_1'), 'z23': lit('cls23_data_2_1'),
           'z24': lit('cls24_young_1'), 'top': lit('topY_1'),
           'cub': lit('cls222_sup_w', 'top222_sup_w', 'cls223a1_sup_dw', 'cls223b0_sup_dw', 'top223a1_sup_dw', 'top223b0_sup_dw',
                      w={'cls223a1_sup_dw': F(1, 3), 'cls223b0_sup_dw': F(1, 3), 'top223a1_sup_dw': F(1, 3), 'top223b0_sup_dw': F(1, 3)})}
bad = 0; res = {}
for nm, tv in tot.items():
    L = targets[nm]; ok = set(tv) <= set(L) and all(tv[k] <= L[k] for k in tv)
    bad += not ok
    res[nm] = dict(ok=ok, rooms={str(k): float(L[k] / tv[k] - 1) if tv[k] else None for k in tv}, true={str(k): str(v) for k, v in tv.items()})
    print('%-4s %s %s' % (nm, ok, {kk: '%.3g' % x for kk, x in res[nm]['rooms'].items() if x is not None}))
# also the Young usages
dtop, d24 = F('0.3236'), F('0.0019')
res['young_delta_sum'] = str(dtop + d24)
json.dump(dict(res=res, slots={nm: {str(k): [str(c0), {str(X): str(v) for X, v in J.items()}] for k, (c0, J) in sl.items()} for nm, sl in (('02', s02), ('12', s12), ('22', s22), ('24', s24))}),
          open('/home/claude/s1spec/writeup/lean_wp/D1_L2/out/d1_pt.json', 'w'), indent=1)
print('FAIL' if bad else 'ALL OK')
