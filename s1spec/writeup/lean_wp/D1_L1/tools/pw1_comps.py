"""D1_L1 pre-check part 3 (exact rationals): the level-1 coefficient lists of NumD1Comps (ramp q/topJ/classes, outer T2/T3)
recomputed from Lean's F1 literals with the chain's enumerators (ramp_rep.level_terms mode J, outer_L2.level_classes) in
Fractions; checks true sum per basis key <= literal.  Also the F3 field coefficients (Yz) against Lean's exact zone
coefficients.  Writes out/pw1_comps.json."""
import sys, os, re, json, math
from fractions import Fraction as F
sys.argv = [sys.argv[0], 'd9']
src = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'pw1_base.py')).read()
exec(src[:src.index('j = 1; n = 3')])
comps_src = open(H + 'NumD1Comps.lean').read()
COMPS = {}
for mm in re.finditer(r'^def (c_\w+) : Comps := \[(.*)\]\s*$', comps_src, re.M):
    COMPS[mm.group(1)] = {(int(a), int(b)): F(c) for a, b, c in re.findall(r'\((\d+), (\d+), ([0-9.e\-+]+)\)', mm.group(2))}
def leib(d):
    for p in range(d + 1):
        for q in range(d + 1 - p):
            u = d - p - q; yield p, q, u, math.factorial(d) // (math.factorial(p) * math.factorial(q) * math.factorial(u))
def fold(I, SUP):
    I = sorted(I); fac = F(1)
    while len(I) > 2 and I[0] < 2: fac *= SUP[I[0]]; I = I[1:]
    return tuple(I), fac
def At_box(M0, M1, U, fk):
    return At_exact((M0, M1, U, None, None, fk))
def merge(lst):
    d = {}
    for c, k in lst: d[k] = d.get(k, F(0)) + c
    return d
CH = {}
def cmp(name, true):
    lit = COMPS[name]; ok = set(true) <= set(lit) and all(true[k] <= lit[k] for k in true)
    rooms = {str(k): float(lit[k] / true[k] - 1) if true[k] else None for k in true}
    CH[name] = dict(ok=ok, rooms=rooms, keys_true=sorted(map(str, true)), keys_lit=sorted(map(str, lit)))
# ---------------- ramp (ramp_rep.level_terms, mode J, PM3_DIRECT)
j = 1; n = 3
AtR = {k: v for k, v in At_box(F(1, 20), F(9, 10), F(1, 20), 'ramp').items()}
# A-orders up to r+u: at level 1 the IBP adds u <= 1 to r <= 2 -> need (i, 3) for (0,2) pair entries with r = 2: compute rmax 3
def At_exact3(M0, M1, U, fk):
    Asym = L.asym(Q_(U.numerator, U.denominator))[0]; subs = {}
    for k in range(5):
        for t_ in 'ab':
            key = (fk, t_, k)
            if key in F1: subs[sp.Symbol('f%s%d' % (t_, k))] = sp.Rational(F1[key].numerator, F1[key].denominator)
    subs[sp.Symbol('m1')] = sp.Rational(M1.numerator, M1.denominator)
    out = {}
    for key in Asym:
        if key[1] > 3: continue
        out[key] = {}
        for X, lst in Asym[key].items():
            tot = F(0); okk = True
            for c in lst:
                coef, rest = c.as_coeff_Mul(); v = (sp.Abs(coef) * rest).subs(subs)
                if not v.is_Rational: okk = False; break
                v = sp.Rational(v); tot += F(int(v.p), int(v.q))
            if okk: out[key][X] = tot
            else: out[key][X] = None
    return out
AtR = At_exact3(F(1, 20), F(9, 10), F(1, 20), 'ramp')
SUPR = {0: F(1, 50), 1: F(9, 10)}
jf = {}; cls = {}
for (a, b), mons in T[j].items():
    if (a, b) == (n, n): continue
    if b <= j: wts = [((a, b), 0, F(1))]
    elif a == b: wts = [((b, b), 0, F(1))]
    elif a == j: wts = [((j, j), 1, F(1, 2))]
    else: wts = [((a, j), 1, F(1)), ((a + 1, j), 0, F(1))]
    tag = 'top' if a == b == j + 1 else 'pairs'
    for (m, i, r), co in mons.items():
        if m == 0: continue
        if a == j and b == j + 1 and m == 3:
            c0 = F(co)
            for X, val in AtR[(i, r)].items():
                I, fac = fold([j, j + 1] + list(X), SUPR)
                cls.setdefault(('pairs', I), []).append((c0 * val * fac, (m, 0)))
            continue
        for pr, d, v in wts:
            for p, q, u, mult in leib(d):
                R = r + u; c0 = v * mult * 4 ** p * F(co)
                for X, val in AtR[(i, R)].items():
                    assert val is not None, ('missing F1 order', i, R, X)
                    if not X: jf.setdefault((tag, pr), []).append((c0 * val, (m, q))); continue
                    I, fac = fold(list(pr) + list(X), SUPR)
                    cls.setdefault((tag, I), []).append((c0 * val * fac, (m, q)))
for k in (0, 1):
    lst = []
    for (tag, pr), cl in jf.items():
        if tag != 'pairs': continue
        x, y = pr
        if x == y == k: lst += cl
        elif k in pr: lst += [(c / 2, kk) for c, kk in cl]
    cmp('c_F2_ramp_1_q_%d_%d' % (k, k), merge(lst))
cmp('c_F2_ramp_1_topJ_1', merge(jf[('top', (2, 2))])); cmp('c_F2_ramp_1_topJ_2', merge(jf[('top', (2, 2))]))
print('ramp classes:', sorted(cls))
cmp('c_F2_ramp_1_cls12_data_1_1', merge(cls[('pairs', (1, 2))])); cmp('c_F2_ramp_1_cls12_data_2_2', merge(cls[('pairs', (1, 2))]))
cmp('c_F2_ramp_1_cls13_young_1', merge(cls[('pairs', (1, 3))]))
# ---------------- outer (outer_L2.level_classes, level 1: direct)
AtO = At_exact3(F(1, 2), F(1), F(81, 500), 'O'); SUPO = {0: F(331, 500), 1: F(583, 500)}
clo = {}
for (a, b), mons in T[j].items():
    if (a, b) == (n, n): continue
    for (m, i, r), co in mons.items():
        if m == 0: continue
        for X, val in AtO[(i, r)].items():
            I, fac = fold([a, b] + list(X), SUPO)
            clo.setdefault(I, []).append((F(co) * val * fac, (m, 0)))
print('outer classes:', sorted(clo))
for I, nm in (((0, 1), 'cls01_sup_w'), ((1, 1), 'cls11_sup_w'), ((1, 2), 'cls12_sup_w'), ((2, 2), 'cls22_sup_w'), ((1, 3), 'cls13_sup_w2_over_Theta')):
    cmp('c_F4_outer_1_' + nm, merge(clo[I]))
# ---------------- F3 field coefficients on [250,350] (side a = segment data, core-reference constants, ramp foot; side b = O data, O constants)
j = 1; n = 3
dS = level(BOX['seg'], 1); dC = level(BOX['core'], 1); dO = level(BOX['O'], 1)
def side(data, ref, foot):
    W = data['L4'][2]; Wr = ref['L4'][2]; M1 = data['M1']; M1ref = ref['M1']; d = DFRAC * ref['amin'] / M1ref ** 2; mu = 5 * M1ref / Wr
    A_ = data['YC'][2] + 9 * W * W / (4 * d) + mu * W * W / 2 + 25 * M1 ** 2 / (2 * mu)
    Af = (2 * F(13, 25) * F(15, 8) * DEL2 * W * W / Wr) if foot else F(0)
    return A_, Af, 5 * M1 ** 2 / mu, M1 ** 2 / (2 * mu)
FA = side(dS, dC, True); FB = side(dO, dO, False)
LITA = (F('1.0450335166041e2'), F('2.3534577907201e0'), F('9.8724707387757e-1'), F('9.8724707378767e-2'))
LITB = (F('7.6454044284114e2'), F(0), F('3.9376093442052e0'), F('3.9376093439017e-1'))
F3 = {}
for nm, tv, lv in (('a', FA, LITA), ('b', FB, LITB)):
    F3[nm] = [dict(true=float(t), lit=float(l), ok=t <= l, room=float(l / t - 1) if t else None) for t, l in zip(tv, lv)]
out = dict(comps=CH, F3=F3)
json.dump(out, open('/home/claude/s1spec/writeup/lean_wp/D1_L1/out/pw1_comps.json', 'w'), indent=1, default=str)
for k, v in CH.items(): print('%-40s %s %s' % (k, v['ok'], v['rooms']))
for k, v in F3.items(): print('F3', k, [(x['ok'], '%.2e' % x['room'] if x['room'] is not None else None) for x in v])
# ---------------- finding (P2 outer-foot base half on [250,350]): side b with SEGMENT data (box_seg covers [60,350]) + the base
# half Z1/2 mu_o W_s^2 of the outer-foot AM-GM (mu_o of weights_t2.py:182) must be <= the field's side-b coefficients (O data)
Z1o = F(583, 500); muo = F(repr(float((dO['YC'][2] + 1) / (Z1o * dO['L4'][2] ** 2))))
def side_mixed(data, ref):
    W = data['L4'][2]; Wr = ref['L4'][2]; M1 = data['M1']; d = DFRAC * ref['amin'] / ref['M1'] ** 2; mu = 5 * ref['M1'] / Wr
    A_ = data['YC'][2] + 9 * W * W / (4 * d) + mu * W * W / 2 + 25 * M1 ** 2 / (2 * mu) + Z1o / 2 * muo * W * W
    return A_, F(0), 5 * M1 ** 2 / mu, M1 ** 2 / (2 * mu)
FBs = side_mixed(dS, dO)
F3['b_seg_with_outer_foot_half'] = [dict(true=float(t), lit=float(l), ok=t <= l, room=float(l / t - 1) if t else None) for t, l in zip(FBs, LITB)]
F3['b_O_with_outer_foot_half_chain_data'] = dict(A=float(FB[0] + Z1o / 2 * muo * dO['L4'][2] ** 2), lit=float(LITB[0]))
print('F3 b (seg data + outer-foot half):', [(x['ok'], '%.3g' % x['room'] if x['room'] else None) for x in F3['b_seg_with_outer_foot_half']])
print('F3 b with O data + outer-foot half would be A =', F3['b_O_with_outer_foot_half_chain_data'])
json.dump(dict(comps=CH, F3=F3), open('/home/claude/s1spec/writeup/lean_wp/D1_L1/out/pw1_comps.json', 'w'), indent=1, default=str)
