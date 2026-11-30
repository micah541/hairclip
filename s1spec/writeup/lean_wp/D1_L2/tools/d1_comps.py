"""D1_L2 fork D1 pre-check (exact rationals): the level-2 ramp coefficient lists of NumD1L2Comps recomputed from Lean's F1
literals (NumD1 orders 0-3, NumD1L2 orders 4-6, ramp box) with the chain enumerator ramp_rep.level_terms at j = 2
(pairs mode J, top pair mode IBP; PM3 direct only at j <= 1).  Checks true sum per basis key <= literal.
Writes out/d1_comps.json.  Usage: python3 -B d1_comps.py"""
import sys, os, re, json, math
from fractions import Fraction as F
C = '/home/claude/s1spec/writeup/lemmaU/bulk/fix13_v37chain/t2_A'
sys.path.insert(0, C + '/rigor'); sys.dont_write_bytecode = True
cwd = os.getcwd()
import arlib as L
from arlib import WX, Q_
import sympy as sp
os.chdir(cwd)
H = '/mnt/c/Users/micahw/agents/lean/CWFlow/CWFlow/Hairclip/SAD1/'
F1 = {}
for fn in ('NumD1.lean', 'NumD1L2.lean'):
    for m in re.finditer(r'^\s+(\w+)_(a|b)(\d) : ∀ p : ℝ, \|p\| ≤ [^→]+→ \|[^|]+\| ≤ ([0-9.e\-+]+)\s*$', open(H + fn).read(), re.M):
        F1[(m.group(1), m.group(2), int(m.group(3)))] = F(m.group(4))
assert len(F1) == 56, len(F1)
T = WX.build_tables()
def At_exact(M0, M1, U, fk, rmax=4):
    Asym = L.asym(Q_(U.numerator, U.denominator))[0]; subs = {}
    for k in range(7):
        for t_ in 'ab':
            key = (fk, t_, k)
            if key in F1: subs[sp.Symbol('f%s%d' % (t_, k))] = sp.Rational(F1[key].numerator, F1[key].denominator)
    subs[sp.Symbol('m1')] = sp.Rational(M1.numerator, M1.denominator)
    out = {}
    for key in Asym:
        if key[1] > rmax: continue
        out[key] = {}
        for X, lst in Asym[key].items():
            tot = F(0)
            for c in lst:
                coef, rest = c.as_coeff_Mul(); v = (sp.Abs(coef) * rest).subs(subs)
                v = sp.Rational(v); assert v.is_Rational; tot += F(int(v.p), int(v.q))
            out[key][X] = tot
    return out
def leib(d):
    for p in range(d + 1):
        for q in range(d + 1 - p):
            u = d - p - q; yield p, q, u, math.factorial(d) // (math.factorial(p) * math.factorial(q) * math.factorial(u))
def fold(I, SUP):
    I = sorted(I); fac = F(1)
    while len(I) > 2 and I[0] < 2: fac *= SUP[I[0]]; I = I[1:]
    return tuple(I), fac
def merge(lst):
    d = {}
    for c, k in lst: d[k] = d.get(k, F(0)) + c
    return d
COMPS = {}
for mm in re.finditer(r'^def (c_\w+) : Comps := \[(.*)\]\s*$', open(H + 'NumD1L2Comps.lean').read(), re.M):
    COMPS[mm.group(1)] = {(int(a), int(b)): F(c) for a, b, c in re.findall(r'\((\d+), (\d+), ([0-9.e\-+]+)\)', mm.group(2))}
CH = {}
def cmp(name, true):
    lit = COMPS[name]; ok = set(true) <= set(lit) and all(true[k] <= lit[k] for k in true)
    rooms = {str(k): float(lit[k] / true[k] - 1) if true[k] else None for k in true}
    CH[name] = dict(ok=ok, rooms=rooms, keys_true=sorted(map(str, true)), keys_lit=sorted(map(str, lit)),
                    true={str(k): str(v) for k, v in true.items()})
j = 2; n = 4
At = At_exact(F(1, 20), F(9, 10), F(1, 20), 'ramp')
SUP = {0: F(1, 50), 1: F(9, 10)}
FSUP = {'a1': (F1[('ramp', 'a', 1)], F1[('ramp', 'a', 2)]), 'b0': (F1[('ramp', 'b', 0)], F1[('ramp', 'b', 1)])}
M1R = F(9, 10)
def top_jet(i, R, X):
    if len(X) != 1: return None
    if i == 2 and X[0] == R and R >= 2: return 'a1'
    if i == 1 and X[0] == R + 1: return 'b0'
    return None
jf = {}; cls = {}; monlog = []
for (a, b), mons in T[j].items():
    if (a, b) == (n, n): continue
    if b <= j: wts = [((a, b), 0, F(1))]
    elif a == b: wts = [((j, n), 0, F(1)), ((j, j), 2, F(1, 2))]
    elif a == j: wts = [((j, j), 1, F(1, 2))]
    else: wts = [((a, j), 1, F(1)), ((a + 1, j), 0, F(1))]
    tag = 'top' if a == b == j + 1 else 'pairs'
    for (m, i, r), co in mons.items():
        if m == 0: continue
        monlog.append(((a, b), (m, i, r), str(co)))
        for pr, d, v in wts:
            for p, q, u, mult in leib(d):
                R = r + u; c0 = v * mult * 4 ** p * F(co)
                for X, val in At[(i, R)].items():
                    if not X:
                        jf.setdefault((tag, pr), []).append((c0 * val, (m, q))); continue
                    assert not (tag == 'top' and pr == (j, n))
                    I, fac = fold(list(pr) + list(X), SUP)
                    ft = top_jet(i, R, X) if sorted(I) == [2, 2, 3] and X == (3,) else None
                    cls.setdefault((tag, I, ft), []).append(dict(c=c0 * val * fac, c_nof=c0 * fac, k=(m, q), i=i, R=R, X=X, pr=pr))
# q tables (mode J pairs)
for k in range(j + 1):
    lst = []
    for (tag, pr), cl in jf.items():
        if tag != 'pairs': continue
        x, y = pr
        if x == y == k: lst += cl
        elif k in pr: lst += [(c / 2, kk) for c, kk in cl]
    for nm in (['c_F2_ramp_2_q_%d_%d' % (k, k)] if k < 2 else ['c_F2_ramp_2_q_2_1', 'c_F2_ramp_2_q_2_2']):
        cmp(nm, merge(lst))
c0 = jf[('top', (j, n))]; c2 = jf[('top', (j, j))]
for nm in ('c_F2_ramp_2_topY_1', 'c_F2_ramp_2_topY_2'): cmp(nm, merge(c0))
for nm in ('c_F2_ramp_2_top2_1', 'c_F2_ramp_2_top2_2'): cmp(nm, merge(c2))
print('jf keys', sorted(jf)); print('classes', sorted((k, len(v)) for k, v in cls.items()))
name = {('pairs', (2, 2)): ['cls22_data_2_1', 'cls22_data_2_2'],
        ('pairs', (2, 3)): ['cls23_data_2_1', 'cls23_data_2_2', 'cls23_data_3_1', 'cls23_data_3_2', 'cls23_data_3_3'],
        ('pairs', (2, 4)): ['cls24_data_2_1', 'cls24_data_2_2', 'cls24_young_1', 'cls24_young_2'],
        ('pairs', (2, 2, 2)): ['cls222_sup_w'], ('top', (2, 2, 2)): ['top222_sup_w']}
for (tag, I, ft), lst in cls.items():
    if ft is None:
        for nm in name[(tag, I)]: cmp('c_F2_ramp_2_' + nm, merge([(e['c'], e['k']) for e in lst]))
    else:
        dcomps = []
        for e in lst:
            f, fp = FSUP[ft]; m, q = e['k']
            dcomps += [(e['c_nof'] * f, (m, q + 1)), (e['c_nof'] * f * 4, (m, q)), (e['c_nof'] * fp * M1R, (m, q))]
        cmp('c_F2_ramp_2_%s223%s_sup_dw' % ('cls' if tag == 'pairs' else 'top', ft), merge(dcomps))
        CH['kappa_%s_%s' % (tag, ft)] = dict(entries=[(str(e['c_nof']), e['k'], e['i'], e['R'], e['pr']) for e in lst])
out = dict(comps=CH, monomials=monlog, At={str(k): {str(X): str(v) for X, v in d.items()} for k, d in At.items() if k[1] <= 3})
json.dump(out, open('/home/claude/s1spec/writeup/lean_wp/D1_L2/out/d1_comps.json', 'w'), indent=1, default=str)
bad = 0
for k, v in CH.items():
    if 'ok' in v:
        print('%-36s %s %s' % (k, v['ok'], {kk: '%.2e' % x for kk, x in v['rooms'].items() if x is not None}))
        bad += not v['ok']
print('missing lists:', sorted(set(c for c in COMPS if 'ramp_2' in c) - set(CH)))
print('FAIL' if bad else 'ALL OK', bad)
