"""D1_L2 fork B pre-check (exact rationals; Lean formulas = chain formulas).
(1) Lean's structured A-jet bounds (i <= 2, r <= 3) == chain weights_exact.build_At_sym (symbolic, U and M1 free);
(2) Lean's merged baseQ2 coefficients |c_ir| <= chain sum_m co_(m,i,r) (pair by pair);
(3) level-2 classification (port of weights_t2.Reg.level / classify_x, exact Fractions on Lean's F1 literals) per box,
    and Lean's YC0..3 / U / W2 / W3 / Ws formulas (as in PW2Base.lean) reproduce it exactly;
(4) float sanity vs the chain's arb Reg.level (chain sups, not Lean literals; rel <= 1e-9 expected).
Writes out/b_consts.json.  Read-only on the chain.  Run: (ulimit -v 800000; nice -n 19 python3 -B tools/b_base.py)"""
import sys, os, re, json
from fractions import Fraction as F
C = '/home/claude/s1spec/writeup/lemmaU/bulk/fix13_v37chain/t2_A'
sys.path.insert(0, C + '/rigor'); sys.dont_write_bytecode = True
cwd = os.getcwd(); os.chdir(C + '/rigor')
import arlib as L
from arlib import WX, Q_
import sympy as sp
os.chdir(cwd)
W = '/home/claude/s1spec/writeup/lean_wp/D1_L2/'
H = '/mnt/c/Users/micahw/agents/lean/CWFlow/CWFlow/Hairclip/SAD1/'
F1 = {}
for fn in ('NumD1.lean', 'NumD1L2.lean'):
    for m in re.finditer(r'^\s+(\w+)_(a|b)(\d) : ∀ p : ℝ, \|p\| ≤ [^→]+→ \|[^|]+\| ≤ ([0-9.e\-+]+)\s*$', open(H + fn).read(), re.M):
        F1[(m.group(1), m.group(2), int(m.group(3)))] = F(m.group(4))
assert len(F1) == 56, len(F1)
p = F(10246, 10000)
ps = sp.Rational(10246, 10000)
CHK = {}
def chk(nm, ok, info=''):
    CHK[nm] = dict(ok=bool(ok), info=str(info))
# ---------------------------------------------------------------- (1) jet bounds
a = sp.symbols('a0:5'); b = sp.symbols('b0:5'); M1, Um = sp.symbols('M1 Um', positive=True)
z2, z3, z4 = sp.symbols('z2 z3 z4', positive=True)       # stand for |z_k|
c1 = ps**2 - ps
G0A, G1A, G2A, G3A = a[1], a[2]*M1, a[3]*M1**2 + a[2]*(ps**2*Um + z2), a[4]*M1**3 + 3*a[3]*M1*(ps**2*Um + z2) + a[2]*(ps**3*Um + z3)
G0B, G1B, G2B, G3B = b[1], b[2]*M1, b[3]*M1**2 + b[2]*(ps**2*Um + z2), b[4]*M1**3 + 3*b[3]*M1*(ps**2*Um + z2) + b[2]*(ps**3*Um + z3)
q1 = [c1*ps**k*Um for k in range(4)]; q2 = [(2*ps)**k*ps**2*Um**2 for k in range(4)]
GA = [G0A, G1A, G2A, G3A]; GB = [G0B, G1B, G2B, G3B]
def leib(r): return sum(sp.binomial(r, k)*(GA[k]*q1[r-k] + GB[k]*q2[r-k]) for k in range(r + 1))
V2b = z2 + ps**2*Um; V3b = z3 + ps**3*Um
lean = {}
lean[(2, 0)] = a[0]; lean[(2, 1)] = a[1]*M1; lean[(2, 2)] = a[2]*M1**2 + a[1]*V2b
lean[(2, 3)] = a[3]*M1**3 + 3*a[2]*M1*V2b + a[1]*V3b
lean[(1, 0)] = a[0] + b[0]*(M1 + ps*Um)
lean[(1, 1)] = a[1]*M1 + b[1]*M1*(M1 + ps*Um) + b[0]*(V2b + ps**2*Um)
lean[(1, 2)] = (a[2]*M1**2 + a[1]*V2b) + (b[2]*M1**2 + b[1]*V2b)*(M1 + ps*Um) + 2*b[1]*M1*(V2b + ps**2*Um) + b[0]*(V3b + ps**3*Um)
lean[(1, 3)] = (a[3]*M1**3 + 3*a[2]*M1*V2b + a[1]*V3b) + (b[3]*M1**3 + 3*b[2]*M1*V2b + b[1]*V3b)*(M1 + ps*Um) \
    + 3*(b[2]*M1**2 + b[1]*V2b)*(V2b + ps**2*Um) + 3*b[1]*M1*(V3b + ps**3*Um) + b[0]*(z4 + 2*ps**4*Um)
for r in range(4): lean[(0, r)] = leib(r)
WX.UQ = sp.Symbol('U')
At, FA, FB, m1 = WX.build_At_sym(rmax=3)
Zs = sp.symbols('Z0:10'); zmap = {2: z2, 3: z3, 4: z4}
sub = {FA[k]: a[k] for k in range(5)}; sub.update({FB[k]: b[k] for k in range(5)}); sub[m1] = M1; sub[sp.Symbol('U')] = Um
for key, e in lean.items():
    tot = 0
    for X, lst in At[key].items():
        mon = 1
        for x in X: mon *= zmap[x]
        tot += sum(lst).subs(sub)*mon
    d = sp.expand(tot - e)
    chk('jet %s Lean == chain At' % (key,), d == 0, d)
# expanded coefficient polynomials (the Lean defs AbIR / AtIR_X are these, checked by ring in Lean)
EXP = {}
for key, e in lean.items():
    P = sp.Poly(sp.expand(e), z2, z3, z4)
    EXP[key] = {mon: sp.factor(c) for mon, c in P.terms()}
# ---------------------------------------------------------------- (2) merged coefficients vs chain table
T = WX.build_tables()
LQ = open(H + 'PW2Q.lean').read()
body = LQ[LQ.index('def baseQ2'):LQ.index('/-- The cutoff')]
syms = {('a%d_%d' % (i, r)): sp.Symbol('a%d_%d' % (i, r)) for i in range(3) for r in range(4)}
zz = {('z%d' % k): sp.Symbol('z%d' % k) for k in range(5)}
expr = body[body.index(':=') + 2:].replace('^', '**')
Q = sp.sympify(expr, locals={**syms, **zz})
Q = sp.expand(Q)
pairs = {}
for (aa, bb), mons in T[2].items():
    zmon = sp.Symbol('z%d' % aa)*sp.Symbol('z%d' % bb)
    cz = sp.expand(Q).coeff(sp.Symbol('z%d' % aa), 1 if aa != bb else 2)
    cz = cz.coeff(sp.Symbol('z%d' % bb), 1) if aa != bb else cz
    cz = sp.expand(cz)
    chain = {}
    for (m, i, r), co in mons.items(): chain[(i, r)] = chain.get((i, r), 0) + F(co)
    for (i, r), csum in chain.items():
        lc = F(str(cz.coeff(syms['a%d_%d' % (i, r)])))
        chk('pair %s a%d_%d |lean %s| <= chain %s' % ((aa, bb), i, r, lc, csum), abs(lc) <= csum)
    leftover = sp.expand(cz - sum(cz.coeff(syms['a%d_%d' % (i, r)])*syms['a%d_%d' % (i, r)] for (i, r) in chain))
    chk('pair %s no other jets' % ((aa, bb),), leftover == 0, leftover)
    pairs[(aa, bb)] = chain
# ---------------------------------------------------------------- (3) classification per box
def amin(M0): return 1 / (1 + M0 * M0) ** 2
BOX = dict(core=(F(11, 100), F(13, 25), F(1, 20), F(1, 50), F(13, 25), 'core'),
           seg=(F(3, 20), F(13, 25), F(2, 25), F(161, 1000), F(61, 100), 'seg'),
           O=(F(1, 2), F(1), F(81, 500), F(331, 500), F(583, 500), 'O'))
def At_box(box):
    M0, M1v, U, z0, z1, fk = box
    s = {a[k]: sp.Rational(F1[(fk, 'a', k)].numerator, F1[(fk, 'a', k)].denominator) for k in range(5)}
    s.update({b[k]: sp.Rational(F1[(fk, 'b', k)].numerator, F1[(fk, 'b', k)].denominator) for k in range(5)})
    s[M1] = sp.Rational(M1v.numerator, M1v.denominator); s[Um] = sp.Rational(U.numerator, U.denominator)
    out = {}
    for key in EXP:
        out[key] = {}
        for mon, c in EXP[key].items():
            X = tuple([2]*mon[0] + [3]*mon[1] + [4]*mon[2])
            v = sp.Rational(c.subs(s)); out[key][X] = F(int(v.p), int(v.q))
    return out
def level(box):
    At_ = At_box(box); M0, M1v, U, z0, z1, fk = box; am = amin(M0); n = 4
    YC = {k: F(0) for k in range(n + 1)}
    for (aa, bb), chain in pairs.items():
        if (aa, bb) == (n, n): continue
        g = sum((cs * At_[(i, r)].get((), F(0)) for (i, r), cs in chain.items()), F(0))
        if aa == bb: YC[aa] += g
        else: YC[aa] += g / 2; YC[bb] += g / 2
    sup = {0: z0, 1: z1}; used = F(0); L4 = {}; S33 = F(0); items = []
    for (aa, bb), chain in pairs.items():
        if (aa, bb) == (n, n): continue
        Wd = {}
        for (i, r), cs in chain.items():
            for X, v in At_[(i, r)].items():
                if X: Wd[X] = Wd.get(X, F(0)) + cs * v
        for X, w in Wd.items():
            lows = [x for x in (aa, bb) if x < 2]; R = sorted([x for x in (aa, bb) if x >= 2] + list(X)); Ml = F(1)
            for l in lows: Ml *= sup[l]
            if len(R) == 1: raise ValueError('linear')
            elif len(R) == 2: items.append(('P', R[0], R[1], w * Ml, (aa, bb, X)))
            elif len(R) == 3 and R.count(2) >= 2:
                rr = list(R); rr.remove(2); rr.remove(2); items.append(('L4', rr[0], w * Ml, (aa, bb, X)))
            elif len(R) == 3 and R.count(3) >= 2 and 2 in R: items.append(('S33', w * Ml, (aa, bb, X)))
            else: raise ValueError(('unhandled', (aa, bb), X, R))
    for it in items:
        if it[0] == 'P':
            x, y, wt = it[1], it[2], it[3]
            if x == y == n: used += wt
            elif y == n: d = F(1, 10) * am; YC[x] += wt ** 2 / (4 * d); used += d
            elif x == y: YC[x] += wt
            else: YC[x] += wt / 2; YC[y] += wt / 2
        elif it[0] == 'L4': L4[it[1]] = L4.get(it[1], F(0)) + it[2]
        else: S33 += it[1]
    return dict(YC=YC, used=used, L4=L4, S33=S33, amin=am, items=[(i[0],) + tuple(str(x) for x in i[1:]) for i in items], At=At_)
# ---- Lean formulas (PW2Base.lean): pair sums g.., jet items, Young d = amin/10
def lean_consts(box):
    At_ = At_box(box); M0, M1v, U, z0, z1, fk = box; d = amin(M0) / 10
    A = {k: v.get((), F(0)) for k, v in At_.items()}
    def g(pr): return sum((cs * A[(i, r)] for (i, r), cs in pairs[pr].items()), F(0))
    t = lambda k, X: At_[k].get(X, F(0))
    def wj(pr, X): return sum((cs * t((i, r), X) for (i, r), cs in pairs[pr].items()), F(0))
    w02_2 = wj((0, 2), (2,)); w03_2 = wj((0, 3), (2,)); w03_3 = wj((0, 3), (3,))
    w12_2 = wj((1, 2), (2,)); w12_3 = wj((1, 2), (3,))
    w13_2 = wj((1, 3), (2,)); w13_3 = wj((1, 3), (3,)); w13_4 = wj((1, 3), (4,)); w13_22 = wj((1, 3), (2, 2))
    w22_2 = wj((2, 2), (2,)); w23_2 = wj((2, 3), (2,)); w23_3 = wj((2, 3), (3,)); w33_2 = wj((3, 3), (2,))
    YC0 = g((0, 2)) / 2 + g((0, 3)) / 2
    YC1 = g((1, 2)) / 2 + g((1, 3)) / 2
    YC2 = (g((0, 2)) / 2 + g((1, 2)) / 2 + g((2, 2)) + g((2, 3)) / 2 + w02_2 * z0 + w12_2 * z1
           + (w03_2 * z0 + w12_3 * z1 + w13_2 * z1) / 2)
    YC3 = (g((0, 3)) / 2 + g((1, 3)) / 2 + g((2, 3)) / 2 + g((3, 3)) + (w03_2 * z0 + w12_3 * z1 + w13_2 * z1) / 2
           + w03_3 * z0 + w13_3 * z1 + (w13_4 * z1) ** 2 / (4 * d))
    return dict(YC=[YC0, YC1, YC2, YC3], U=d, W2=w22_2, W3=w23_2 + w13_22 * z1, Ws=w23_3 + w33_2,
                w=dict(w02_2=w02_2, w03_2=w03_2, w03_3=w03_3, w12_2=w12_2, w12_3=w12_3, w13_2=w13_2, w13_3=w13_3,
                       w13_4=w13_4, w13_22=w13_22, w22_2=w22_2, w23_2=w23_2, w23_3=w23_3, w33_2=w33_2))
# PW2W weights (Lean literal formulas)
PW2W = open(H + 'PW2W.lean').read()
def pw2w(nm, fk):
    m = re.search(r'^def %s : ℝ := (.+)$' % nm, PW2W, re.M); e = m.group(1)
    for k in range(4):
        e = e.replace('PW0.Fa%s %d' % (fk, k), '(%s)' % F1[({'C': 'core', 'S': 'seg', 'O': 'O'}[fk], 'a', k)])
        e = e.replace('PW0.Fb%s %d' % (fk, k), '(%s)' % F1[({'C': 'core', 'S': 'seg', 'O': 'O'}[fk], 'b', k)])
    return F(str(sp.Rational(sp.sympify(e.replace('e', 'E') if False else e))))
out = dict(boxes={}, pairs={str(k): {str(ir): str(c) for ir, c in v.items()} for k, v in pairs.items()})
for nm, box in BOX.items():
    ch = level(box); ln = lean_consts(box); fk = {'core': 'C', 'seg': 'S', 'O': 'O'}[nm]
    for k in range(4): chk('%s YC%d lean == chain' % (nm, k), ln['YC'][k] == ch['YC'][k], (float(ln['YC'][k]), float(ch['YC'][k])))
    chk('%s YC4 == 0' % nm, ch['YC'][4] == 0)
    chk('%s U lean == chain used' % nm, ln['U'] == ch['used'])
    chk('%s W2 == chain L4[2]' % nm, ln['W2'] == ch['L4'].get(2)); chk('%s W3 == chain L4[3]' % nm, ln['W3'] == ch['L4'].get(3))
    chk('%s Ws == chain S33' % nm, ln['Ws'] == ch['S33'])
    for wn, key in (('W2', 'W2'), ('W3', 'W3'), ('Ws', 'Ws')):
        v = pw2w(wn + fk, fk); chk('%s %s == PW2W.%s%s' % (nm, wn, wn, fk), ln[key] == v, (float(ln[key]), float(v)))
    out['boxes'][nm] = dict(YC=[str(x) for x in ln['YC']], YC_dec=['%.17g' % float(x) for x in ln['YC']],
                             U=str(ln['U']), U_dec='%.17g' % float(ln['U']), W2=str(ln['W2']), W3=str(ln['W3']), Ws=str(ln['Ws']),
                             w={k: str(v) for k, v in ln['w'].items()}, items=ch['items'])
# ---------------------------------------------------------------- (4) chain arb sanity
try:
    os.chdir(C + '/rigor')
    import weights_t2 as WT
    os.chdir(cwd)
    for nm, (M0, M1v, U, z0, z1, fk) in BOX.items():
        R = WT.Reg(nm, (M0.numerator, M0.denominator) if False else L.Q_(M0.numerator, M0.denominator),
                   L.Q_(M1v.numerator, M1v.denominator), L.Q_(U.numerator, U.denominator), L.Q_(z0.numerator, z0.denominator),
                   L.Q_(z1.numerator, z1.denominator))
        lv = R.level(T, 2)
        for k in range(4):
            c = float(lv['YC'][k].mid()); l = float(F(out['boxes'][nm]['YC'][k]))
            chk('%s YC%d vs chain arb (float, rel<=1e-8)' % (nm, k), abs(l - c) <= 1e-8 * abs(c) + 1e-15, (l, c))
        chk('%s U vs chain arb' % nm, abs(float(F(out['boxes'][nm]['U'])) - float(lv['used'].mid())) < 1e-12)
except Exception as e:
    chk('chain arb sanity ran', False, repr(e))
out['jets_expanded'] = {str(k): {str(m): str(c) for m, c in v.items()} for k, v in EXP.items()}
out['checks'] = CHK
bad = [k for k, v in CHK.items() if not v['ok']]
json.dump(out, open(W + 'out/b_consts.json', 'w'), indent=1)
for k, v in CHK.items():
    if not v['ok'] or 'YC' in k or 'PW2W' in k: print('%-55s %s %s' % (k, v['ok'], v['info'][:80]))
print('checks', len(CHK), 'FAILED:', bad)
# ---------------------------------------------------------------- (5) hand-typed PW2Base.lean weight formulas == generic
for nm, box in BOX.items():
    At_ = At_box(box); t = lambda k, X: At_[k].get(X, F(0))
    T02, T03b, T03c = t((0, 2), (2,)), t((0, 3), (2,)), t((0, 3), (3,)); T11 = t((1, 1), (2,))
    T12b, T12c = t((1, 2), (2,)), t((1, 2), (3,)); T13b, T13c, T13d, T13e = t((1, 3), (2,)), t((1, 3), (3,)), t((1, 3), (4,)), t((1, 3), (2, 2))
    T22 = t((2, 2), (2,)); T23b, T23c = t((2, 3), (2,)), t((2, 3), (3,))
    hand = dict(w02_2=2*T02, w03_2=20*T02 + 2*T03b, w03_3=2*T03c, w12_2=10*T11 + 2*T12b, w12_3=2*T12c,
                w13_2=6*T02 + 62*T11 + 20*T12b + 2*T13b, w13_3=20*T12c + 2*T13c, w13_4=2*T13d, w13_22=2*T13e,
                w22_2=4*T11 + 2*T22, w23_2=40*T11 + 6*T12b + 20*T22 + 2*T23b, w23_3=6*T12c + 2*T23c, w33_2=5*T11 + 4*T22)
    for k, v in hand.items():
        ok = v == F(out['boxes'][nm]['w'][k])
        print('hand', nm, k, ok)
        assert ok
