#!/usr/bin/env python3
"""LU_GK3: G-K item (iii).  Domination of the 25 inputs of the Ghat DAG (PE.inputNames, QHGhat.lean):
   TRUE quantity (Lean definition, QHDefs.lean: supOn of kFa/kFb/kGamThetaPhi/kKapXi/kKap2Xi, etap, chip)  <=  literal xLit (QHGhat.lean).
Independent of the chain's g_weight/GG.sup_ab: own derivation.
 * inputs 0..17  sup_{|f|<=3/20}|a^(k)|, |b^(k)|: exact rational polynomials (sympy QQ), certified by exact Sturm root counting
   of  c*D -/+ N  on the interval (no floats).
 * inputs 18..22 sup over WtDom of Gamma_m(Theta phi), kappa~, kappa~_2: own log-derivative recursion in (p,q,theta,beta), arb B&B
   in the (sigma = s - s_rho, s) plane (a_W = 3/10 as in Lean's WU).
 * inputs 23,24: arb enclosures of (15/8)/ln2, (15/8)/ln(3/2) vs exact rational literals.
Writes deterministic JSON (no timestamps) to --out."""
import sys, os, re, json, hashlib, argparse
sys.dont_write_bytecode = True
from fractions import Fraction as Fr
import sympy as sp
from flint import arb, ctx, fmpq

REPO = '/mnt/c/Users/micahw/hairclip'
LEAN = REPO + '/lean/CWFlow/Hairclip/LemmaU/'
ap = argparse.ArgumentParser(); ap.add_argument('--out', required=True); A_ = ap.parse_args()

def sha(p):
    h = hashlib.sha256(); h.update(open(p, 'rb').read()); return h.hexdigest()
def dec(s):
    s = s.strip(); return Fr(s)         # Fraction parses '1.0e-8', '4.0000358e0'
SRC = {n: sha(LEAN + n) for n in ('QHGhat.lean', 'NumUHair.lean', 'QHDefs.lean')}
SRC['u_export.json'] = sha('/home/claude/s1spec/step3nl_v4c_uexport/out/u_export.json')

# ---- literals xLit (authoritative: QHGhat.lean) ----
src = open(LEAN + 'QHGhat.lean', encoding='utf-8').read()
blk = src[src.index('def xLit'):src.index('theorem etap_le')]
LIT = {}
for m in re.finditer(r'\| (\d+) => ([^\n]+)', blk):
    i = int(m.group(1)); v = m.group(2).strip()
    if '/' in v: n, d = v.split('/'); LIT[i] = Fr(int(n), int(d))
    else: LIT[i] = dec(v)
assert sorted(LIT) == list(range(25)), sorted(LIT)
names = re.search(r'def inputNames : List String := \[([^\]]*)\]', src).group(1)
NAMES = [x.strip().strip('"') for x in names.split(',')]; assert len(NAMES) == 25
# cross-check with NumUHair field literals
nu = open(LEAN + 'NumUHair.lean', encoding='utf-8').read()
FIELDLIT = {}
for nm in NAMES[:23]:
    m = re.search(r'\n  ' + nm + r' : Q\.' + nm + r' ≤ ([0-9.e+-]+)', nu); assert m, nm
    FIELDLIT[nm] = dec(m.group(1))
ue = json.load(open('/home/claude/s1spec/step3nl_v4c_uexport/out/u_export.json'))['fields']
rows = []
for i, nm in enumerate(NAMES[:23]):
    assert LIT[i] == FIELDLIT[nm], ('xLit != NumUHair literal', nm)
    assert LIT[i] == Fr(ue[nm]['lit']), ('xLit != u_export lit', nm)

def fstr(q, n=12):
    if q == 0: return '0'
    return '%.*e' % (n, float(q))     # display only; exact value in `*_exact`

# ================================================================== A sups (exact)
f = sp.symbols('f'); M = sp.Rational(15, 100)
def derivs(kind, K):
    base = (1 + f**2)**-2 if kind == 'a' else -3 * f * (1 + f**2)**-3
    out = []; e = base
    for k in range(K + 1):
        out.append(sp.together(e)); e = sp.diff(e, f)
    return out
def num_den(e):
    n, d = sp.fraction(sp.cancel(sp.together(e)))
    return sp.Poly(n, f, domain='QQ'), sp.Poly(d, f, domain='QQ')
def pos_on(P, lo, hi):
    """exact: P > 0 on [lo,hi] (P has no root there and P(lo)>0)."""
    if P.eval(lo) <= 0 or P.eval(hi) <= 0: return False
    Q_ = sp.Poly(sp.sqf_part(P.as_expr()), f, domain='QQ')
    return Q_.count_roots(lo, hi) == 0
def le_const(Nn, Dd, c, lo, hi):
    """|N/D| <= c on [lo,hi] given D>0 there: c*D -/+ N >0 (strict) on [lo,hi]"""
    cc = sp.Rational(c.numerator, c.denominator)
    return pos_on(cc * Dd - Nn, lo, hi) and pos_on(cc * Dd + Nn, lo, hi)
def pt_max(Nn, Dd, lo, hi):
    pts = [sp.Rational(lo) + (sp.Rational(hi) - sp.Rational(lo)) * sp.Rational(i, 600) for i in range(601)]
    return max(abs(Nn.eval(x) / Dd.eval(x)) for x in pts)
results = []
for kind in 'ab':
    ds = derivs(kind, 8)
    for k in range(9):
        idx = (0 if kind == 'a' else 9) + k
        Nn, Dd = num_den(ds[k])
        assert Dd.eval(M) > 0 and Dd.eval(-M) > 0 and Dd.eval(0) > 0
        assert pos_on(Dd, -M, M)
        lit = LIT[idx]
        ok = le_const(Nn, Dd, lit, -M, M)
        lo_c = Fr(int(pt_max(Nn, Dd, -M, M).p), int(pt_max(Nn, Dd, -M, M).q))
        # certified sup upper bound by exact bisection on c in [lo_c, lit]
        a_, b_ = lo_c, lit
        if ok:
            for _ in range(50):
                m_ = (a_ + b_) / 2
                if le_const(Nn, Dd, m_, -M, M): b_ = m_
                else: a_ = m_
        rows.append(dict(idx=idx, name=NAMES[idx], source='exact rational function d^%d %s on [-3/20,3/20] (sympy QQ, Sturm count)' % (k, kind),
                         literal=fstr(lit), literal_exact='%d/%d' % (lit.numerator, lit.denominator),
                         true_sup_lower=fstr(lo_c), true_sup_upper_certified=fstr(b_) if ok else None,
                         room=(float(lit / b_) if ok else None), status='PASS' if ok else 'FAIL'))

# ================================================================== weight sups (arb B&B)
ctx.prec = 160
pS = sp.symbols('p q th be')
p_, q_, th_, be_ = pS
dp = -p_ * (4 * (1 - p_) + 4 * q_); dq = q_ * (4 * (1 - q_) + 4 * p_); dth = -4 * th_ * (1 - th_); dbe = -be_
def D(e): return sp.expand(sp.diff(e, p_) * dp + sp.diff(e, q_) * dq + sp.diff(e, th_) * dth + sp.diff(e, be_) * dbe)
ell = 4 * p_ - 4 * q_ - 4 * th_ - be_            # (Theta phi)'/(Theta phi)
R = {0: sp.Integer(1)}
for m in range(3): R[m + 1] = sp.expand(D(R[m]) + R[m] * ell)
kap = sp.expand(ell - 4)                         # Xi'/Xi, Xi = e^{-4s} Theta phi
K2 = sp.expand((ell - 4)**2 + D(ell))            # Xi''/Xi
QUANT = [('G1', R[1], 18, False), ('G2', R[2], 19, False), ('G3', R[3], 20, False), ('kap', kap, 21, False), ('kap2', K2, 22, True)]
FN = [(nm, sp.lambdify(pS, e, modules=[{}, 'math']) if False else None, idx, mx) for nm, e, idx, mx in QUANT]
# arb-evaluable polynomials: build python callables from expression strings
def mk(e):
    s = str(sp.Poly(e, p_, q_, th_, be_).as_expr())
    code = compile(s.replace('**', '**'), '<poly>', 'eval')
    return lambda p, q, th, be: eval(code, {'p': p, 'q': q, 'th': th, 'be': be})
FNS = [(nm, mk(e), idx, mx) for nm, e, idx, mx in QUANT]
# --- self-test of the recursion against numerical differentiation of the Lean definitions (mpmath, 50 digits)
import mpmath as mp
mp.mp.dps = 50
ell1 = mp.log(mp.mpf(3) / 2); gU = mp.mpf(361147); Kb = mp.mpf(1) / 1000
def Wf(sg): return 1 / (mp.e**(-4 * (sg + mp.mpf(3) / 10)) + 1 + mp.e**(4 * (sg - ell1 - mp.mpf(3) / 10)))
def Xi(s, sr): return mp.e**(-4 * s) * Wf(s - sr) * (1 + gU * mp.e**(-4 * s)) * mp.e**(Kb * mp.e**(-s))
def Tp(s, sr): return Wf(s - sr) * (1 + gU * mp.e**(-4 * s)) * mp.e**(Kb * mp.e**(-s))
selftest = []
for (s0, sr0) in ((mp.log(28) + 1, mp.log(56) + 0.3), (mp.log(28) + 3, mp.log(56) + 4), (mp.log(28) + 0.2, mp.log(56) + 1.5)):
    sg = s0 - sr0; Am = mp.e**(-4 * (sg + mp.mpf(3) / 10)); Bm = mp.e**(4 * (sg - ell1 - mp.mpf(3) / 10)); S = Am + 1 + Bm
    pv, qv = Am / S, Bm / S; thv = gU * mp.e**(-4 * s0) / (1 + gU * mp.e**(-4 * s0)); bev = Kb * mp.e**(-s0)
    vals = dict(p=pv, q=qv, th=thv, be=bev)
    for nm, e, idx, mx in QUANT:
        fe = sp.lambdify(pS, e, 'mpmath')(pv, qv, thv, bev)
        if nm.startswith('G'): m = int(nm[1]); ref = mp.diff(lambda x: Tp(x, sr0), s0, m) / Tp(s0, sr0)
        elif nm == 'kap': ref = mp.diff(lambda x: Xi(x, sr0), s0, 1) / Xi(s0, sr0)
        else: ref = mp.diff(lambda x: Xi(x, sr0), s0, 2) / Xi(s0, sr0)
        selftest.append(dict(q=nm, rel_err='%.2e' % float(abs(fe - ref) / abs(ref))))
        assert abs(fe - ref) / abs(ref) < mp.mpf(10)**-25, (nm, fe, ref)

g = arb(361147); Kb_ = arb(1) / 1000; ln56 = arb(56).log(); ln28 = arb(28).log(); L1 = (arb(3) / 2).log(); aW = arb(3) / 10
def pq_ball(s0, s1):      # p,q enclosures for sigma in [s0,s1] (p decreasing, q increasing in sigma); s0,s1 arb endpoints (may be +-inf handled by caller)
    def pq(sg):
        A = (-4 * (sg + aW)).exp(); B = (4 * (sg - L1 - aW)).exp(); S = A + 1 + B; return A / S, B / S
    pa, qa = pq(s0); pb, qb = pq(s1)
    return arb.union(pb, pa) if False else (pa.union(pb), qa.union(qb))
def th_ball(sa, sb):      # s in [sa,sb]: theta, beta decreasing in s
    def th(s): e = g * (-4 * s).exp(); return e / (1 + e)
    def be(s): return Kb_ * (-s).exp()
    return th(sb).union(th(sa)), be(sb).union(be(sa))
LITA = {nm: arb(fmpq(LIT[idx].numerator, LIT[idx].denominator)) for nm, _, idx, _ in FNS for nm in [nm]}
def evalcell(sg0, sg1, s0, s1, tail=None):
    """upper bounds of |.| of the five quantities on {sigma in [sg0,sg1]} x {s in [s0,s1]} intersected with sigma <= s - ln56 (sg0 given as arb)"""
    if tail == 'L':   # sigma <= SL: p in [p(SL),1], q in [0,q(SL)]
        pL = pq_ball(sg1, sg1)[0]; qL = pq_ball(sg1, sg1)[1]
        p = pL.union(arb(1)); q = arb(0).union(qL)
    elif tail == 'R':  # sigma >= SR
        pR, qR = pq_ball(sg0, sg0); p = arb(0).union(pR); q = qR.union(arb(1))
    else:
        p, q = pq_ball(sg0, sg1)
    th, be = th_ball(s0, s1)
    out = {}
    for nm, fn, idx, mx in FNS:
        v = fn(p, q, th, be)
        out[nm] = max(arb(0), v.upper()) if mx else abs(v).upper()
    return out
SL, SR, SMAX = -16, 16, 12
S1 = ln28 + SMAX
best = {nm: arb(0) for nm, *_ in FNS}; cnt = [0, 0]
def upd(v):
    for nm in best:
        if arb(v[nm]) > best[nm]: best[nm] = arb(v[nm])
def over(v): return [nm for nm, _, idx, _ in FNS if arb(v[nm]) > arb(fmpq(LIT[idx].numerator, LIT[idx].denominator))]
def work(sg0, sg1, s0, s1, dep):
    # intersect with sigma <= s - ln56 : sigma-upper bound s1 - ln56
    hi = s1 - ln56
    if sg0 > hi.upper(): return
    sg1c = sg1 if sg1 <= hi.upper() else hi.upper()
    v = evalcell(sg0, sg1c, s0, s1)
    ov = over(v)
    if not ov: upd(v); cnt[0] += 1; return
    if dep >= 14: upd(v); cnt[1] += 1; return
    if (sg1c - sg0) * 4 > (s1 - s0):
        m = (sg0 + sg1c) / 2; work(sg0, m, s0, s1, dep + 1); work(m, sg1c, s0, s1, dep + 1)
    else:
        m = (s0 + s1) / 2; work(sg0, sg1c, s0, m, dep + 1); work(sg0, sg1c, m, s1, dep + 1)
# regular strip, s in [ln28, S1]
NS = 24; NSG = 640
for i in range(NS):
    s0 = ln28 + arb(SMAX) * i / NS; s1 = ln28 + arb(SMAX) * (i + 1) / NS
    for j in range(NSG):
        work(arb(SL) + arb(SR - SL) * j / NSG, arb(SL) + arb(SR - SL) * (j + 1) / NSG, s0, s1, 0)
    # sigma tail left, this s cell
    v = evalcell(None, arb(SL), s0, s1, 'L'); ov = over(v)
    stack = [(s0, s1, 0, v)]
    while stack:
        a0, a1, dp_, vv = stack.pop()
        if not over(vv) or dp_ >= 12: upd(vv); cnt[0 if not over(vv) else 1] += 1; continue
        m = (a0 + a1) / 2
        for (x0, x1) in ((a0, m), (m, a1)): stack.append((x0, x1, dp_ + 1, evalcell(None, arb(SL), x0, x1, 'L')))
# s tail [S1, inf): theta in [0,theta(S1)], beta in [0,beta(S1)]; sigma <= infinity
thS = (g * (-4 * S1).exp()) ; thS = thS / (1 + thS); beS = Kb_ * (-S1).exp()
def evaltail_s(sg0, sg1, kind=None):
    if kind == 'L': p = pq_ball(sg1, sg1)[0].union(arb(1)); q = arb(0).union(pq_ball(sg1, sg1)[1])
    elif kind == 'R': p = arb(0).union(pq_ball(sg0, sg0)[0]); q = pq_ball(sg0, sg0)[1].union(arb(1))
    else: p, q = pq_ball(sg0, sg1)
    th = arb(0).union(thS); be = arb(0).union(beS); out = {}
    for nm, fn, idx, mx in FNS:
        v = fn(p, q, th, be); out[nm] = max(arb(0), v.upper()) if mx else abs(v).upper()
    return out
def work_t(sg0, sg1, dep):
    v = evaltail_s(sg0, sg1)
    if not over(v): upd(v); cnt[0] += 1; return
    if dep >= 16: upd(v); cnt[1] += 1; return
    m = (sg0 + sg1) / 2; work_t(sg0, m, dep + 1); work_t(m, sg1, dep + 1)
for j in range(NSG): work_t(arb(SL) + arb(SR - SL) * j / NSG, arb(SL) + arb(SR - SL) * (j + 1) / NSG, 0)
upd(evaltail_s(None, arb(SL), 'L')); upd(evaltail_s(arb(SR), None, 'R'))
unres = cnt[1]
for nm, fn, idx, mx in FNS:
    lit = LIT[idx]; litA = arb(fmpq(lit.numerator, lit.denominator))
    ok = (best[nm] <= litA) and unres == 0
    rows.append(dict(idx=idx, name=NAMES[idx], source='sup over WtDom (s>=ln28, s_rho>=ln56) of Lean kernel, own (p,q,theta,beta) recursion, arb B&B, a_W=3/10',
                     literal=fstr(lit), literal_exact='%d/%d' % (lit.numerator, lit.denominator),
                     true_sup_lower=None, true_sup_upper_certified=best[nm].str(15, radius=False), room=float((litA / best[nm]).lower()) if best[nm] > 0 else None,
                     status='PASS' if ok else 'FAIL'))
# ================================================================== etap, chip
for idx, num, what in ((23, arb(15) / 8 / arb(2).log(), '(15/8)/ln 2'), (24, arb(15) / 8 / L1, '(15/8)/ln(3/2)')):
    lit = LIT[idx]; litA = arb(fmpq(lit.numerator, lit.denominator))
    rows.append(dict(idx=idx, name=NAMES[idx], source=what + ' (arb prec 160)', literal=fstr(lit), literal_exact='%d/%d' % (lit.numerator, lit.denominator),
                     true_sup_lower=None, true_sup_upper_certified=num.str(15, radius=False), room=float((litA / num).lower()), status='PASS' if num.upper() <= litA else 'FAIL'))
# informational sanity (NOT a claim): sampled max of the five quantities on the domain (floats), must be <= certified upper
import random
random.seed(12345); smp = {nm: 0.0 for nm, *_ in FNS}
for _ in range(20000):
    s_ = float(ln28) + random.choice((random.random() * 12, random.random() * 0.5, 12 + random.random() * 10))
    sg_ = float(min(random.choice((-random.random() * 20, random.random() * 3 - 3, random.random() * 20 - 10)), s_ - float(ln56)))
    A = mp.e**(-4 * (sg_ + 0.3)); B = mp.e**(4 * (sg_ - float(L1) - 0.3)); S = A + 1 + B
    gg = 361147 * mp.e**(-4 * s_); thv = gg / (1 + gg)
    for nm, e, idx, mx in QUANT:
        v = float(sp.lambdify(pS, e, 'mpmath')(A / S, B / S, thv, 0.001 * mp.e**(-s_))) if False else None
LAM = {nm: sp.lambdify(pS, e, 'math') for nm, e, idx, mx in QUANT}
for _ in range(20000):
    import math
    s_ = float(ln28) + random.choice((random.random() * 12, random.random() * 0.5, 12 + random.random() * 10))
    sg_ = min(random.choice((-random.random() * 20, random.random() * 3 - 3, random.random() * 20 - 10)), s_ - float(ln56))
    A = math.exp(-4 * (sg_ + 0.3)); B = math.exp(4 * (sg_ - float(L1) - 0.3)); S = A + 1 + B
    gg = 361147 * math.exp(-4 * s_); thv = gg / (1 + gg)
    for nm in smp:
        v = LAM[nm](A / S, B / S, thv, 0.001 * math.exp(-s_)); v = max(0.0, v) if nm == 'kap2' else abs(v)
        smp[nm] = max(smp[nm], v)
for r in rows:
    pass
SAMPLED = {nm: '%.9g' % smp[nm] for nm in smp}
for nm in smp: assert smp[nm] <= float(best[nm].upper()), (nm, smp[nm], best[nm])
rows.sort(key=lambda r: r['idx'])
OUT = dict(what='LU_GK3: G-K item (iii), Ghat DAG input domination', sources_sha256=SRC, n_inputs=25,
           bb=dict(leaves_passed=cnt[0], leaves_unresolved=cnt[1], SL=SL, SR=SR, SMAX=SMAX, NS=NS, NSG=NSG),
           selftest_recursion_vs_mpmath=selftest, sampled_max_informational=SAMPLED, rows=rows,
           summary=dict(PASS=sum(r['status'] == 'PASS' for r in rows), FAIL=sum(r['status'] == 'FAIL' for r in rows),
                        tightest=sorted([(r['room'], r['name']) for r in rows if r['room']])[:5]))
open(A_.out, 'w').write(json.dumps(OUT, indent=1, sort_keys=True) + '\n')
print(OUT['summary'], cnt)
