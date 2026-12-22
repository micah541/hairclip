"""R_SDDEF independent re-derivation (reviewer's own code; does not reuse check_sddef.py).

Parses SDDef/Data.lean and SDDef/Basis.lean, rebuilds the Lean definition of psi3C / h2C with
 - exact Fraction Chebyshev -> monomial conversion (own recurrence, no sympy),
 - Hermite basis checked against its defining jet conditions directly (Fractions),
 - extension derivatives by mpmath.diff at 90 digits on the closed form,
and compares jets 0..4 with c4fun.PSI/H2 arb enclosures at random rational points of every piece, at all
breakpoints (both sides), and in the far field; also checks |x| reflection convention and literal equality
with the JSON doubles / gen_hs3.LAMT.
usage: python3 -I indep_check.py <repo_lean_dir>
"""
import sys
sys.dont_write_bytecode = True
import re, json, random
from fractions import Fraction as Fr
import mpmath as mp

sys.path.insert(0, '/home/claude/s1spec/step3nl_v4c/agent_int/v3')
sys.path.insert(0, '/home/claude/s1spec/step3')
import c4fun as C4F
import gen_hs3
from flint import arb, ctx

mp.mp.dps = 90
lean = sys.argv[1]
fails = []
def bad(m): fails.append(m); print('FAIL', m)

data = open(lean + '/CWFlow/Hairclip/SDDef/Data.lean').read()
basis = open(lean + '/CWFlow/Hairclip/SDDef/Basis.lean').read()
defs = open(lean + '/CWFlow/Hairclip/U1/Defs.lean').read()

def lit(t):
    t = t.strip().strip('()').replace(': ℝ', '').strip()
    return Fr(t.replace(' ', ''))
def ldef(n):
    return lit(re.search(r'^def %s : ℝ := (.*)$' % n, data, re.M).group(1))
def ltab(n):
    body = re.search(r'def %s : List \(List ℝ\) := \[(.*?)\]\n\n' % n, data, re.S).group(1)
    rows = re.findall(r'\[([^\[\]]*)\]', body)
    return [[lit(x) for x in re.findall(r'\(([^()]*)\)', r)] for r in rows]

# breakpoints from U1.slowBreaksPos (the Lean slowBr)
bl = re.search(r'def slowBreaksPos : List ℝ :=\s*\[([^\]]*)\]', defs).group(1)
BR = [Fr(s.strip()) for s in bl.split(',')]
assert len(BR) == 21

LAMT = ldef('slowLAMT')
if LAMT != Fr(gen_hs3.LAMT): bad('LAMT literal')
JS = {'psi': json.load(open('/home/claude/s1spec/step3nl/psi3md2_14.json')),
      'h2': json.load(open('/home/claude/s1spec/step3nl/h2md_14.json'))}
MOD = {'psi': (C4F.F3, C4F.PSI, 1), 'h2': (C4F.H3, C4F.H2, 2)}

# ---- Hermite basis from Basis.lean, checked by its jet conditions (degree 9, jets 0..4 at h = 0, 1)
phi = {}
for side in ('L', 'R'):
    blk = basis.split('def phi%s' % side)[1].split('| _, _ => 0')[0]
    t = {}
    for d, i, v in re.findall(r'\| (\d+), (\d+) => (\(?-?\d+(?: / \d+)?\)?)', blk):
        t[(int(d), int(i))] = Fr(v.strip('()').replace(' ', ''))
    for d in range(5):
        phi[(side, d)] = [t.get((d, i), Fr(0)) for i in range(10)]
def pder(c, k, h):  # k-th derivative of sum c_i h^i at h (Fraction)
    s = Fr(0)
    for i in range(k, len(c)):
        f = 1
        for j in range(k): f *= (i - j)
        s += c[i] * f * h ** (i - k)
    return s
for side in ('L', 'R'):
    for d in range(5):
        for k in range(5):
            v0 = pder(phi[(side, d)], k, Fr(0)); v1 = pder(phi[(side, d)], k, Fr(1))
            e0 = 1 if (side == 'L' and k == d) else 0; e1 = 1 if (side == 'R' and k == d) else 0
            if v0 != e0 or v1 != e1: bad('basis cond %s %d %d' % (side, d, k))
        hb = C4F.HB[(side, d)]
        if [Fr(int(q.p), int(q.q)) for q in hb] != phi[(side, d)]: bad('basis vs c4fun %s %d' % (side, d))

# ---- Chebyshev T_k as monomials (exact)
T = [[Fr(1)], [Fr(0), Fr(1)]]
for n in range(2, 15):
    a = [Fr(0)] + [2 * c for c in T[n - 1]]
    b = T[n - 2] + [Fr(0)] * (len(a) - len(T[n - 2]))
    T.append([p - q for p, q in zip(a, b)])
def raw_poly(coef, a, b):
    """monomial coefficients in h=(x-a) of sum c_k T_k(1 - 2 (x-a)/(b-a))"""
    sc = Fr(-2) / (b - a)
    # y = 1 + sc*h ; expand y^n
    out = [Fr(0)] * 15
    ypow = [Fr(1)]
    ypows = [ypow]
    for n in range(1, 15):
        nxt = [Fr(0)] * (len(ypow) + 1)
        for i, c in enumerate(ypow):
            nxt[i] += c; nxt[i + 1] += c * sc
        ypow = nxt; ypows.append(ypow)
    for k, ck in enumerate(coef):
        for n, tn in enumerate(T[k]):
            if tn == 0: continue
            for i, c in enumerate(ypows[n]):
                out[i] += ck * tn * c
    return out  # polynomial in h = x - a

def ext_mp(M, LAM, STIP, XC, C1, C2):
    A = 1 - 4 * mp.mpf(LAM.numerator) / LAM.denominator
    st = mp.mpf(STIP.numerator) / STIP.denominator; xc = mp.mpf(XC.numerator) / XC.denominator
    c1 = mp.mpf(C1.numerator) / C1.denominator; c2 = mp.mpf(C2.numerator) / C2.denominator
    AJ = [mp.mpf(1)]
    for j in range(1, 4):
        AJ.append(AJ[-1] * (A - 4 * j + 4) * (A - 4 * j + 3) * (A - 4 * j + 2) * (A - 4 * j + 1) / j)
    def f(x):
        s = x + st
        return c1 * sum(AJ[j] * s ** (A - 4 * j) for j in range(4)) + \
            c2 * mp.exp(-3 * (s / 4) ** (mp.mpf(4) / 3) + 3 * ((xc + st) / 4) ** (mp.mpf(4) / 3))
    return f

def mpf(q): return mp.mpf(q.numerator) / q.denominator
def arbq(q): return arb(q.numerator) / arb(q.denominator)

ctx.prec = 300
random.seed(20261221)
report = {}
for nm in ('psi', 'h2'):
    F, C, mult = MOD[nm]; J = JS[nm]
    tab = ltab(nm + 'CoefL')
    if len(tab) != 20 or any(len(r) != 15 for r in tab): bad(nm + ' shape')
    for e, p in enumerate(J['pieces']):
        if [Fr(float(c)) for c in p['coef']] != tab[e]: bad('%s coef %d' % (nm, e))
        if Fr(p['a']) != BR[e] or Fr(p['b']) != BR[e + 1]: bad('%s endpoints %d' % (nm, e))
    STIP, XC, C1, C2 = (ldef(nm + s) for s in ('STIP', 'XC', 'C1', 'C2'))
    for v, k in ((STIP, 'stip'), (XC, 'X'), (C1, 'c_poly'), (C2, 'c_dec')):
        if v != Fr(float(J[k])): bad(nm + ' const ' + k)
    LAM = mult * LAMT
    # does the verifier module use exactly these constants / LAM?
    for a, q in ((F.STIP, STIP), (F.XC, XC), (F.C1, C1), (F.C2, C2), (F.LAM, LAM)):
        if not (a.rad() == 0 and a.contains(arbq(q))): bad('%s module const not exact %s' % (nm, a))
    Efun = ext_mp(F, LAM, STIP, XC, C1, C2)
    raw = [raw_poly(tab[e], BR[e], BR[e + 1]) for e in range(20)]
    def rawjet(e, x, k): return pder(raw[e], k, x - BR[e])
    # Hl, Hr exactly as the Lean defs (Spline.lean Hl/Hr)
    Hl = [[Fr(0)] * 5 for _ in range(20)]; Hr = [[mp.mpf(0)] * 5 for _ in range(20)]
    for d in (1, 3): Hl[0][d] = -rawjet(0, BR[0], d)
    for e in range(1, 20):
        for d in range(5): Hl[e][d] = rawjet(e - 1, BR[e], d) - rawjet(e, BR[e], d)
    Ejet28 = [mp.diff(Efun, mp.mpf(28), d) for d in range(5)]
    for d in range(5): Hr[19][d] = Ejet28[d] - mpf(rawjet(19, BR[20], d))
    def corr_jet(e, x, k):
        L = BR[e + 1] - BR[e]; h = (x - BR[e]) / L
        v = mp.mpf(0)
        for d in range(5):
            v += mpf(Hl[e][d]) * mpf(L) ** d * mpf(pder(phi[('L', d)], k, h))
            v += Hr[e][d] * mpf(L) ** d * mpf(pder(phi[('R', d)], k, h))
        return v / mpf(L) ** k
    def lean_jet(e, x, k): return mpf(rawjet(e, x, k)) + corr_jet(e, x, k)
    worst_rel = 0.0; nout = 0; npts = 0
    for e in range(20):
        pts = [BR[e], BR[e + 1]] + [BR[e] + (BR[e + 1] - BR[e]) * Fr(random.randrange(1, 10 ** 6), 10 ** 6) for _ in range(6)]
        for x in pts:
            enc = C.piece_jets(e, arbq(x), 5)
            for k in range(5):
                v = lean_jet(e, x, k); npts += 1
                if not enc[k].contains(arb(mp.nstr(v, 80))):
                    # tolerate only if difference below the decimal rounding of the probe
                    diff = abs(v - mp.mpf(enc[k].mid().str(110, radius=False)))
                    if diff > mp.mpf(enc[k].rad().str(20, radius=False)) * 2 + mp.mpf('1e-70') * (1 + abs(v)):
                        nout += 1; bad('%s piece %d x=%s k=%d diff %s rad %s' % (nm, e, x, k, mp.nstr(diff, 5), enc[k].rad().str(5, radius=False)))
    # continuity of jets 0..4 at interior breakpoints and at 28 (Lean side) + u'(0)=u'''(0)=0
    jmp = mp.mpf(0)
    for e in range(19):
        for k in range(5): jmp = max(jmp, abs(lean_jet(e, BR[e + 1], k) - lean_jet(e + 1, BR[e + 1], k)))
    for k in range(5): jmp = max(jmp, abs(lean_jet(19, BR[20], k) - Ejet28[k]))
    d1 = lean_jet(0, Fr(0), 1); d3 = lean_jet(0, Fr(0), 3)
    # far field
    for xv in ('28', '28.5', '30', '31.25', '34.25', '40', '57', '60', '100'):
        X = arb(xv); enc = C4F.ext_jets(F, X, 5)
        for k in range(5):
            v = mp.diff(Efun, mp.mpf(xv), k)
            if not enc[k].contains(arb(mp.nstr(v, 80))): bad('%s ext x=%s k=%d lean %s enc %s' % (nm, xv, k, mp.nstr(v, 20), enc[k].str(20)))
    # C3 vs C4 difference (for finding on the certificate objects): sup over sample points of |psi3~ - psi3^| jets
    dmax = [0.0] * 5
    for e in range(20):
        P = F.PIECES[e]
        for t in range(1, 40):
            x = BR[e] + (BR[e + 1] - BR[e]) * Fr(t, 40)
            c3 = [a + b for a, b in zip(F.jet_poly(P, arbq(x), 5), F.Hcorr(P, arbq(x), 5))]
            for k in range(5):
                dmax[k] = max(dmax[k], abs(float(lean_jet(e, x, k)) - float(c3[k].mid())))
    report[nm] = dict(points=npts, jump=mp.nstr(jmp, 5), d1=mp.nstr(d1, 5), d3=mp.nstr(d3, 5),
                      c4_minus_c3_sampled_max=['%.2e' % v for v in dmax])
    print(nm, report[nm])
print('FAILS', len(fails))
