"""SDDEF fidelity check: the Lean psi3C / h2C (SDDef/{Basis,Data,Pieces,Spline,Def}.lean) equal the verifier's
c4fun.PSI / c4fun.H2.

1. Lean literals (Data.lean, Basis.lean) == the verifier's exact doubles / sympy Hermite basis (exact Fractions).
2. An independent evaluation of the Lean *definitions* (exact rational raw pieces via sympy, Hl/Hr from exact
   derivatives and mpmath extension derivatives at 60 digits, degree-9 corrections) lies inside the verifier's arb
   enclosures of jets 0..4 (c4fun.C4.piece_jets / ext_jets) at sample points of every piece and of the far field.
Reads /home/claude/s1spec (read only; imports c4fun, which imports psi3fun/h2fun).
usage: python3 -I check_sddef.py <repo_lean_dir>
"""
import sys, re, json
from fractions import Fraction
import sympy as sp
import mpmath as mp

sys.path.insert(0, '/home/claude/s1spec/step3nl_v4c/agent_int/v3')
import c4fun as C4F
from flint import arb

lean = sys.argv[1]
mp.mp.dps = 130
fails = 0
def bad(msg):
    global fails; fails += 1; print('FAIL', msg)

# ---------- 1. literals
data = open(lean + '/CWFlow/Hairclip/SDDef/Data.lean').read()
def parse_lit(t):
    t = t.strip()
    m = re.fullmatch(r'\((-?\d+) / (\d+) : ℝ\)', t)
    if m: return Fraction(int(m.group(1)), int(m.group(2)))
    m = re.fullmatch(r'\((-?\d+) : ℝ\)', t)
    if m: return Fraction(int(m.group(1)))
    raise ValueError(t)
def lean_def(name):
    m = re.search(r'^def %s : ℝ := (.*)$' % name, data, re.M); return parse_lit(m.group(1))
def lean_table(name):
    m = re.search(r'def %s : List \(List ℝ\) := \[\n(.*?)\]\n\n' % name, data, re.S)
    rows = re.findall(r'\[([^\[\]]*)\]', m.group(1))
    return [[parse_lit(x) for x in re.findall(r'\([^()]*\)', r)] for r in rows]
sys.path.insert(0, '/home/claude/s1spec/step3')
import gen_hs3
LT = Fraction(gen_hs3.LAMT)
if lean_def('slowLAMT') != LT: bad('LAMT')
mods = {'psi': (C4F.F3, C4F.PSI, 1), 'h2': (C4F.H3, C4F.H2, 2)}
JS = {'psi': json.load(open('/home/claude/s1spec/step3nl/psi3md2_14.json')),
      'h2': json.load(open('/home/claude/s1spec/step3nl/h2md_14.json'))}
for nm in mods:
    J = JS[nm]; tab = lean_table(nm + 'CoefL')
    if len(tab) != 20: bad(nm + ' rows')
    for e, p in enumerate(J['pieces']):
        if [Fraction(float(c)) for c in p['coef']] != tab[e]: bad('%s coef row %d' % (nm, e))
    for fld, ln in (('stip', 'STIP'), ('X', 'XC'), ('c_poly', 'C1'), ('c_dec', 'C2')):
        if lean_def(nm + ln) != Fraction(float(J[fld])): bad(nm + ln)
    M = mods[nm][0]
    # the module's own arb values contain the Lean values
    for a, f in ((M.STIP, lean_def(nm + 'STIP')), (M.XC, lean_def(nm + 'XC')), (M.C1, lean_def(nm + 'C1')), (M.C2, lean_def(nm + 'C2'))):
        if not a.contains(arb(f.numerator) / f.denominator): bad(nm + ' module const')
    lamlean = mods[nm][2] * LT
    if not M.LAM.contains(arb(lamlean.numerator) / lamlean.denominator): bad(nm + ' LAM')
basis = open(lean + '/CWFlow/Hairclip/SDDef/Basis.lean').read()
for side in ('L', 'R'):
    tab = {}
    blk = basis.split('def phi%s' % side)[1].split('| _, _ => 0')[0]
    for d, i, v in re.findall(r'\| (\d+), (\d+) => (\(?-?\d+(?: / \d+)?\)?)', blk):
        tab[(int(d), int(i))] = Fraction(v.strip('()').replace(' ', ''))
    for d in range(5):
        hb = C4F.HB[(side, d)]
        for i in range(10):
            if Fraction(int(hb[i].p), int(hb[i].q)) != tab.get((d, i), Fraction(0)): bad('basis %s %d %d' % (side, d, i))
print('literals checked')

# ---------- 2. independent evaluation of the Lean definitions
x = sp.symbols('x')
BR = [Fraction(v) for v in ['0', '1/2', '1', '3/2', '2', '5/2', '3', '7/2', '4', '5', '6', '7', '8', '10', '12', '14', '17', '20', '23', '26', '28']]
def AJ(A, j):
    v = mp.mpf(1)
    for jj in range(1, j + 1):
        v = v * (A - 4 * jj + 4) * (A - 4 * jj + 3) * (A - 4 * jj + 2) * (A - 4 * jj + 1) / jj
    return v
def mpq(f): return mp.mpf(f.numerator) / f.denominator
for nm in mods:
    M, CF, lamf = mods[nm]
    tab = lean_table(nm + 'CoefL')
    STIP, XC, C1, C2 = (mpq(lean_def(nm + s)) for s in ('STIP', 'XC', 'C1', 'C2'))
    LAM = mpq(lamf * LT); A = 1 - 4 * LAM
    def extF(t):
        s = t + STIP
        return C1 * sum(AJ(A, j) * s ** (A - 4 * j) for j in range(4)) + \
            C2 * mp.exp(-3 * (s / 4) ** (mp.mpf(4) / 3) + 3 * ((XC + STIP) / 4) ** (mp.mpf(4) / 3))
    # raw pieces as exact rational polynomials (Lean chebPiece)
    P = []
    for e in range(20):
        a, b = sp.Rational(BR[e].numerator, BR[e].denominator), sp.Rational(BR[e + 1].numerator, BR[e + 1].denominator)
        y = 1 + (sp.Rational(-2) / (b - a)) * (x - a)
        T = [sp.Integer(1), y]
        for n in range(2, 15): T.append(sp.expand(2 * y * T[-1] - T[-2]))
        P.append(sp.Poly(sp.expand(sum(sp.Rational(tab[e][k].numerator, tab[e][k].denominator) * T[k] for k in range(15))), x))
    def pj(e, xv, d):  # exact derivative at rational xv
        return P[e].diff((x, d)).eval(xv) if d else P[e].eval(xv)
    Hl = [[sp.Integer(0)] * 5 for _ in range(20)]; Hr = [[mp.mpf(0)] * 5 for _ in range(20)]
    Hl[0] = [0, -pj(0, 0, 1), 0, -pj(0, 0, 3), 0]
    for e in range(1, 20):
        bv = sp.Rational(BR[e].numerator, BR[e].denominator)
        Hl[e] = [pj(e - 1, bv, d) - pj(e, bv, d) for d in range(5)]
    Ed = [mp.diff(extF, mp.mpf(28), d) for d in range(5)]
    Hr[19] = [Ed[d] - mp.mpf(sp.Rational(pj(19, 28, d)).p) / sp.Rational(pj(19, 28, d)).q for d in range(5)]
    HB = C4F.HB
    def Qjets(e, xv):  # jets 0..4 of the Lean Q e at mp point xv
        a = mpq(BR[e]); L = mpq(BR[e + 1]) - a; h = (xv - a) / L
        out = []
        for k in range(5):
            v = mp.polyval([mpq(Fraction(int(c.p), int(c.q))) for c in P[e].diff((x, k)).all_coeffs()], xv) if k <= P[e].degree() else mp.mpf(0)
            for d in range(5):
                for side, H in (('L', Hl[e][d]), ('R', Hr[e][d])):
                    if side == 'L': Hd = mp.mpf(sp.Rational(H).p) / sp.Rational(H).q
                    else: Hd = H
                    if Hd == 0: continue
                    cf = HB[(side, d)]
                    dk = sum(mp.mpf(cf[i].p) / cf[i].q * mp.ff(i, k) * h ** (i - k) for i in range(k, 10))
                    v += Hd * L ** d * dk / L ** k
            out.append(v)
        return out
    worst = 0.0
    for e in range(20):
        a, b = BR[e], BR[e + 1]
        for t in (Fraction(1, 7), Fraction(1, 2), Fraction(6, 7), Fraction(0), Fraction(1)):
            xf = a + (b - a) * t
            lj = Qjets(e, mpq(xf))
            vj = CF.piece_jets(e, arb(xf.numerator) / xf.denominator, 5)
            for k in range(5):
                mid = mp.mpf(vj[k].mid().str(120, radius=False)); rad = mp.mpf(vj[k].rad().str(20, radius=False))
                if abs(lj[k] - mid) > rad + mp.mpf(10) ** -100: bad('%s piece %d x=%s k=%d diff %s rad %s' % (nm, e, xf, k, mp.nstr(lj[k] - mid, 5), mp.nstr(rad, 5)))
                worst = max(worst, float(abs(lj[k] - mid)))
    for xv in (28, 28.5, 31, 40, 61.25, 100):
        lj = [mp.diff(extF, mp.mpf(xv), k) for k in range(5)]
        vj = C4F.ext_jets(M, arb(xv), 5)
        for k in range(5):
            mid = mp.mpf(vj[k].mid().str(120, radius=False)); rad = mp.mpf(vj[k].rad().str(20, radius=False))
            if abs(lj[k] - mid) > rad + mp.mpf(10) ** -90: bad('%s ext x=%s k=%d' % (nm, xv, k))
    # the C^4 matching of the Lean object (Lean proves it; sanity) and u'(0) = u'''(0) = 0
    m = 0
    for e in range(19):
        l = Qjets(e, mpq(BR[e + 1])); r = Qjets(e + 1, mpq(BR[e + 1])); m = max(m, max(abs(u - v) for u, v in zip(l, r)))
    l = Qjets(19, mp.mpf(28)); m = max(m, max(abs(u - v) for u, v in zip(l, Ed)))
    j0 = Qjets(0, mp.mpf(0))
    print(nm, 'max |Lean - verifier mid| over sampled jets: %.3e; interface mismatch %s; u\'(0), u\'\'\'(0) = %s, %s'
          % (worst, mp.nstr(m, 3), mp.nstr(j0[1], 3), mp.nstr(j0[3], 3)))
print('FAILS', fails)
sys.exit(1 if fails else 0)
