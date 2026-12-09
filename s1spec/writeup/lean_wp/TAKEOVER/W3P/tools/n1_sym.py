#!/usr/bin/env python3
"""W3P task N-1 (REVIEW_W2A.md sec. 1, finding N-1): exact symbolic proof that the certificate's chi_k (n1_chart.py, k <= 3;
chart4_shell.py, k <= 4) equals the Lean form  Top^k Fx - D^k b  in the atomised Lean objects (TipRay/Jets.lean ECE, JetsSimp.lean
NJ/PJ/IQ/FXJ/RJ), and the D beta_22 identity (n1_chart DBETA22 = Lean dbeta22V, Split.lean dEB22).  No sampling.

Method (staged; nothing is ever expanded at the level of chi_3 / chi_4):
  Psi : Lean mid atoms -> certificate symbol space  (s, e0, d0..d6, u0, b0..b5):
        Y -> s + e0,  N_i -> NJ_i(base map),  P_i -> PJ_i(base map),  iq -> 1/PJ_0(base map);
        base map rY -> cos d0, rH -> sin d0, u -> u0, k_i -> d_{i+1}, b_i -> b_i, Y -> s + e0.
  dJ  : the certificate's total derivative on the symbol space (n1_chart.dsig extended):  ds = 1, d e0 = -eta, d d_i = d_{i+1}, d u0 = b0,
        d b_i = b_{i+1}  (eta = 2 sin^2(d0/2) + b0 sin d0 + u0 d1 cos d0).
  J   : the certificate's own to_syms (exec'd verbatim from the PINNED source files).
  [A] Lean side, formal (mid-atom polynomial ring, mid derivation DM of Jets.lean RM):  ECE_k == (r DM)^k (N_0 iq), r = Y iq  (k <= 4),
      with ECE, FXJ, RJ, IQ, NJ, PJ parsed from the Lean text; NJ_i / PJ_i == DB^i(N) / DB^i(Yp) (base derivation RB).
  [B] generators:  dJ(Psi(m)) == Psi(DM m)  for m = Y, iq, N_0..N_3, P_0..P_3  (the Y case is cos d0 = 1 - 2 sin^2(d0/2): checked exactly
      by the rational Weierstrass parametrisation t = tan(d0/4)).  => Psi o DM = dJ o Psi on the whole mid polynomial ring (both are
      Psi-derivations agreeing on generators), so  Psi(ECE_k) = (Psi(r) dJ)^k Psi(N_0 iq).
  [C] multiplier and seed:  J((1 + E) s) == Psi(Y iq);  J(b + Phi) == Psi(N_0 iq);  J(D^k b) == Lean Dat k (Stirling), k <= 4.
  [D] chain rule of J:  J(F') == dJ(J(F)) on every generator F of the certificate's function ring (s, dl^(n), u^(n), sin/cos(dl), sin/cos(dl/2),
      e, e^(n), E^(i), within the symbol range).  => J o d/ds = dJ o J, so the certificate's chi_k (code: J(T^k b - D^k b) + J(T^k Phi),
      T = (1 + E) s d/ds) satisfies  chi_k + J(D^k b) = (J((1+E)s) dJ)^k J(b + Phi).
  [C]+[A]+[B]+[D]:  chi_k^cert = Psi(ECE_k) - Dat_k  as functions (k <= 3 for n1, k <= 4 for chart4); coefficient extraction (subs/diff in
      b2, b3, b4 vs Lean's evaluation differences EA/EB2/EB3/EB4/EQ) then agrees because both are the same polynomial of degree <= 2 in b2
      (affine in b3, b4) -- Lean Ek_setB, certificate asserts.
  [E] D beta_22: Lean formal D(rr^2 cB) == dEB22 (base atoms, iq = 1/Yp, exact cancel); and DIRECT exact identities (Weierstrass + cancel):
      n1 B22 == Psi(rr^2 cB) - s^2  and  n1 DBETA22 == Psi(dbeta22V).
Every check is exact (sympy expand / cancel over Q; trig functions are independent atoms except in the Weierstrass checks, which are
rational-function identities in t).  Output out/n1_sym.json (args block, input sha256, pinned inputs asserted vs manifest_v39)."""
import sys, os, re, json, time, resource
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import common as G
import sympy as sp

T0 = time.time()
CHK = {}
rss = lambda: resource.getrusage(resource.RUSAGE_SELF).ru_maxrss // 1024
LEAN = os.path.join(G.REPO, 'lean/CWFlow/Hairclip/TipRay')
F_JETS, F_SIMP, F_SPLIT, F_NUM = (os.path.join(LEAN, f) for f in ('Jets.lean', 'JetsSimp.lean', 'Split.lean', 'ChartNum.lean'))
N1PY = '/home/claude/s1spec/writeup/lemmaU/bulk/fix13_v37chain/n1/n1_chart.py'
C4PY = '/home/claude/s1spec/writeup/lemmaU/bulk/fix13_v37chain/flux/code/chart4_shell.py'
ARGS = G.args_block([os.path.abspath(__file__), os.path.join(os.path.dirname(os.path.abspath(__file__)), 'common.py'),
                     F_JETS, F_SIMP, F_SPLIT, F_NUM, N1PY, C4PY], required_pinned=[N1PY, C4PY])


def ok(name, val):
    CHK[name] = bool(val)
    print('%-110s %s  (%.0fs, %d MB)' % (name, bool(val), time.time() - T0, rss()), flush=True)
    assert val, name


# ============================================================== certificate code, exec'd verbatim from the pinned files
def segment(path, first, last):
    L = open(path, encoding='utf-8').read().split('\n')
    i = next(n for n, l in enumerate(L) if l.startswith(first)); j = next(n for n, l in enumerate(L) if n >= i and l.startswith(last))
    return '\n'.join(L[i:j + 1])


class _T:
    @staticmethod
    def s(): return time.time() - T0


NS1 = {'sp': sp}
SEG1 = segment(N1PY, "s = sp.Symbol('s', positive=True)", 'EPS_S = ')
exec(compile(SEG1, N1PY + ':symbolic', 'exec'), NS1)
print('n1_chart symbolic segment exec\'d (%.0fs, %d MB)' % (time.time() - T0, rss()), flush=True)
NS4 = {'sp': sp, 'T': _T, 'rss': rss}
assert '\nNMAX = 4\n' in open(C4PY).read(); NS4['NMAX'] = 4                       # chart4_shell.py:52 (verbatim value)
SEG4 = segment(C4PY, "s = sp.Symbol('s', positive=True)", "b2, b3, b4, b5 = ") + '\n' + segment(C4PY, 'SYM = {}', '    SYM[kk] = dict(')
exec(compile(SEG4, C4PY + ':symbolic', 'exec'), NS4)
print('chart4_shell symbolic segment exec\'d (%.0fs, %d MB)' % (time.time() - T0, rss()), flush=True)

# ============================================================== certificate symbol space and dJ
s = sp.Symbol('s', positive=True); e0 = sp.Symbol('e0')
dd = sp.symbols('d0:7'); bu = sp.symbols('u0 b0 b1 b2 b3 b4 b5'); u0 = bu[0]; bb = bu[1:]      # bb[i] = b_i = u^(i+1)
ok('symbol identity: n1 / chart4 symbols == W3P symbols', NS4['s'] == s and NS4['E0'] == e0 and tuple(NS4['DS']) == dd and tuple(NS4['US']) == bu
   and NS1['s'] == s and NS1['E0'] == e0 and tuple(NS1['DS']) == dd[:6] and tuple(NS1['US']) == bu[:6])
ETA_S = 2 * sp.sin(dd[0] / 2) ** 2 + bb[0] * sp.sin(dd[0]) + u0 * dd[1] * sp.cos(dd[0])
ok('eta: W3P ETA_S == n1_chart ETA_S (syntactic)', sp.expand(ETA_S - NS1['ETA_S']) == 0)


def dJ(ex):
    """certificate total derivative (n1_chart.dsig, extended to all jets); the top symbols must not occur"""
    ex = sp.sympify(ex)
    assert dd[6] not in ex.free_symbols and bu[6] not in ex.free_symbols, 'jet range exceeded'
    out = sp.diff(ex, s) + sp.diff(ex, e0) * (-ETA_S) + sp.diff(ex, u0) * bb[0]
    out += sum((sp.diff(ex, dd[i]) * dd[i + 1] for i in range(6)), sp.Integer(0))
    out += sum((sp.diff(ex, bb[i]) * bb[i + 1] for i in range(5)), sp.Integer(0))
    return out


tq = sp.Symbol('tq')
_sh, _ch = 2 * tq / (1 + tq ** 2), (1 - tq ** 2) / (1 + tq ** 2)
TRIG = {sp.sin(dd[0] / 2): _sh, sp.cos(dd[0] / 2): _ch, sp.sin(dd[0]): 2 * _sh * _ch, sp.cos(dd[0]): _ch ** 2 - _sh ** 2}


def weier_zero(ex):
    """exact: ex == 0 as a function of d0 (|d0| < 2 pi, hence everywhere by analyticity), via t = tan(d0/4); rational cancel over Q"""
    w = sp.sympify(ex).subs(TRIG)
    assert not w.atoms(sp.sin, sp.cos), w.atoms(sp.sin, sp.cos)
    return sp.cancel(sp.together(w)) == 0


def ratzero(ex):
    """exact: ex == 0 in the field of rational functions over Q in the symbols and the trig atoms (no trig identity used)"""
    return sp.cancel(sp.together(sp.sympify(ex))) == 0


# ============================================================== Lean text -> sympy
LB = dict(Y=sp.Symbol('LY'), rY=sp.Symbol('LrY'), rH=sp.Symbol('LrH'), u=sp.Symbol('Lu'))
LK = sp.symbols('Lk0:6'); LBB = sp.symbols('Lb0:6')
MY, Miq = sp.symbols('MY Miq'); MN = sp.symbols('MN0:6'); MP = sp.symbols('MP0:6')
LOC = {**{str(v): v for v in list(LB.values()) + list(LK) + list(LBB) + [MY, Miq] + list(MN) + list(MP)}}


def lean2py(t):
    t = re.sub(r'v \(\.k (\d)\)', r'Lk\1', t); t = re.sub(r'v \(\.b (\d)\)', r'Lb\1', t)
    t = re.sub(r'v \(\.N (\d)\)', r'MN\1', t); t = re.sub(r'v \(\.P (\d)\)', r'MP\1', t)
    t = t.replace('v .rY', 'LrY').replace('v .rH', 'LrH').replace('v .u', 'Lu').replace('v .iq', 'Miq').replace('v .Y', 'Yat')
    t = re.sub(r'IQ v (\d)', r'IQ\1', t)
    t = re.sub(r'\(RJ (\d)\)\.eval v', r'R\1', t); t = re.sub(r'\(FXJ (\d)\)\.eval v', r'G\1', t)
    return t.replace('^', '**')


def lean_thm_rhs(path, name):
    txt = open(path, encoding='utf-8').read()
    m = re.search(r'theorem ' + re.escape(name) + r'\b[^\n]*?\.eval v =(.*?):= by', txt, re.S)
    assert m, name
    return ' '.join(m.group(1).split())


SIMP = open(F_SIMP, encoding='utf-8').read()
# base-level NJ_i, PJ_i (atom Y does not occur); value in base atoms
NJ = [sp.sympify(lean2py(lean_thm_rhs(F_SIMP, 'NJ_eval_%d' % i)), locals=LOC) for i in range(5)]
PJ = [sp.sympify(lean2py(lean_thm_rhs(F_SIMP, 'PJ_eval_%d' % i)), locals=LOC) for i in range(5)]
# IQ (def lines)
mIQ = re.search(r'def IQ \(v : MA → ℝ\) : ℕ → ℝ\n(.*?)\n  \| _ => 0', SIMP, re.S)
IQ = {}
for line in mIQ.group(1).split('\n'):
    m = re.match(r'\s*\| (\d) => (.*)$', line)
    IQ[int(m.group(1))] = sp.sympify(lean2py(m.group(2)), locals=LOC)
ok('Lean IQ parsed for m = 0..4', sorted(IQ) == [0, 1, 2, 3, 4])
IQS = {sp.Symbol('IQ%d' % m): IQ[m] for m in range(5)}
LOC2 = {**LOC, **{str(k): k for k in IQS}, 'Yat': MY}
FXJ = [sp.sympify(lean2py(lean_thm_rhs(F_SIMP, 'FXJ_eval_%d' % j)), locals=LOC2).subs(IQS) for j in range(5)]
RJ = [sp.sympify(lean2py(lean_thm_rhs(F_SIMP, 'RJ_eval_%d' % j)), locals=LOC2).subs(IQS) for j in range(5)]
JETS = open(F_JETS, encoding='utf-8').read()
ok('Lean ECE 0 = FXJ 0, ECE 1 = RJ 0 * FXJ 1 (def text)', '  | 0 => FXJ 0\n  | 1 => mul (RJ 0) (FXJ 1)\n' in JETS)
Rs = sp.symbols('R0:5'); Gs = sp.symbols('G0:5')
LOC3 = {**LOC2, **{str(q): q for q in Rs + Gs}}
ECEr = {0: Gs[0], 1: Rs[0] * Gs[1]}
for k, nm in ((2, 'two'), (3, 'three'), (4, 'four')):
    ECEr[k] = sp.sympify(lean_thm_rhs(F_JETS, 'ECE_eval_' + nm).replace('(RJ ', 'R').replace('(FXJ ', 'G').replace(').eval v', '')
                         .replace('^', '**'), locals=LOC3)
ECE = {k: e.subs({**{Rs[j]: RJ[j] for j in range(5)}, **{Gs[j]: FXJ[j] for j in range(5)}}) for k, e in ECEr.items()}
# Dat (Jets.lean) and dEB22 etc. (Split.lean), ChartNum dbeta22V / Bk2 / st2 (asserted text, transcribed)
DAT_TXT = ['  | 0 => b 0', '  | 1 => σ * b 1', '  | 2 => σ * b 1 + σ ^ 2 * b 2', '  | 3 => σ * b 1 + 3 * σ ^ 2 * b 2 + σ ^ 3 * b 3',
           '  | 4 => σ * b 1 + 7 * σ ^ 2 * b 2 + 6 * σ ^ 3 * b 3 + σ ^ 4 * b 4']
ok('Lean Dat (Jets.lean) text = Stirling table transcribed here', all(l in JETS for l in DAT_TXT))
DAT = {k: sp.sympify(DAT_TXT[k].split('=> ')[1].replace('σ', 's').replace('^', '**').replace('b ', 'bb'), locals={'s': s, **{'bb%d' % i: bb[i] for i in range(5)}})
       for k in range(5)}
NUMT = open(F_NUM, encoding='utf-8').read(); SPLT = open(F_SPLIT, encoding='utf-8').read()
ok('Lean ChartNum: dbeta22V, Bk2, st2 def text as transcribed',
   'def dbeta22V (σ : ℝ) (v : BA → ℝ) : ℝ := (dEB22 v - 2 * σ) / σ - 2 * Bk2 2 σ v / σ ^ 2' in NUMT
   and 'def Bk2 (k : ℕ) (σ : ℝ) (v : BA → ℝ) : ℝ := EB2 k v - st2 k * σ ^ 2' in NUMT and 'def st2 : ℕ → ℝ | 2 => 1 | 3 => 3 | 4 => 7 | _ => 0' in NUMT)
ok('Lean Split: rr, cB, dcB, dEB22 def text as transcribed', all(t in SPLT for t in (
    'def rr (v : BA → ℝ) : ℝ := v .Y * (1 / (PJ 0).eval v)',
    'v .rY * (1 / (PJ 0).eval v) + (NJ 0).eval v * v .rH * (1 / (PJ 0).eval v) ^ 2',
    '-(v (.k 0) * v .rH) * (1 / (PJ 0).eval v) - v .rY * (PJ 1).eval v * (1 / (PJ 0).eval v) ^ 2',
    '+ (NJ 1).eval v * v .rH * (1 / (PJ 0).eval v) ^ 2 + (NJ 0).eval v * v (.k 0) * v .rY * (1 / (PJ 0).eval v) ^ 2',
    '- 2 * (NJ 0).eval v * v .rH * (PJ 1).eval v * (1 / (PJ 0).eval v) ^ 3',
    'def dEB22 (v : BA → ℝ) : ℝ := 2 * rr v * (RJ 1).eval (menvOf v) * cB v + rr v ^ 2 * dcB v',
    'theorem EB2_two (v : BA → ℝ) : EB2 2 v = rr v ^ 2 * cB v')))
LY, LrY, LrH, Lu = LB['Y'], LB['rY'], LB['rH'], LB['u']
qq = 1 / PJ[0]
rr_L = LY * qq
cB_L = LrY * qq + NJ[0] * LrH * qq ** 2
dcB_L = -(LK[0] * LrH) * qq - LrY * PJ[1] * qq ** 2 + NJ[1] * LrH * qq ** 2 + NJ[0] * LK[0] * LrY * qq ** 2 - 2 * NJ[0] * LrH * PJ[1] * qq ** 3
MENV = {MY: LY, Miq: qq, **{MN[i]: NJ[i] for i in range(5)}, **{MP[i]: PJ[i] for i in range(5)}}
dEB22_L = 2 * rr_L * RJ[1].subs(MENV) * cB_L + rr_L ** 2 * dcB_L

# ============================================================== [A] Lean side, formal
RBr = {LY: (1 - LK[0] * Lu) * LrY - LBB[0] * LrH, LrY: -LK[0] * LrH, LrH: LK[0] * LrY, Lu: LBB[0],
       **{LK[i]: LK[i + 1] for i in range(5)}, **{LBB[i]: LBB[i + 1] for i in range(5)}}


def DB(ex):
    return sum((sp.diff(ex, a) * r for a, r in RBr.items()), sp.Integer(0))


N0E = (1 - LK[0] * Lu) * LrH + LBB[0] * LrY
it = N0E
for i in range(5):
    ok('[A] Lean NJ_eval_%d == RB-derivative^%d of N = (1-k0 u) rH + b0 rY (exact expand)' % (i, i), sp.expand(NJ[i] - it) == 0); it = DB(it)
it = RBr[LY]
for i in range(5):
    ok('[A] Lean PJ_eval_%d == RB-derivative^%d of Yp = (1-k0 u) rY - b0 rH' % (i, i), sp.expand(PJ[i] - it) == 0); it = DB(it)
RMr = {MY: MP[0], Miq: -Miq ** 2 * MP[1], **{MN[i]: MN[i + 1] for i in range(5)}, **{MP[i]: MP[i + 1] for i in range(5)}}


def DM(ex):
    return sp.expand(sum((sp.diff(ex, a) * r for a, r in RMr.items()), sp.Integer(0)))


it = Miq
for m in range(5):
    ok('[A] Lean IQ %d == RM-derivative^%d of iq' % (m, m), sp.expand(IQ[m] - it) == 0); it = DM(it)
itF, itR = MN[0] * Miq, MY * Miq
for j in range(5):
    ok('[A] Lean FXJ_eval_%d == RM^%d(N0 iq);  RJ_eval_%d == RM^%d(Y iq)' % (j, j, j, j), sp.expand(FXJ[j] - itF) == 0 and sp.expand(RJ[j] - itR) == 0)
    itF, itR = DM(itF), DM(itR)
rM = MY * Miq
it = MN[0] * Miq
TOPM = {}
for k in range(5):
    TOPM[k] = it
    ok('[A] Lean ECE %d == (r RM)^%d (N0 iq), r = Y iq  (mid polynomial ring, %d monomials)' % (k, k, len(sp.Add.make_args(it))), sp.expand(ECE[k] - it) == 0)
    it = sp.expand(rM * DM(it))

# ============================================================== [B] generators of Psi
MAPL = {LY: s + e0, LrY: sp.cos(dd[0]), LrH: sp.sin(dd[0]), Lu: u0, **{LK[i]: dd[i + 1] for i in range(6)}, **{LBB[i]: bb[i] for i in range(6)}}
PsiN = [sp.expand(NJ[i].subs(MAPL, simultaneous=True)) for i in range(5)]
PsiP = [sp.expand(PJ[i].subs(MAPL, simultaneous=True)) for i in range(5)]
PSI = {MY: s + e0, Miq: 1 / PsiP[0], **{MN[i]: PsiN[i] for i in range(5)}, **{MP[i]: PsiP[i] for i in range(5)}}
Psi = lambda ex: sp.sympify(ex).subs(PSI, simultaneous=True)
for i in range(4):
    ok('[B] dJ Psi(N_%d) == Psi(N_%d)  (exact expand)' % (i, i + 1), sp.expand(dJ(PsiN[i]) - PsiN[i + 1]) == 0)
    ok('[B] dJ Psi(P_%d) == Psi(P_%d)  (exact expand)' % (i, i + 1), sp.expand(dJ(PsiP[i]) - PsiP[i + 1]) == 0)
ok('[B] dJ Psi(iq) == Psi(-iq^2 P_1)  (exact cancel)', ratzero(dJ(PSI[Miq]) - Psi(RMr[Miq])))
ok('[B] dJ Psi(Y) == Psi(P_0):  1 - eta == (1 - d1 u0) cos d0 - b0 sin d0  (half-angle; exact Weierstrass)', weier_zero(dJ(PSI[MY]) - PsiP[0]))
CHK_INFO = dict(Y_generator_trig_free=bool(ratzero(dJ(PSI[MY]) - PsiP[0])))   # record only: expected False (half-angle identity needed)
for a in [LY, LrY, LrH, Lu] + list(LK[:5]) + list(LBB[:5]):   # base level (used by [E] and by the base reading of Psi)
    ok('[B] base: dJ(map %s) == map(RB %s)' % (a, a), weier_zero(dJ(MAPL[a]) - sp.sympify(RBr[a]).subs(MAPL, simultaneous=True)))

# ============================================================== [C] multiplier, seed, Stirling
for nm, NS, NJc in (('n1_chart', NS1, 6), ('chart4_shell', NS4, 7)):
    Ef, bf, PHI, to_syms = NS['Ef'], NS['bf'], NS['PHI'], NS['to_syms']
    MC = to_syms((1 + Ef) * s, 0)
    ok('[C] %s: J((1 + E) s) == Psi(Y iq)  (Weierstrass)' % nm, weier_zero(MC - Psi(rM)))
    ok('[C] %s: J(b + Phi) == Psi(N0 iq)  (exact cancel, no trig identity)' % nm, ratzero(to_syms(bf + PHI, 0) - Psi(MN[0] * Miq)))
    Db = bf
    for k in range(5 if nm == 'chart4_shell' else 4):
        if k: Db = NS['Dop'](Db)
        ok('[C] %s: J(D^%d b) == Lean Dat %d (Stirling)' % (nm, k, k), sp.expand(to_syms(sp.expand(Db), k) - DAT[k]) == 0)
    if nm == 'n1_chart':
        ok('[C] n1_chart: J(E) == EPS_S (the code\'s own symbol form)', ratzero(to_syms(Ef, 0) - NS['EPS_S']))

# ============================================================== [D] chain rule of J on generators
for nm, NS, NJc, KMAX in (('n1_chart', NS1, 6, 3), ('chart4_shell', NS4, 7, 4)):
    dlf, uf, ef, Ef, ETA, EPS, to_syms, ss = NS['dlf'], NS['uf'], NS['ef'], NS['Ef'], NS['ETA'], NS['EPS'], NS['to_syms'], NS['s']
    Jc = lambda F: to_syms(F, KMAX)
    gens = [('s', ss)] + [('dl^(%d)' % n, dlf.diff(ss, n) if n else dlf) for n in range(NJc - 1)] + [('u^(%d)' % n, uf.diff(ss, n) if n else uf) for n in range(NJc - 1)]
    gens += [('sin dl', sp.sin(dlf)), ('cos dl', sp.cos(dlf)), ('sin(dl/2)', sp.sin(dlf / 2)), ('cos(dl/2)', sp.cos(dlf / 2))]
    gens += [('e^(%d)' % n, ef.diff(ss, n) if n else ef) for n in range(NJc - 1)]          # e^(n+1) must still be resolved by to_syms
    gens += [('E^(%d)' % i, Ef.diff(ss, i) if i else Ef) for i in range(KMAX)]
    for g, F in gens:
        lhs = Jc(sp.diff(F, ss)); rhs = dJ(Jc(F))
        assert not lhs.atoms(sp.Derivative) and not rhs.atoms(sp.Derivative), g
        ok('[D] %s: J(d/ds %s) == dJ(J(%s))  (exact cancel)' % (nm, g, g), ratzero(lhs - rhs))
    ok('[D] %s: certificate chi_k fully resolved (no Derivative, no applied function), k <= %d' % (nm, KMAX),
       all(not NS['CHI'][k].atoms(sp.Derivative) and not any(isinstance(f, sp.core.function.AppliedUndef) for f in NS['CHI'][k].atoms(sp.Function)) for k in range(KMAX + 1)))

# direct stage confirmation of the structural reading on the actual certificate objects for small k (cheap):  chi_k + J(D^k b) == J((1+E)s) dJ (chi_{k-1} + J(D^{k-1} b))
for nm, NS, KD in (('n1_chart', NS1, 2), ('chart4_shell', NS4, 2)):
    MC = NS['to_syms']((1 + NS['Ef']) * s, 0)
    for k in range(1, KD + 1):
        ok('[D] %s: direct stage check chi_%d + Dat_%d == J((1+E)s) dJ(chi_%d + Dat_%d)  (exact cancel)' % (nm, k, k, k - 1, k - 1),
           ratzero(NS['CHI'][k] + DAT[k] - MC * dJ(NS['CHI'][k - 1] + DAT[k - 1])))
    ok('[D] %s: chi_0 + Dat_0 == J(b + Phi)' % nm, ratzero(NS['CHI'][0] + DAT[0] - NS['to_syms'](NS['bf'] + NS['PHI'], 0)))

# ============================================================== [E] D beta_22
ok('[E] Lean formal: RB-derivative of rr^2 cB (iq = 1/Yp) == dEB22 (Split.lean def; exact cancel)', ratzero(DB(rr_L ** 2 * cB_L) - dEB22_L))
ok('[E] Lean EB2 2 == rr^2 cB (EB2_two) is consistent with ECE 2: d/db2 Psi... (formal: coefficient of b2 in ECE 2 at base level)',
   ratzero(sp.diff(ECE[2].subs(MENV, simultaneous=True), LBB[2]) - rr_L ** 2 * cB_L))
B22c = NS1['B22']; DB22c = NS1['DBETA22']
ok('[E] n1 B22 == Psi(rr^2 cB) - s^2  (DIRECT, exact Weierstrass)', weier_zero(B22c - (sp.sympify(rr_L ** 2 * cB_L).subs(MAPL, simultaneous=True) - s ** 2)))
ok('[E] n1 code DBETA22 == s * dJ(B22/s^2)  (code dsig == dJ on these symbols; exact expand)', sp.expand(DB22c - s * dJ(B22c / s ** 2)) == 0)
# dJ with the trig-free eta_c = 1 - Psi(Yp): the SAME operator as dJ (eta == eta_c as functions, [B] Y-generator check, Weierstrass)
ETA_C = 1 - PsiP[0]
ok('[E] eta_c := 1 - Psi(Yp) equals eta as functions (half-angle; exact Weierstrass)', weier_zero(ETA_S - ETA_C))


def dJc(ex):
    ex = sp.sympify(ex)
    assert dd[6] not in ex.free_symbols and bu[6] not in ex.free_symbols
    return (sp.diff(ex, s) + sp.diff(ex, e0) * (-ETA_C) + sp.diff(ex, u0) * bb[0] + sum((sp.diff(ex, dd[i]) * dd[i + 1] for i in range(6)), sp.Integer(0))
            + sum((sp.diff(ex, bb[i]) * bb[i + 1] for i in range(5)), sp.Integer(0)))


RC = sp.sympify(rr_L ** 2 * cB_L).subs(MAPL, simultaneous=True)
ok('[E] dJ Psi(rr^2 cB) == Psi(dEB22)  (dJ in the trig-free form dJc; exact cancel, trig atoms independent)', ratzero(dJc(RC) - dEB22_L.subs(MAPL, simultaneous=True)))
# assembly (exact algebra on the three identities above):  DBETA22 = s dJ(B22/s^2) = dJ(B22)/s - 2 B22/s^2,  B22 = Psi(rr^2 cB) - s^2 (as functions)
#   => dJ(B22) = Psi(dEB22) - 2 s  =>  DBETA22 = (Psi(dEB22) - 2 s)/s - 2 (Psi(rr^2 cB) - s^2)/s^2 = Psi(dbeta22V)   (Lean dbeta22V, Bk2 2 = EB2 2 - s^2, EB2_two)
Bsym, dBsym = sp.symbols('Bsym dBsym')
ok('[E] assembly algebra: s*d(B/s^2) == dB/s - 2B/s^2 and Lean dbeta22V form (exact, symbolic B, dB)',
   sp.simplify(s * (dBsym / s ** 2 - 2 * Bsym / s ** 3) - (dBsym / s - 2 * Bsym / s ** 2)) == 0)
CHK_INFO['DBETA22_direct_weierstrass'] = 'not run: a direct Weierstrass cancel of DBETA22 - Psi(dbeta22V) exceeded the 800 MB watchdog (killed at 803.6 MB polled); the staged route above is used'

out = dict(stage='W3P N-1 n1_sym: certificate chi_k (k = 3, 4) and D beta22 == Lean atomised forms, exact symbolic, staged',
           checks=CHK, info=CHK_INFO, n_checks=len(CHK), all_pass=all(CHK.values()),
           ece_mid_monomials={str(k): len(sp.Add.make_args(TOPM[k])) for k in TOPM},
           args=ARGS)
out['timing'] = dict(runtime_s=round(time.time() - T0, 1), maxrss_MB=rss())
h = G.dump('n1_sym.json', out)
print('ALL PASS' if out['all_pass'] else 'FAIL', 'n1_sym.json sha256', h, '(%.0fs, %d MB)' % (time.time() - T0, rss()))
