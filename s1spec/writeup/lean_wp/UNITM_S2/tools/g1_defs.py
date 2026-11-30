"""UNITM_S2 gate G1, part A: the Lean-shaped NlPair definitions (built ONLY from derivatives of the Lean graph operator
`GraphOp.Fgr`, transcribed from GraphOpDefs.lean, and from the function-level `deriv` in x) against ibp_gen.py on random
states.  Independent of ibp_sym.py's jet calculus: here every x-derivative is sympy.diff of applied Functions k(x), m(x),
p(x), q(x), a(x) (= u0), Y(x) (= Psi), w(x), after which the profile ODE (Shrinker: k'=m, m'=p/4, p'=-kq, q'=1+kp) and
the jet names are substituted.  Checks (random rational states, mpmath 60 digits vs arb at 300 bits):
  (L0) Lean Fgr (7 coefficients of GraphOpDefs.lean) == graph_struct.pkl F (symbolic, residual 0);
  (L1) dF_i(0) == Lop coefficients (L0 = DF(0));
  (C)  gam_kl[Psi] = Taylor coefficients of QR at z = 0  vs  sum_r Y_r * coeff()['c{kl}_{r}'];
  (T)  mixed partials t3_s, t2_s, t1_s of QR  vs  sum_r Y_r * remf()[...];
  (Q)  QR vs qrf();  (V) QR(0) = 0, grad QR(0) = 0 (numerically);
  (Lm) Lambda[Psi] = sum_i (-1)^i (dC_i Psi)^(i)  vs linf()['Lam'] (Y_r -> Psi^(r));  a5 absent from Lambda;  LamA = d/dalpha;
  (I)  function-level identities:  Psi*Lin(w) - w*Lambda - (B_lin)' = 0,  Psi*R(w) - QR - (Psi D4 w''' + P)' = 0.
Usage: g1_defs.py OUT.json [NSTATES]"""
import sys, os, re, json, time, random, hashlib, pickle
from fractions import Fraction
import sympy as sp, mpmath as mpm
T0 = time.time()
OUT = sys.argv[1]; NST = int(sys.argv[2]) if len(sys.argv) > 2 else 6
LEANG = '/mnt/c/Users/micahw/agents/lean/CWFlow/CWFlow/Hairclip/GraphOpDefs.lean'
IBP = '/home/claude/s1spec/step3nl_v4c/agent_mod/ibp'
GSPKL = '/home/claude/s1spec/step3nl/graph_struct.pkl'
mpm.mp.dps = 60
random.seed(20261129)
# ---------------------------------------------------------------- Lean Fgr, transcribed
src = open(LEANG).read()
Ji, al, k, m, p, q, u0, u1, u2, u3, u4 = sp.symbols('Ji al k m p q u0 u1 u2 u3 u4')
loc = dict(Ji=Ji, al=al, k=k, m=m, p=p, q=q, u0=u0, u1=u1)
cdef = {}
for nm in ('c000', 'c001', 'c010', 'c100', 'c110', 'c200', 'c300'):
    mt = re.search(r'def ' + nm + r' \(Ji al k m p q u0 u1 : ℝ\) : ℝ :=\n(.*?)\n\n', src, re.S)
    cdef[nm] = sp.sympify(mt.group(1).strip().replace('^', '**'), locals=loc)
key = {'c000': (0, 0, 0), 'c001': (0, 0, 1), 'c010': (0, 1, 0), 'c100': (1, 0, 0), 'c110': (1, 1, 0), 'c200': (2, 0, 0), 'c300': (3, 0, 0)}
GS = pickle.load(open(GSPKL, 'rb'))
oal, oJi, ou0, ou1 = sp.symbols('al Ji u0 u1')
L0res = {nm: str(sp.simplify(sp.expand(cdef[nm] - GS[key[nm]].subs({oal: al, oJi: Ji, ou0: u0, ou1: u1}, simultaneous=True)))) for nm in cdef}
assert set(GS) == set(key.values()), set(GS)
def Fcore(J_, a_, U):
    return (cdef['c000'] + cdef['c100'] * U[2] + cdef['c010'] * U[3] + cdef['c001'] * U[4] + cdef['c110'] * U[2] * U[3]
            + cdef['c200'] * U[2]**2 + cdef['c300'] * U[2]**3).subs({Ji: J_, al: a_, u0: U[0], u1: U[1]}, simultaneous=True)
def Fgr(kk, mm, pp, qq, U):        # Lean GraphOp.Fgr = Fcurv + Fquar
    alg = 1 - kk * U[0]; Jinv = 1 / sp.sqrt(alg**2 + U[1]**2)
    return Fcore(Jinv, alg, U).subs({k: kk, m: mm, p: pp, q: qq}, simultaneous=True) + (pp + U[0] - U[1] * qq / alg) / 4
# ---------------------------------------------------------------- function-level objects
x = sp.Symbol('x')
kf, mf, pf, qf = [sp.Function(n)(x) for n in ('kF', 'mF', 'pF', 'qF')]
af = sp.Function('aF')(x); Yf = sp.Function('YF')(x); wf = sp.Function('wF')(x)
NJ = 7
aS = sp.symbols(f'a0:{NJ}'); YS = sp.symbols(f'Y0:{NJ}'); wS = sp.symbols(f'w0:{NJ}')
kS, mS, pS, qS = sp.symbols('k m p q')
ODE = {kf: mf, mf: pf / 4, pf: -kf * qf, qf: 1 + kf * pf}
def to_jets(e):
    """replace Derivative(f(x), x, n) by jets, profile derivatives by the ODE"""
    e = sp.sympify(e)
    # profile: reduce derivatives of k, m, p, q by the ODE (repeat)
    for _ in range(8):
        ds = [d for d in e.atoms(sp.Derivative) if d.expr in (kf, mf, pf, qf)]
        if not ds: break
        rep = {}
        for d in ds:
            n = d.derivative_count; r = ODE[d.expr]
            r = sp.diff(r, x, n - 1) if n > 1 else r
            rep[d] = r
        e = e.subs(rep)
    rep = {}
    for d in e.atoms(sp.Derivative):
        n = d.derivative_count
        rep[d] = {af: aS, Yf: YS, wf: wS}[d.expr][n]
    e = e.subs(rep)
    return e.subs({af: aS[0], Yf: YS[0], wf: wS[0], kf: kS, mf: mS, pf: pS, qf: qS})
def Dx(e, n=1): return sp.diff(e, x, n)
A = [af] + [Dx(af, i) for i in range(1, 5)]          # background jets as functions of x
z0, z1, z2, t_ = sp.symbols('z0 z1 z2 t_')
FgrA = lambda U: Fgr(kf, mf, pf, qf, U)
def dF(i, U):                                         # partial derivative of Fgr in slot i at the jet U (Lean: deriv of the slice)
    UU = list(U); UU[i] = UU[i] + t_
    return sp.diff(FgrA(UU), t_).subs(t_, 0)
# Rr = F(a0+z0, a1+z1, a2+z2, a3, a4) - F(a) - sum_{i<=2} z_i dF_i(a)
UA = A
Rr = FgrA([UA[0] + z0, UA[1] + z1, UA[2] + z2, UA[3], UA[4]]) - FgrA(UA) - sum(zz * dF(i, UA) for i, zz in enumerate((z0, z1, z2)))
D4 = dF(4, [UA[0] + z0, UA[1] + z1, UA[2], UA[3], UA[4]]) - dF(4, UA)
D3 = dF(3, [UA[0] + z0, UA[1] + z1, UA[2] + z2, UA[3], UA[4]]) - dF(3, UA)
Y0D4 = Yf * D4
Th = Yf * D3 - (Dx(Y0D4) + sp.diff(Y0D4, z0) * z1 + sp.diff(Y0D4, z1) * z2)
Th0 = Th.subs(z2, 0); Th1 = Th.subs(z2, 1) - Th0
Pq = Th0 * z2 + Th1 * z2**2 / 2
Pex = Dx(Pq) + sp.diff(Pq, z0) * z1 + sp.diff(Pq, z1) * z2
QR = Yf * Rr - Pex
# linear part
Z0 = [0, 0, 0, 0, 0]
dC = [dF(i, UA) - dF(i, Z0) for i in range(5)]
Lam = sum((-1)**i * Dx(dC[i] * Yf, i) for i in range(5))
print(f"[{time.time()-T0:.0f}s] built", flush=True)
# jets
QRj = to_jets(QR); Lamj = to_jets(Lam)
print(f"[{time.time()-T0:.0f}s] jets", flush=True)
# L1: dF_i(0) = Lop coefficients
lop = {4: -1, 3: 0, 2: -kS**2, 1: -(5 * kS * mS + qS / 4), 0: sp.Rational(1, 4) - 3 * mS**2 - kS * pS}
L1res = {i: str(sp.simplify(to_jets(dF(i, Z0)) - lop[i])) for i in range(5)}
a5_in_Lam = bool(Lamj.has(aS[5]) and sp.simplify(sp.diff(Lamj, aS[5])) != 0)
# taylor objects (Lean: iterated partial derivatives of slices of QR at z = 0)
def pz(e, n0, n1, n2):
    for _ in range(n0): e = sp.diff(e, z0)
    for _ in range(n1): e = sp.diff(e, z1)
    for _ in range(n2): e = sp.diff(e, z2)
    return e
at0 = {z0: 0, z1: 0, z2: 0}
gam = {'00': pz(QRj, 2, 0, 0).subs(at0) / 2, '01': pz(QRj, 1, 1, 0).subs(at0), '11': pz(QRj, 0, 2, 0).subs(at0) / 2,
       '02': pz(QRj, 1, 0, 1).subs(at0), '12': pz(QRj, 0, 1, 1).subs(at0), '22': pz(QRj, 0, 0, 2).subs(at0) / 2}
Q0 = QRj.subs(z2, 0); Q1 = pz(QRj, 0, 0, 1).subs(z2, 0); Q2 = (pz(QRj, 0, 0, 2) / 2).subs(z2, 0)
rem = {}
for s in range(4): rem[f't3_{s}'] = pz(Q0, 3 - s, s, 0)
for s in range(3): rem[f't2_{s}'] = pz(Q1, 2 - s, s, 0)
for s in range(2): rem[f't1_{s}'] = pz(Q2, 1 - s, s, 0)
vanish = {'Q0(0)': Q0.subs(at0), 'dz0Q0(0)': pz(Q0, 1, 0, 0).subs(at0), 'dz1Q0(0)': pz(Q0, 0, 1, 0).subs(at0), 'Q1(0)': Q1.subs(at0)}
# identities at the function level (w a function): z -> jets of w
zsub = {z0: wf, z1: Dx(wf), z2: Dx(wf, 2)}
Lin = sum(dC[i] * Dx(wf, i) for i in range(5))
Blin = 0
for i in range(5):
    g = dC[i] * Yf
    Blin += sum((-1)**s * Dx(g, s) * Dx(wf, i - 1 - s) for s in range(i))
IdLin = to_jets(Yf * Lin - wf * Lam - Dx(Blin))
Rfun = FgrA([UA[j] + Dx(wf, j) for j in range(5)]) - FgrA(UA) - sum(dF(i, UA) * Dx(wf, i) for i in range(5))
Bq = Yf * D4.subs(zsub) * Dx(wf, 3) + Pq.subs(zsub)
IdR = to_jets(Yf * Rfun - QR.subs(zsub) - Dx(Bq))
print(f"[{time.time()-T0:.0f}s] all objects", flush=True)
# ---------------------------------------------------------------- numeric comparison with ibp_gen
sys.path.insert(0, IBP)
from flint import arb, ctx
import ibp_gen as G
ctx.prec = 300
def rnd(lo, hi):
    lo = Fraction(str(lo)) if isinstance(lo, float) else Fraction(lo); hi = Fraction(str(hi)) if isinstance(hi, float) else Fraction(hi)
    return Fraction(random.randint(0, 10**12), 10**12) * (hi - lo) + lo
def A_(fr): return arb(fr.numerator) / arb(fr.denominator)
def mpv(e, sub):
    v = e.subs({s_: sp.Rational(fr.numerator, fr.denominator) for s_, fr in sub.items()})
    return mpm.mpf(sp.N(v, 70))
def rel(a, b):
    a = mpm.mpf(a); b = mpm.mpf(b); return float(abs(a - b) / max(abs(b), mpm.mpf(10) ** -40))
def arbmp(z): return mpm.mpf(z.mid().str(80, radius=False))
checks = []; worst = 0.0
for st in range(NST):
    S = {kS: rnd(-1.5, 1.5), mS: rnd(-0.8, 0.8), pS: rnd(-3, 3), qS: rnd(-3, 30)}
    alpha = rnd(Fraction(-5, 10000), Fraction(5, 10000))
    ps = [rnd(-2, 2) for _ in range(6)]; hh = [rnd(-5, 5) for _ in range(6)]
    for i in range(6): S[aS[i]] = alpha * ps[i] + alpha * alpha * hh[i]
    for i in range(NJ): S[YS[i]] = rnd(-1, 1); S[wS[i]] = rnd(Fraction(-2, 100), Fraction(2, 100))
    zz = {z0: rnd(Fraction(-2, 100), Fraction(2, 100)), z1: rnd(Fraction(-2, 100), Fraction(2, 100)), z2: rnd(-1, 1)}
    kk, mm, pp, qq = (A_(S[v]) for v in (kS, mS, pS, qS)); aa = [A_(S[aS[i]]) for i in range(5)]
    alb = 1 - kk * aa[0]; Jb = 1 / (alb * alb + aa[1] * aa[1]).sqrt()
    w0a, w1a, w2a = (A_(zz[v]) for v in (z0, z1, z2))
    alf = 1 - kk * (aa[0] + w0a); Jf = 1 / (alf * alf + (aa[1] + w1a)**2).sqrt()
    Yv = [A_(S[YS[r]]) for r in range(5)]
    cc = G.coeff(kk, mm, pp, qq, *aa, alb, Jb)
    rf = G.remf(kk, mm, pp, qq, *aa, w0a, w1a, alf, Jf, alb, Jb)
    qr = G.qrf(Yv[0], Yv[1], Yv[2], kk, mm, pp, qq, *aa, w0a, w1a, w2a, alf, Jf, alb, Jb)['QR']
    lf = G.linf(*Yv, *aa, *[A_(c) for c in ps[:5]], *[A_(c) for c in hh[:5]], A_(alpha), kk, mm, pp, qq, alb, Jb)
    sub = dict(S); sub.update(zz)
    rec = {}
    for c in gam:
        ib = sum((Yv[r] * cc[f'c{c}_{r}'] for r in range(3)), arb(0)); rec[f'gam{c}'] = rel(mpv(gam[c], S), arbmp(ib))
    for nm in rem:
        ib = sum((Yv[r] * rf[f'{nm}_{r}'] for r in range(3)), arb(0)); rec[nm] = rel(mpv(rem[nm], sub), arbmp(ib))
    rec['QR'] = rel(mpv(QRj, sub), arbmp(qr))
    rec['Lam'] = rel(mpv(Lamj, S), arbmp(lf['Lam']))
    # LamA: d/dalpha of Lam with a_i = alpha ps_i + alpha^2 hh_i (central difference at 60 digits, h = 1e-25)
    al_s = sp.Symbol('al_s')
    LamAl = Lamj.subs({aS[i]: al_s * sp.Rational(ps[i].numerator, ps[i].denominator) + al_s**2 * sp.Rational(hh[i].numerator, hh[i].denominator) for i in range(6)})
    S2 = {kk_: vv for kk_, vv in S.items() if kk_ not in aS}
    LamAl = LamAl.subs({s_: sp.Rational(fr.numerator, fr.denominator) for s_, fr in S2.items()})
    dLam = mpm.mpf(sp.N(sp.diff(LamAl, al_s).subs(al_s, sp.Rational(alpha.numerator, alpha.denominator)), 70))
    rec['LamA'] = rel(dLam, arbmp(lf['LamA']))
    # negative controls (a wrong pairing must be detected)
    rec['negctl_gam00_vs_c01'] = rel(mpv(gam['00'], S), arbmp(sum((Yv[r] * cc[f'c01_{r}'] for r in range(3)), arb(0))))
    rec['negctl_Lam_vs_LamA'] = rel(mpv(Lamj, S), arbmp(lf['LamA']))
    rec['vanish_abs'] = max(float(abs(mpv(v, S))) for v in vanish.values())
    rec['IdLin_abs'] = float(abs(mpv(IdLin, S))); rec['IdR_abs'] = float(abs(mpv(IdR, S)))
    worst = max([worst] + [v for kk_, v in rec.items() if not kk_.endswith('_abs') and not kk_.startswith('negctl')])
    checks.append(rec)
    print(st, {kk_: f"{v:.1e}" for kk_, v in rec.items()}, flush=True)
def sha(p_): return hashlib.sha256(open(p_, 'rb').read()).hexdigest()
out = dict(args=dict(argv=sys.argv, script_sha256=sha(os.path.abspath(__file__)), python=sys.version.split()[0], sympy=sp.__version__, mpmath=mpm.__version__,
                     inputs={p_: sha(p_) for p_ in (LEANG, GSPKL, os.path.join(IBP, 'ibp_gen.py'))}, seed=20261129, nstates=NST),
           L0_Fgr_vs_graph_struct=L0res, L1_dF0_vs_Lop=L1res, a5_in_Lambda=a5_in_Lam, worst_rel=worst,
           max_vanish_abs=max(c['vanish_abs'] for c in checks), max_IdLin_abs=max(c['IdLin_abs'] for c in checks),
           max_IdR_abs=max(c['IdR_abs'] for c in checks), checks=checks,
           min_negctl=min(min(c['negctl_gam00_vs_c01'], c['negctl_Lam_vs_LamA']) for c in checks),
           pass_=bool(min(min(c['negctl_gam00_vs_c01'], c['negctl_Lam_vs_LamA']) for c in checks) > 1e-6 and all(v == '0' for v in L0res.values()) and all(v == '0' for v in L1res.values()) and not a5_in_Lam and worst < 1e-30
                      and max(c['vanish_abs'] for c in checks) < 1e-40 and max(c['IdLin_abs'] for c in checks) < 1e-40 and max(c['IdR_abs'] for c in checks) < 1e-40))
json.dump(out, open(OUT, 'w'), indent=1, sort_keys=True)
print("PASS" if out['pass_'] else "FAIL", "worst_rel", worst, f"[{time.time()-T0:.0f}s]")
