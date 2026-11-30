"""RM3 (review of UNITM_M6) independent checks.  Read-only except argv[1] (output json).  sympy + Fractions only.
 (A) reflection symmetry of the Lean Fgr (GraphOpDefs.lean coefficients parsed from source):
     Fgr(k,-m,p,-q,u0,-u1,u2,-u3,u4) == Fgr(k,m,p,q,u0,u1,u2,u3,u4)   (needed by the M6b flux at x = 0);
 (B) BF = 6 Psi u1 E^-3, the cubic cancellation, AF/Phi3 shape (dF3 = c010 + c110 u2, dF4 = c001 = -Ji^4);
 (C) the pointwise identity  Psi*N(w) = w*Lam + QR + d/dx[Blin + Psi D4 w''' + Pq]  (function level, random rational jets,
     profile ODE k'=m, m'=p/4, p'=-kq, q'=1+kp), and the flux R = Blin + YD4 w''' + Pq at the tip under parity
     (m=q=0, odd jets of u0, Psi, w zero): R(0) == 0;  negative control: with a nonzero odd jet R(0) != 0;
 (D) ku_bound arithmetic, exact;  (E) NumNl0 = NumNl minus the integrability conjuncts (textual, field by field).
"""
import sys, re, json, random
from fractions import Fraction as Fr
import sympy as sp
OUT = sys.argv[1]
H = '/mnt/c/Users/micahw/agents/lean/CWFlow/CWFlow/Hairclip'
SNAP = '/home/claude/s1spec/writeup/lean_wp/UNITM_M6/snap'
out = {}
random.seed(20261129)
src = open(H + '/GraphOpDefs.lean').read()
Ji, al, k, m, p, q, u0, u1, u2, u3, u4 = sp.symbols('Ji al k m p q u0 u1 u2 u3 u4')
loc = dict(Ji=Ji, al=al, k=k, m=m, p=p, q=q, u0=u0, u1=u1)
cdef = {}
for nm in ('c000', 'c001', 'c010', 'c100', 'c110', 'c200', 'c300'):
    mt = re.search(r'def ' + nm + r' \(Ji al k m p q u0 u1 : ℝ\) : ℝ :=\n(.*?)\n\n', src, re.S)
    cdef[nm] = sp.sympify(mt.group(1).strip().replace('^', '**'), locals=loc)
# Fcore exactly as GraphOpDefs.lean:88-91 (checked by eye against the source in the review)
assert 'c000 Ji al k m p q u0 u1 + c100 Ji al k m p q u0 u1 * u2 + c010 Ji al k m p q u0 u1 * u3' in src
assert '+ c001 Ji al k m p q u0 u1 * u4 + c110 Ji al k m p q u0 u1 * u2 * u3' in src
assert '+ c200 Ji al k m p q u0 u1 * u2 ^ 2 + c300 Ji al k m p q u0 u1 * u2 ^ 3' in src
assert 'def Fquar (k p q u0 u1 : ℝ) : ℝ := (p + u0 - u1 * q / alG k u0) / 4' in src
assert 'def alG (k u0 : ℝ) : ℝ := 1 - k * u0' in src and 'Real.sqrt (alG k u0 ^ 2 + u1 ^ 2)' in src
FcoreS = (cdef['c000'] + cdef['c100'] * u2 + cdef['c010'] * u3 + cdef['c001'] * u4 + cdef['c110'] * u2 * u3
          + cdef['c200'] * u2**2 + cdef['c300'] * u2**3)
FS = FcoreS + (p + u0 - u1 * q / al) / 4            # Ji, al free symbols; both are invariant under the reflection
refl = {m: -m, q: -q, u1: -u1, u3: -u3}
out['A_reflection_residual'] = str(sp.expand(FS.subs(refl, simultaneous=True) - FS))
out['A_ok'] = out['A_reflection_residual'] == '0'
# each coefficient's parity
out['A_coef_parity'] = {nm: ('even' if sp.expand(c.subs(refl, simultaneous=True) - c) == 0 else
                             'odd' if sp.expand(c.subs(refl, simultaneous=True) + c) == 0 else 'none') for nm, c in cdef.items()}
# tip values
tip = {m: 0, q: 0, u1: 0}
out['A_tip_c010_c110'] = [str(sp.simplify(cdef['c010'].subs(tip))), str(sp.simplify(cdef['c110'].subs(tip)))]
# ---------------------------------------------------------------- (B)
E = sp.Symbol('E', positive=True)
def cof(nm, U0, U1, kk=k, mm=m, pp=p, qq=q):
    a_ = 1 - kk * U0; J = 1 / sp.sqrt(a_**2 + U1**2)
    return cdef[nm].subs({Ji: J, al: a_, u0: U0, u1: U1, k: kk, m: mm, p: pp, q: qq}, simultaneous=True)
a0, a1, a2, z0, z1, Y = sp.symbols('a0 a1 a2 z0 z1 Y')
Eq = (1 - k * (a0 + z0))**2 + (a1 + z1)**2
D4 = cof('c001', a0 + z0, a1 + z1) - cof('c001', a0, a1)
D3 = lambda t: (cof('c010', a0 + z0, a1 + z1) + cof('c110', a0 + z0, a1 + z1) * (a2 + t)) - (cof('c010', a0, a1) + cof('c110', a0, a1) * a2)
BF = Y * (D3(1) - D3(0)) - sp.diff(Y * D4, z1)        # Th(1) - Th(0): only the z2-linear parts survive
out['B_BF_residual'] = str(sp.simplify(BF - 6 * Y * (a1 + z1) / Eq**3))
out['B_cubic_cancel'] = str(sp.simplify(Y * cof('c300', a0 + z0, a1 + z1) - sp.diff(6 * Y * (a1 + z1) / Eq**3, z1) / 2))
out['B_HJ'] = str(sp.simplify(cof('c001', a0, a1) + 1 / ((1 - k * a0)**2 + a1**2)**2))
out['B_ok'] = out['B_BF_residual'] == '0' and out['B_cubic_cancel'] == '0' and out['B_HJ'] == '0'
# ---------------------------------------------------------------- (C) function level
x = sp.Symbol('x')
kf, mf, pf, qf = [sp.Function(n)(x) for n in ('kF', 'mF', 'pF', 'qF')]
af = sp.Function('aF')(x); Yf = sp.Function('YF')(x); wf = sp.Function('wF')(x)
NJ = 7
aS = sp.symbols(f'a0:{NJ}'); YS = sp.symbols(f'Y0:{NJ}'); wS = sp.symbols(f'w0:{NJ}')
kS, mS, pS, qS = sp.symbols('k m p q')
ODE = {kf: mf, mf: pf / 4, pf: -kf * qf, qf: 1 + kf * pf}
def to_jets(e):
    e = sp.sympify(e)
    for _ in range(10):
        ds = [d for d in e.atoms(sp.Derivative) if d.expr in (kf, mf, pf, qf)]
        if not ds: break
        rep = {}
        for d in ds:
            n = d.derivative_count; r = ODE[d.expr]
            rep[d] = sp.diff(r, x, n - 1) if n > 1 else r
        e = e.subs(rep)
    rep = {d: {af: aS, Yf: YS, wf: wS}[d.expr][d.derivative_count] for d in e.atoms(sp.Derivative)}
    e = e.subs(rep)
    return e.subs({af: aS[0], Yf: YS[0], wf: wS[0], kf: kS, mf: mS, pf: pS, qf: qS})
def Fgr(U):
    alg = 1 - kf * U[0]; J = 1 / sp.sqrt(alg**2 + U[1]**2)
    core = FcoreS.subs({Ji: J, al: alg, u0: U[0], u1: U[1], u2: U[2], u3: U[3], u4: U[4], k: kf, m: mf, p: pf, q: qf}, simultaneous=True)
    return core + (pf + U[0] - U[1] * qf / alg) / 4
t_ = sp.Symbol('t_'); zz0, zz1, zz2 = sp.symbols('z0 z1 z2')
def dF(i, U):
    UU = list(U); UU[i] = UU[i] + t_
    return sp.diff(Fgr(UU), t_).subs(t_, 0)
A = [sp.diff(af, x, i) if i else af for i in range(5)]
W = [sp.diff(wf, x, i) if i else wf for i in range(5)]
Z0 = [0] * 5
Rr = Fgr([A[0] + zz0, A[1] + zz1, A[2] + zz2, A[3], A[4]]) - Fgr(A) - sum(z * dF(i, A) for i, z in enumerate((zz0, zz1, zz2)))
D4f = dF(4, [A[0] + zz0, A[1] + zz1, A[2], A[3], A[4]]) - dF(4, A)
D3f = dF(3, [A[0] + zz0, A[1] + zz1, A[2] + zz2, A[3], A[4]]) - dF(3, A)
YD4 = Yf * D4f
Th = Yf * D3f - (sp.diff(YD4, x) + sp.diff(YD4, zz0) * zz1 + sp.diff(YD4, zz1) * zz2)
Th0 = Th.subs(zz2, 0); Th1 = Th.subs(zz2, 1) - Th0
Pq = Th0 * zz2 + Th1 * zz2**2 / 2
Pex = sp.diff(Pq, x) + sp.diff(Pq, zz0) * zz1 + sp.diff(Pq, zz1) * zz2
QR = Yf * Rr - Pex
dC = [dF(i, A) - dF(i, Z0) for i in range(5)]
g = [dC[i] * Yf for i in range(5)]
Lam = sum((-1)**i * (sp.diff(g[i], x, i) if i else g[0]) for i in range(5))
d = lambda e, n: sp.diff(e, x, n) if n else e
Blin = (g[1] * W[0] + (g[2] * W[1] - d(g[2], 1) * W[0]) + (g[3] * W[2] - d(g[3], 1) * W[1] + d(g[3], 2) * W[0])
        + (g[4] * W[3] - d(g[4], 1) * W[2] + d(g[4], 2) * W[1] - d(g[4], 3) * W[0]))
onw = {zz0: W[0], zz1: W[1], zz2: W[2]}
Nw = Fgr([A[i] + W[i] for i in range(5)]) - Fgr(A) - sum(dF(i, Z0) * W[i] for i in range(5))
flux = Blin + YD4.subs(onw) * W[3] + Pq.subs(onw)
print('building jets ...', flush=True)
fluxJ = to_jets(flux)
resid = Yf * Nw - wf * Lam - QR.subs(onw) - sp.diff(flux, x)
print('resid jets ...', flush=True)
residJ = to_jets(resid)
syms = [kS, mS, pS, qS] + list(aS) + list(YS) + list(wS)
def rnd(small=False):
    return sp.Rational(random.randint(-9, 9), random.randint(10, 40) * (50 if small else 1))
vals_id = []; vals_tip = []; vals_ctl = []
for trial in range(4):
    st = {s: rnd() for s in (kS, mS, pS, qS)}
    st.update({s: rnd(True) for s in aS}); st.update({s: rnd() for s in YS}); st.update({s: rnd(True) for s in wS})
    vals_id.append(abs(sp.N(residJ.subs(st), 40)))
    tp = dict(st); tp.update({mS: 0, qS: 0})
    for j in (1, 3, 5): tp[aS[j]] = 0; tp[YS[j]] = 0; tp[wS[j]] = 0
    vals_tip.append(abs(sp.N(fluxJ.subs(tp), 40)))
    ct = dict(tp); ct[YS[1]] = sp.Rational(1, 7)      # negative control: Psi'(0) != 0
    vals_ctl.append(abs(sp.N(fluxJ.subs(ct), 40)))
out['C_identity_max_abs_resid'] = str(max(vals_id)); out['C_tip_flux_max_abs'] = str(max(vals_tip)); out['C_tip_flux_control_min_abs'] = str(min(vals_ctl))
out['C_ok'] = bool(max(vals_id) < 1e-30 and max(vals_tip) < 1e-30 and min(vals_ctl) > 1e-12)
# which jets occur in the flux (regularity needed for continuity of the flux) and in Lam
out['C_flux_jets'] = sorted(str(s) for s in fluxJ.free_symbols)
LamJ = to_jets(Lam); out['C_Lam_jets'] = sorted(str(s) for s in LamJ.free_symbols)
# flux at x_chi1: all Psi jets up to 3 zero -> flux 0
st = {s: rnd() for s in syms}; st.update({YS[j]: 0 for j in range(4)})
out['C_flux_at_chi1'] = str(abs(sp.N(fluxJ.subs(st), 40)))
# ---------------------------------------------------------------- (D)
s2 = open(H + '/E02S/Const.lean').read(); ag = Fr(re.search(r'AG_MIN := ([0-9.]+)', s2).group(1))
t = 1 - ag
out['D_6t'] = str(6 * t); out['D_6t_float'] = float(6 * t); out['D_lt_one'] = bool(6 * t < 1)
out['D_slack_coeff_k'] = str(6 * Fr('0.02') - Fr(1, 40))     # |k|(|u0|+1/40) <= 6t - (0.12 - 0.025)|k|
out['D_half_alpha_in_ball'] = bool(Fr('5e-4') / 2 <= Fr('2.5e-4'))
out['D_ok'] = out['D_lt_one'] and Fr(out['D_slack_coeff_k']) >= 0 and out['D_half_alpha_in_ball']
# ---------------------------------------------------------------- (E)
stmt = open(SNAP + '/NlPairStmt.lean').read(); n0 = open(SNAP + '/NlPairNum0.lean').read()
b1 = stmt[stmt.index('structure NumNl (C : ModC)'):stmt.index('/-! ### The two Lean obligations')]
b0 = n0[n0.index('structure NumNl0 (C : ModC)'):n0.index('/-- The integrability facts of one dual')]
f1 = dict(re.findall(r'^  (\w+) : (.*?)(?=^  \w+ : |\Z)', b1, re.S | re.M)); f0 = dict(re.findall(r'^  (\w+) : (.*?)(?=^  (?:/--.*?-/\s*)?\w+ : |\Z)', b0, re.S | re.M))
norm = lambda s: re.sub(r'\s+', ' ', re.sub(r'/--.*?-/', '', s, flags=re.S)).strip()
same = [nm for nm in f1 if nm in f0 and norm(f1[nm]) == norm(f0[nm])]
out['E_fields_NumNl'] = sorted(f1); out['E_fields_NumNl0'] = sorted(f0); out['E_same_names'] = sorted(f1) == sorted(f0)
out['E_identical_fields'] = sorted(same)
out['E_changed_fields'] = sorted(set(f1) - set(same))
# constants used by NumNl0 and by NumNl
c1 = set(re.findall(r'C\.(\w+)', b1)); c0 = set(re.findall(r'C\.(\w+)', b0))
out['E_same_constants'] = (c1 == c0); out['E_n_constants'] = len(c0)
out['all_ok'] = bool(out['A_ok'] and out['B_ok'] and out['C_ok'] and out['D_ok'] and out['E_same_names'] and out['E_same_constants'])
json.dump(out, open(OUT, 'w'), indent=1, sort_keys=True, default=str); print(json.dumps(out, indent=1, sort_keys=True, default=str))
