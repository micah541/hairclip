"""QH float sanity check (NOT a certificate): evaluate the true-quantity kernels of LemmaU/QHDefs.lean on dense grids
(float64 via sympy-generated expressions) and compare the grid maxima with the NumUHair literals.
Expect ratio = grid max / literal <= 1 (close to 1 where the export is tight). Run under wd.py (nice 19, RSS <= 800 MB)."""
import json, math, re, sys
import numpy as np, sympy as sp
from scipy import integrate

REPO = '/mnt/c/Users/micahw/hairclip/lean/CWFlow/Hairclip/LemmaU/'
src = open(REPO + 'NumUHair.lean', encoding='utf-8').read()
comps_src = open(REPO + 'NumUHairComps.lean', encoding='utf-8').read()
def lit(f):
    m = re.search(r'\n  %s : Q\.%s ≤ ([0-9.e+-]+)\n' % (f, f), src) or re.search(r'\n  %s : ([0-9.e+-]+) ≤ Q\.%s\n' % (f, f), src)
    return float(m.group(1))
def dlit(name): return float(re.search(r'def %s : ℝ := ([0-9.e+-]+)' % name, src).group(1))
COMPS = {m.group(1): [(int(a), float(b)) for a, b in re.findall(r'\((\d+), ([0-9.e+-]+)\)', m.group(2))]
         for m in re.finditer(r'def comps_(\w+) : UComps := \[(.*?)\]', comps_src)}
OUT = []
def rep(field, val, note=''):
    L = lit(field); d = 'down' if re.search(r'\n  %s : [0-9.e+-]+ ≤ Q\.' % field, src) else 'up'
    r = val / L if d == 'up' else L / val
    OUT.append(dict(field=field, grid=val, literal=L, dir=d, ratio=r, note=note))
    print('%-20s grid %.12g  lit %.12g  ratio %.9f %s %s' % (field, val, L, r, 'OK' if r <= 1 else '**ABOVE**', note), flush=True)

s, sr, w, g, f, U, sig = sp.symbols('s sr w g f U sig', real=True)
LN15 = sp.log(sp.Rational(3, 2))
def Wsym(x): return 1 / (sp.exp(-4 * (x + sp.Rational(3, 10))) + 1 + sp.exp(4 * (x - LN15 - sp.Rational(3, 10))))
gU = 361147; Kb = sp.Rational(1, 1000)
phi = sp.exp(Kb * sp.exp(-s))
def lam(e, *v): return sp.lambdify(v, e, 'numpy')

# ---------------- weight constants on (s, s_rho): s >= ln28, s_rho >= ln56
Th = Wsym(s - sr) * (1 + gU * sp.exp(-4 * s)); ThP = Th * phi; Xi = sp.exp(-4 * s) * ThP
S = np.log(28) + np.concatenate([np.linspace(0, 3, 301), np.linspace(3.01, 30, 400)])
SR = np.log(56) + np.concatenate([np.linspace(0, 3, 301), np.linspace(3.01, 30, 400)])
SS, RR = np.meshgrid(S, SR, indexing='ij')
def gmax(expr, pos=False):
    v = lam(expr, s, sr)(SS, RR); v = np.where(np.isfinite(v), v, 0)
    return float(np.max(np.maximum(v, 0) if pos else np.abs(v)))
rep('Gamma1_Theta', gmax(sp.simplify(sp.diff(Th, s) / Th)))
for m_ in (1, 2, 3): rep('G%d_Theta_phi' % m_, gmax(sp.diff(ThP, s, m_) / ThP))
rep('kap_Theta_phi', gmax(sp.diff(Xi, s) / Xi))
rep('kap2_Theta_phi', gmax(sp.diff(Xi, s, 2) / Xi, pos=True))
rep('D28phi28', (1 + gU / 28 ** 4) * math.exp(0.001 / 28)); rep('phi28', math.exp(0.001 / 28)); rep('ell1_lo', math.log(1.5))

# ---------------- A-coefficients
a = 1 / (1 + f ** 2) ** 2; b = -3 * f / (1 + f ** 2) ** 3
for k in range(9):
    for box, M in (('base', 0.15), ('ramp', 0.11)):
        F = np.linspace(-M, M, 40001)
        for nm, e in (('a', a), ('b', b)):
            v = lam(sp.diff(e, f, k), f)(F) if k > 0 or nm == 'b' else lam(e, f)(F)
            rep('F%s_%d_%s' % (nm, k, box), float(np.max(np.abs(np.broadcast_to(v, F.shape)))))

# ---------------- inner ramp
t = (s - sp.log(28)) / sp.log(2)
uS = 10 * t ** 3 - 15 * t ** 4 + 6 * t ** 5
ThIn = Wsym(s - sp.log(56) - w) * (1 + g * sp.exp(-4 * s)) * phi
XiIn = sp.exp(-4 * s) * ThIn
eS = uS ** 2
RP = {k: (sp.diff(ThIn, s, k) / ThIn if k else sp.Integer(1)) for k in range(4)}
rem = {mm: sum(sp.binomial(mm, l) * sp.diff(eS, s, l) * RP[mm - l] for l in range(1, mm + 1)) for mm in (1, 2, 3)}
Lx = sp.diff(XiIn, s) / XiIn
rho = (sp.diff(eS, s, 2) + 2 * Lx * sp.diff(eS, s)) / 2
ceta = Lx * uS * sp.diff(uS, s) + sp.diff(uS, s) ** 2 + uS * sp.diff(uS, s, 2)
Sg = np.linspace(np.log(28), np.log(56), 241)
Wg = np.concatenate([[0.0], np.geomspace(1e-3, 40, 220)])
Gg = np.array([3e5, 3.3e5, gU, 4e5, 4.5e5, 5e5, 5.5e5, 6e5, 6.4e5])
S3, W3, G3 = np.meshgrid(Sg, Wg, Gg, indexing='ij')
fr = {mm: lam(rem[mm], s, w, g)(S3, W3, G3) for mm in rem}
frho = lam(rho, s, w, g)(S3, W3, G3)
for name, cs in sorted(COMPS.items()):
    Y = dlit('lit_Ynext_%s' % name[5]) if name.startswith('Kraw_') and name[5] == name[6] else 0.0
    v = sum(c * np.abs(fr[mm]) for mm, c in cs) + Y * np.abs(frho)
    rep(name, float(np.max(v)), 'Y=%g' % Y)
rep('C_eta', float(np.max(np.abs(lam(ceta, s, w, g)(S3, W3, G3)))))
S2, W2 = np.meshgrid(Sg, Wg, indexing='ij')
rep('L_max', float(np.max(np.abs(lam(Lx.subs(g, gU), s, w)(S2, W2)))))
xi = lam(XiIn.subs(g, gU), s, w)(S2, W2)
rep('R_ratio', float(np.max(xi.max(axis=0) / xi.min(axis=0))))

# ---------------- launch (b), mismatch, forcing, K3
def Wn(x): return 1 / (np.exp(-4 * (x + 0.3)) + 1 + np.exp(4 * (x - math.log(1.5) - 0.3)))
def Dn(x, gg=gU): return 1 + gg * np.exp(-4 * x)
def phn(x): return np.exp(0.001 * np.exp(-x))
Y = np.linspace(28, 350, 200001)
rep('CA_D', float(np.max(Wn(np.log(Y / 56)) * Dn(np.log(Y)) * phn(np.log(Y)) * Y / 28)))
ser = sum(Wn(math.log(350 / 56) + i * math.log(1.5)) for i in range(400))
rep('qD', Dn(math.log(350)) * phn(math.log(350)) * ser / 0.73492)
pE = 1.0246; cU = 1.3056; abar = 2.140390000000001e-7; betabar = 2.354880000000001e-9; DL = 3.2224577463e-6; al1 = 1.5e-4
cdU = cU * (betabar + DL * al1 + pE * abar * al1) / (pE * (0.25 - abar))
I, _ = integrate.quad(lambda x: Wn(x - math.log(56)) * Dn(x) * phn(x) * math.exp(2 * pE * x), math.log(28), math.log(350), epsabs=0, epsrel=1e-12, limit=200)
for j in range(3):
    rep('Delta_in_%d' % j, pE ** (2 * j) * cdU ** 2 * I)
    rep('deltaU_%d' % j, (pE ** j * cdU * 56 ** pE) ** 2 * math.log(2))
IW, _ = integrate.quad(lambda x: Wn(x) * math.exp(-2 * x), -60, 60, epsabs=0, epsrel=1e-12, limit=400)
rep('int_W_em2s', IW); rep('exp_0p6', math.exp(0.6))
aU = 1 / (1 + U ** 2) ** 2; bU = -3 * U / (1 + U ** 2) ** 3
Phi = aU * (pE ** 2 - pE) * U + bU * pE ** 2 * U ** 2
def Dsub(c, F): return sp.together(pE * U * sp.diff(F, U) - c * F)
F0 = Dsub(2, Dsub(3, Phi))
Ug = np.linspace(1e-7, 0.1, 100001)
for j in range(3):
    Fj = F0
    for _ in range(j): Fj = Dsub(4, Fj)
    rep('cprime_%d' % j, float(np.max(np.abs(lam(sp.simplify(Fj / U), U)(Ug)))))
rep('U1_84', cU * al1 * 84 ** pE)
for m in re.finditer(r'\n  (U1_c(\w+?)_(\w+)) : Q\.', src):
    bb = float(eval(m.group(3).replace('o', '/'))); rep(m.group(1), cU * al1 * (1.5 * bb) ** pE)
rep('pU1_3795', pE * cU * al1 * 379.5 ** pE)
json.dump(OUT, open(sys.argv[1], 'w'), indent=1)
print('n', len(OUT), 'max ratio', max(o['ratio'] for o in OUT), 'above', [o['field'] for o in OUT if o['ratio'] > 1])
