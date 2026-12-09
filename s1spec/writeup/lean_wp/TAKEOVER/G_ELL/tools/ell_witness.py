"""G_ELL gate: ellipse-sup rows at SA.peak with exact rational AM-GM / Lagrange witnesses (RampSupNum style).

Rows (Lean formulas read verbatim from the repo, literals parsed as exact decimals):
  AB  : (CAB0+CAB0_dlead+MAB*al)*A + QAB*(A+W1+B)^2 + PHIAB*Fn(al) + stripABR2  <= SA.abar      (ModM.modBoundsR2_2)
  BETA: (BETA0+BETA0_dlead+BETA1*al)*A + QB*(A+W1+B)^2 + BETAF*Fn(al) + stripBR2 <= SA.betabar  (ModM.modBoundsR2_2)
  IR1 : W1*K*(PHX*W1 + 2B) <= (0.9e-3)^2, K <= 30300 (sset1 at KR16/K12; qB1c row [10.25,16.25], c' = 0.9)
  IR0 : A*K*(PHX*A + 2W1)  <= (0.9e-3)^2 (sset0)
on the region  A,W1,B >= 0, W1^2 <= A*B + c1*A^2 (EI.interp), A^2 + eps*B^2 <= peak^2 (Lam <= peak^2), al <= 3/20000.

Lean-shaped proof of AB/BETA (all side conditions are exact rational inequalities, checked here with Fraction):
  (1) 2(A+B)W1 <= s(A+B)^2 + W1^2/s           [AM-GM, s>0]
  (2) (A+W1+B)^2 <= (1+s)(A+B)^2 + (1+1/s)(A*B + c1*A^2)
  (3) L*A <= L/(2u)*A^2 + L*u/2                 [AM-GM, u>0, L>=0]
  (4) a A^2 + b A B + d B^2 <= lam(A^2+eps B^2) [quad_le_lam: a<lam, b^2 <= 4(lam-a)(lam eps-d)]
      a = Q((1+s)+(1+1/s)c1) + L/(2u), b = Q(2(1+s)+(1+1/s)), d = Q(1+s)
  bound = lam*peak^2 + L*u/2 + K0 <= target,  L = c0 + c_al*al, K0 = Fcoef*Fn(al) + strip.
IR rows use RampSupNum.row_u / row_v verbatim (t, lam).
"""
from fractions import Fraction as F
import mpmath as mp, re, json, hashlib, sys, os
mp.mp.dps = 50
ROOT = '/mnt/c/Users/micahw/hairclip/lean/CWFlow/Hairclip'
srcs = {k: ROOT + '/' + v for k, v in dict(EIC='EIS/Const.lean', MODC='ModM/Const.lean', SAC='SA/Consts.lean',
        DEFSE='DefsEnergy.lean', HO='HandOff.lean', EXP='ModM/Exports2.lean', BSI='Glue/BootstrapInst.lean',
        TBN='Glue/TipBoxNum.lean', DS='EIS/DerivedSups.lean', EXPR='EIS/Expr.lean').items()}
txt = {k: open(p, encoding='utf-8').read() for k, p in srcs.items()}
sha = {p: hashlib.sha256(open(p, 'rb').read()).hexdigest() for p in srcs.values()}

def lit(key, name, sep=':='):
    m = re.search(r'^\s*(?:def\s+)?%s\s*(?::\s*ℝ\s*)?%s\s*([-0-9.eE/ ]+?)\s*(?:--.*)?$' % (re.escape(name), sep), txt[key], re.M)
    if not m:
        raise SystemExit('literal not found: %s %s' % (key, name))
    s = m.group(1).strip()
    if '/' in s:
        n, d = s.split('/')
        return F(int(n.strip()), int(d.strip())), s
    return F(s), s

C = {}
for n in ['CAB0', 'CAB0_dlead', 'MAB', 'QAB', 'PHIAB', 'BETA0', 'BETA0_dlead', 'BETA1', 'QB', 'BETAF',
          'FN0', 'FN1', 'C3', 'c1', 'PHX', 'K12']:
    C[n] = lit('EIC', n)
for n in ['stripBR2', 'stripABR2']:
    vals = re.findall(r'^\s*%s\s*:=\s*([-0-9.eE]+)' % n, txt['MODC'], re.M)
    assert len(vals) == 1, (n, vals)
    C[n] = (F(vals[0]), vals[0])
for n in ['peak', 'abar', 'betabar']:
    C[n] = lit('SAC', n)
C['epsE'] = lit('DEFSE', 'epsE')
C['alpha1'] = lit('HO', 'alpha1')
# sanity: the formulas we model appear verbatim in the Lean sources
assert 'eiC.CAB0 + eiC.CAB0_dlead + eiC.MAB * |α|) * (normsOf S w).A' in txt['EXP']
assert '+ eiC.QAB * Qs (normsOf S w) + eiC.PHIAB * Fn eiC |α| + modC.stripABR2' in txt['EXP']
assert '(eiC.BETA0 + eiC.BETA0_dlead + eiC.BETA1 * |α|) * (normsOf S w).A + eiC.QB * Qs (normsOf S w)' in txt['EXP']
assert '+ eiC.BETAF * Fn eiC |α| + modC.stripBR2' in txt['EXP']
assert 'def Fn : ℝ := C.FN0 * al + C.FN1 * al ^ 2 + C.C3 * al ^ 3' in txt['EXPR']
assert 'def Qs : ℝ := (N.A + N.W1 + N.B) ^ 2' in txt['EXPR']
assert '(normsOf S w).W1 ≤ Real.sqrt ((normsOf S w).A * ((normsOf S w).B + C.c1 * (normsOf S w).A))' in txt['DS']
assert 'def energyE (S : Shrinker) (w : ℝ → ℝ) : ℝ := shapeRhoSq S w 0 + epsE * shapeRhoSq S w 2' in txt['DEFSE']
assert "| .b1c => 0.9" in txt['BSI'] and "| .f2 => 0.5" in txt['BSI']
assert "max (supR (Icc (10.25 : ℝ) 16.25) fun x => max |w x| |wD1 w x| / 1e-3)" in txt['BSI']
assert 'def sset0 (K : ℝ) : ℝ := Real.sqrt (N.A * (K * (C.PHX * N.A + 2 * N.W1)))' in txt['DS']
assert 'def sset1 (K : ℝ) : ℝ := Real.sqrt (N.W1 * (K * (C.PHX * N.W1 + 2 * N.B)))' in txt['DS']
assert 'S0r := max (sset0 C N C.K12) (sset0 C N KR16)' in txt['DS'] and 'S1r := max (sset1 C N C.K12) (sset1 C N KR16)' in txt['DS']
assert 'theorem tipNum_KR16_le : KR16 ≤ 30300' in txt['TBN']

v = {k: x[0] for k, x in C.items()}
al = v['alpha1']; assert al == F(3, 20000)
eps = v['epsE']; assert eps == F(1, 100000)
R2 = v['peak'] ** 2
c1 = v['c1']
Fn = v['FN0'] * al + v['FN1'] * al ** 2 + v['C3'] * al ** 3

def m(x): return mp.mpf(x.numerator) / x.denominator

rows = {
    'AB': dict(c0=v['CAB0'] + v['CAB0_dlead'], cal=v['MAB'], Q=v['QAB'], Fc=v['PHIAB'], strip=v['stripABR2'], T=v['abar']),
    'BETA': dict(c0=v['BETA0'] + v['BETA0_dlead'], cal=v['BETA1'], Q=v['QB'], Fc=v['BETAF'], strip=v['stripBR2'], T=v['betabar']),
}

def f_true(r, A, B):
    """the Lean RHS at (A, W1max, B) (W1 = its interpolation max), al = alpha1 (monotone)."""
    A = max(A, mp.mpf(0))
    W1 = mp.sqrt(A * (B + m(c1) * A))
    L = m(r['c0'] + r['cal'] * al)
    return L * A + m(r['Q']) * (A + W1 + B) ** 2 + m(r['Fc'] * Fn + r['strip'])

def true_sup(r):
    R = mp.sqrt(m(R2)); se = mp.sqrt(m(eps))
    g = lambda th: f_true(r, R * mp.cos(th), R * mp.sin(th) / se)
    best = max((g(mp.pi / 2 * i / 4000), i) for i in range(4001))
    i = best[1]; lo = mp.pi / 2 * max(i - 1, 0) / 4000; hi = mp.pi / 2 * min(i + 1, 4000) / 4000
    for _ in range(200):
        a1 = lo + (hi - lo) / 3; a2 = hi - (hi - lo) / 3
        if g(a1) < g(a2): lo = a1
        else: hi = a2
    th = (lo + hi) / 2
    box = f_true(r, R, R / se)
    return g(th), th, box

def lam_min(a, b, d):
    a, b, d, e = m(a), m(b), m(d), m(eps)
    A_ = e; B_ = -(a * e + d); C_ = a * d - b * b / 4
    return (-B_ + mp.sqrt(B_ * B_ - 4 * A_ * C_)) / (2 * A_)

def form(r, s, u):
    L = r['c0'] + r['cal'] * al; Q = r['Q']
    a = Q * ((1 + s) + (1 + 1 / s) * c1) + L / (2 * u)
    b = Q * (2 * (1 + s) + (1 + 1 / s))
    d = Q * (1 + s)
    return L, a, b, d

def bound_mp(r, s, u):
    L, a, b, d = form(r, s, u)
    lam = lam_min(a, b, d)
    return lam * m(R2) + m(L) * m(u) / 2 + m(r['Fc'] * Fn + r['strip'])

def optimise(r):
    # coordinates: log s, log u ; Nelder-Mead-ish coordinate search on mp floats
    R = mp.sqrt(m(R2))
    x = [mp.mpf(0), mp.log(R)]
    fx = lambda z: bound_mp(r, F(mp.nstr(mp.e ** z[0], 20)), F(mp.nstr(mp.e ** z[1], 20)))
    best = fx(x); step = mp.mpf(1)
    while step > mp.mpf('1e-7'):
        imp = False
        for i in range(2):
            for sg in (1, -1):
                y = list(x); y[i] += sg * step
                fy = fx(y)
                if fy < best: x, best, imp = y, fy, True
        if not imp: step /= 2
    return mp.e ** x[0], mp.e ** x[1], best

def rat(x, digits):
    return F(mp.nstr(x, digits))

out = {'sources_sha256': sha, 'literals': {k: x[1] for k, x in C.items()}, 'rows': {}}
for name, r in rows.items():
    sup, th, box = true_sup(r)
    s_, u_, bopt = optimise(r)
    s = rat(s_, 4); u = rat(u_, 4)
    L, a, b, d = form(r, s, u)
    lam = F(mp.nstr(lam_min(a, b, d) * (1 + mp.mpf('1e-5')), 6), 1) if False else None
    lam0 = lam_min(a, b, d)
    # round lam up to 5 significant digits
    e10 = int(mp.floor(mp.log10(lam0))) - 4
    lam = F(int(mp.ceil(lam0 / mp.mpf(10) ** e10))) * (F(10) ** e10)
    checks = {
        's>0': s > 0, 'u>0': u > 0, 'L>=0': L >= 0, 'Q>=0': r['Q'] >= 0, 'lam>=0': lam >= 0,
        'a<lam': a < lam,
        'disc': b * b <= 4 * (lam - a) * (lam * eps - d),
        'Fn,strip>=0': Fn >= 0 and r['strip'] >= 0 and r['Fc'] >= 0,
    }
    bound = lam * R2 + L * u / 2 + r['Fc'] * Fn + r['strip']
    checks['bound<=T'] = bound <= r['T']
    out['rows'][name] = dict(
        target=float(r['T']), witness=dict(s=str(s), u=str(u), lam=str(lam)),
        a=str(a), b=str(b), d=str(d), L=str(L), K0=float(r['Fc'] * Fn + r['strip']),
        bound_exact=str(bound), bound=float(bound), room_ratio=float(r['T'] / bound), room_rel=float(1 - bound / r['T']),
        disc_slack=float(4 * (lam - a) * (lam * eps - d) / (b * b) - 1),
        est_joint_sup=float(sup), est_theta=float(th), est_box_form=float(box),
        est_box_over_T=float(box / m(r['T'])), est_joint_over_T=float(sup / m(r['T'])),
        witness_over_joint=float(m(bound) / sup),
        checks={k: bool(x) for k, x in checks.items()}, PASS=all(checks.values()))

# ---- IR rows (RampSupNum.row_u / row_v, K = 30300 >= KR16, K12) ----
T = F(9, 10000)   # 0.9 * 1e-3
K = F(30300); PHX = v['PHX']
assert v['K12'] <= K
def lam_rowv(t):
    a = K * (PHX + t) * c1; b = K * (PHX + t); d = K / t
    return a, b, d
def lam_rowu(t):
    a = K * (PHX + 1 / t + t * c1); b = K * t; d = F(0)
    return a, b, d
def best_t(fn):
    bt = None
    for k in range(-600, 601):
        t = mp.e ** (mp.mpf(k) / 60)
        lm = lam_min(*fn(F(mp.nstr(t, 20))))
        if bt is None or lm < bt[0]: bt = (lm, t)
    return bt[1]
def est_ir(kind):
    R = mp.sqrt(m(R2)); se = mp.sqrt(m(eps)); best = 0
    for i in range(20001):
        th = mp.pi / 2 * i / 20000
        A = max(R * mp.cos(th), mp.mpf(0)); B = R * mp.sin(th) / se; W1 = mp.sqrt(A * (B + m(c1) * A))
        val = W1 * m(K) * (m(PHX) * W1 + 2 * B) if kind == 'IR1' else A * m(K) * (m(PHX) * A + 2 * W1)
        best = max(best, val)
    return best
for name, fn, kind in (('IR1', lam_rowv, 'v'), ('IR0', lam_rowu, 'u')):
    t = rat(best_t(fn), 4)
    a, b, d = fn(t)
    lam0 = lam_min(a, b, d)
    e10 = int(mp.floor(mp.log10(lam0))) - 4
    lam = F(int(mp.ceil(lam0 / mp.mpf(10) ** e10))) * (F(10) ** e10)
    checks = {'t>0': t > 0, 'a<lam': a < lam, 'disc': b * b <= 4 * (lam - a) * (lam * eps - d), 'lam>=0': lam >= 0,
              'K12<=K': v['K12'] <= K, 'PHX>=0': PHX >= 0}
    bnd = lam * R2
    checks['lam R2 <= T^2'] = bnd <= T * T
    sup = est_ir(name)
    out['rows'][name] = dict(target_sq=float(T * T), target=float(T), witness=dict(t=str(t), lam=str(lam)),
        bound_sq=float(bnd), bound=float(mp.sqrt(m(bnd))), room_ratio=float(m(T) / mp.sqrt(m(bnd))),
        ratio_vs_1e3=float(mp.sqrt(m(bnd)) / mp.mpf('1e-3')),
        est_joint_sup=float(mp.sqrt(sup)), witness_over_joint=float(mp.sqrt(m(bnd)) / mp.sqrt(sup)),
        disc_slack=float(4 * (lam - a) * (lam * eps - d) / (b * b) - 1),
        checks={k: bool(x) for k, x in checks.items()}, PASS=all(checks.values()))

out['ALL_PASS'] = all(r['PASS'] for r in out['rows'].values())
os.makedirs(sys.argv[1], exist_ok=True)
json.dump(out, open(os.path.join(sys.argv[1], 'g_ell.json'), 'w'), indent=1)
print(json.dumps({k: {kk: r[kk] for kk in r if kk in ('PASS', 'witness', 'bound', 'room_ratio', 'est_joint_sup', 'est_box_form', 'target', 'ratio_vs_1e3', 'witness_over_joint')} for k, r in out['rows'].items()}, indent=1))
print('ALL_PASS', out['ALL_PASS'])
