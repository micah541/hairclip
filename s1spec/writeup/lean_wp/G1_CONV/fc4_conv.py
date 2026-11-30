"""FC-4 (DESIGN_D1 §6) for gate G1: float test of the SHAPE of ConvRampStatement (SAD1/ConvStatement.lean).
[est] floats only (numpy, trapezoid on a fine grid); nothing here is certified.  Read-only w.r.t. the proof tree.

Synthetic data: w' (explicit), d (explicit), chart Y(sigma) = sigma + e(sigma), chart terms chi_k and beta_22, beta_32, beta_33
(explicit functions), z_k o Y DEFINED by the identity ChartIdAt.  All "literals" of the statement (rho, dW, X, beta sups, G, tab)
are replaced by the exact (float) sups / integrals of the synthetic data, so the test probes the formula
   int_ramp F z_k^2 ds <= (1+eta) convW + (1+1/eta) convD      (checked at the optimal eta: (sqrt convW + sqrt convD)^2)
term by term.  Two configurations:
  'lean'   : shift c = yShift, slivers ws = 2^-19, |e| <= 1e-6            (the statement's geometry)
  'stress' : shift c = 0 (zeta < 1 on sigma < 16.25, 1/zeta up to ~2), ws = 0.5, |e| ~ 0.3  (same formula, large chart and sliver)
Negative controls (stress): G := 0;  Bell := 1;  rho := 0;  beta := 0;  X := 0.   usage: nice -n 19 python3 -I -B fc4_conv.py
"""
import sys, json, math, hashlib
import numpy as np
rng = np.random.default_rng(20261127)
STIR = {0: {0: 1}, 1: {1: 1}, 2: {1: 1, 2: 1}, 3: {1: 1, 2: 3, 3: 1}}; BELL = {0: 1, 1: 1, 2: 2, 3: 5}
P7 = np.polynomial.Polynomial([0, 0, 0, 0, 35, -84, 70, -20])
def zeta_d(x, m):      # zeta^(m), zeta = S7((x - 10.25)/6), x in (10.25, 57)
    return np.where(x < 16.25, P7.deriv(m)((np.minimum(x, 16.25) - 10.25)/6)/6**m if m else P7((np.minimum(x, 16.25) - 10.25)/6), 1.0 if m == 0 else 0.0)
def ginv_d(x, m):      # (1/zeta)^(m) by the quotient rule
    z0, z1, z2, z3 = (zeta_d(x, i) for i in range(4))
    return [1/z0, -z1/z0**2, 2*z1**2/z0**3 - z2/z0**2, -6*z1**3/z0**4 + 6*z1*z2/z0**3 - z3/z0**2][m]
class Trig:            # sum_j A_j cos(k_j x + p_j), exact derivatives
    def __init__(self, amp, lo, hi, n=3): self.A = amp*rng.normal(size=n); self.k = rng.uniform(lo, hi, n); self.p = rng.uniform(0, 6.28, n)
    def d(self, x, m): return sum(A*k**m*np.cos(k*x + p + m*np.pi/2) for A, k, p in zip(self.A, self.k, self.p))
W = lambda x: (1 + x*x)**-2
trap = lambda f, x: float(np.sum((f[1:] + f[:-1])*np.diff(x))/2)
def Dk(der, sig, k):   # (sigma d/dsigma)^k from the x-derivatives der[m]
    return sum(c*sig**m*der[m] for m, c in STIR[k].items())

def trial(cfg, ctrl=None):
    c, ws, e0 = cfg['c'], cfg['ws'], cfg['e0']
    # ---- synthetic functions (sympy -> numpy), derivatives exact
    wpf = Trig(1.0, 0.3, 2.0); WP = [lambda x, m=m: wpf.d(x, m) for m in range(4)]                # w'(x)
    ddf = Trig(cfg['damp'], 0.2, 1.5); DD = [lambda x, m=m: ddf.d(x, m) for m in range(4)]        # d(sigma)
    eff = Trig(e0/3, 0.3, 1.0, 1); eff.A = np.array([e0]); EF = [lambda x, m=m: eff.d(x, m) for m in range(2)]
    chf = [Trig(cfg['camp'], 0.2, 2.0) for k in range(4)]; CH = [lambda x, k=k: chf[k].d(x, 0) for k in range(4)]
    bef = {kk: Trig(cfg['bamp'], 0.2, 2.0) for kk in ('22', '32', '33')}; BE = {kk: (lambda x, kk=kk: bef[kk].d(x, 0)) for kk in bef}
    a = rng.uniform(0, 6); Ff = lambda y: y**-a*(1 + 0.8*np.sin(rng_ph + 0.9*y)); rng_ph = rng.uniform(0, 6.28)
    # ---- sigma grid on the chart range, the sub-interval Y^{-1}([14, 28])
    sig = np.linspace(14 - ws, 28 + ws, cfg['n']); Y = sig + EF[0](sig); dY = 1 + EF[1](sig); assert dY.min() > 0
    assert Y[0] <= 14 and Y[-1] >= 28
    x = sig + c
    wpd = [WP[m](x) for m in range(4)]
    v = [sum(math.comb(m, i)*zeta_d(x, i)*wpd[m - i] for i in range(m + 1)) for m in range(4)]   # (zeta w')^(m)
    Dw = [Dk(wpd, sig, k) for k in range(4)]; Dd = [Dk([DD[m](sig) for m in range(4)], sig, k) for k in range(4)]
    chi = [CH[k](sig) for k in range(4)]; b22, b32, b33 = BE['22'](sig), BE['32'](sig), BE['33'](sig)
    if ctrl == 'beta0': pass
    z = [Dw[0] + Dd[0] + chi[0], Dw[1] + Dd[1] + chi[1], Dw[2] + Dd[2] + chi[2] + b22*Dw[2], Dw[3] + Dd[3] + chi[3] + b32*Dw[2] + b33*Dw[3]]
    inn = (Y >= 14) & (Y <= 28)
    # ---- the "literals"
    rho = max(0.0, max(float(np.max(dY*(sig/Y)**(2*m)*W(Y + c)/W(x))) for m in range(4)) - 1)
    dW = [trap(W(x)*DD[m](sig)**2, sig) for m in range(4)]; XR = [trap(W(x)*chi[k]**2, sig) for k in range(4)]
    bk = {2: {2: float(np.max(abs(b22)))}, 3: {2: float(np.max(abs(b32))), 3: float(np.max(abs(b33)))}, 0: {}, 1: {}}
    gd = [ginv_d(x, m) for m in range(4)]
    G = [float(np.max(abs(Dk(gd, sig, i) - (1 if i == 0 else 0)))) for i in range(4)]
    xv = np.linspace(10.25 + 1e-9, max(30.25, 28 + ws + c), 200001)                                # VSq restricted to [10.25, 30.25] (<= true VSq)
    wv = [WP[m](xv) for m in range(4)]
    V2 = [trap(W(xv)*sum(math.comb(m, i)*zeta_d(xv, i)*wv[m - i] for i in range(m + 1))**2, xv) for m in range(4)]
    yg = np.linspace(14, 28, 200001); Fy = Ff(yg); assert Fy.min() >= 0
    tab = [float(np.max(Fy*yg**(2*m - 1)/W(yg + c))) for m in range(4)]
    if ctrl == 'G0': G = [0.0]*4
    if ctrl == 'rho0': rho = 0.0
    if ctrl == 'beta0': bk = {0: {}, 1: {}, 2: {}, 3: {}}
    if ctrl == 'X0': XR = [0.0]*4
    bell = (lambda k: 1) if ctrl == 'bell1' else (lambda k: BELL[k])
    def base(k, J): return tab[0]*J[0] if k == 0 else bell(k)*sum(STIR[k][m]*tab[m]*J[m] for m in STIR[k])
    def convK(k): return (math.sqrt(base(k, V2)) + sum(math.comb(k, i)*G[i]*math.sqrt(base(k - i, V2)) for i in range(k + 1)))**2
    def convW(k): return (1 + rho)*(math.sqrt(convK(k)) + sum(b*math.sqrt(convK(i)) for i, b in bk[k].items()))**2
    def convD(k): return (1 + rho)*(math.sqrt(base(k, dW)) + math.sqrt(tab[0]*XR[k]))**2
    out = []
    for k in range(4):
        integrand = np.where(inn, Ff(np.clip(Y, 14, 28))*z[k]**2*dY/Y, 0.0)                      # ds = Y'/Y dsigma
        lhs = trap(integrand, sig); rhs = (math.sqrt(convW(k)) + math.sqrt(convD(k)))**2
        out.append(rhs/lhs)
    return out

CFGS = dict(lean=dict(c=2.2490776515, ws=2.0**-19, e0=1e-6, n=400001, damp=0.3, camp=0.05, bamp=0.02),
            stress=dict(c=0.0, ws=0.5, e0=0.3, n=300001, damp=0.5, camp=0.3, bamp=0.2))
if __name__ == '__main__':
    res = {}
    for name, cfg, nt in (('lean', CFGS['lean'], 12), ('stress', CFGS['stress'], 40)):
        r = np.array([trial(cfg) for _ in range(nt)]); res[name] = dict(trials=nt, min_ratio_by_k=r.min(axis=0).tolist(), median_by_k=np.median(r, axis=0).tolist())
        print(name, 'min RHS/LHS by k', ['%.4f' % v for v in r.min(axis=0)], 'median', ['%.3f' % v for v in np.median(r, axis=0)], flush=True)
    for ctrl in ('G0', 'bell1', 'rho0', 'beta0', 'X0'):
        r = np.array([trial(CFGS['stress'], ctrl) for _ in range(40)]); res['ctrl_' + ctrl] = dict(min_ratio_by_k=r.min(axis=0).tolist(), violations=int((r < 1).sum()))
        print('control', ctrl, 'min RHS/LHS by k', ['%.4f' % v for v in r.min(axis=0)], 'violations', int((r < 1).sum()), '/', r.size, flush=True)
    res['label'] = 'est (float test, not certified)'; res['script_sha256'] = hashlib.sha256(open(__file__, 'rb').read()).hexdigest()
    json.dump(res, open(__file__.replace('.py', '.json'), 'w'), indent=1)
