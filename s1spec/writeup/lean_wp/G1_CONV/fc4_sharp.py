"""FC-4, second part (gate G1): NEAR-SHARP float test of ConvRampStatement's right side, with negative controls.  [est] floats only.
fc4_conv.py (random data) passes with ratios 3-1000 and its controls never bite, so it cannot detect a wrong term.  Here the data are chosen
so that the inequality is nearly an equality:  F(y) = y^{1-2k} W(y + c)  (tab_k = 1),  w' a narrow Gaussian bump at x0 (top order dominates),
d = lam * w'(sigma + c),  chi_k = mu * D^k[w'(sigma + c)],  beta = constants,  chart Y = sigma + e0 sin(q sigma + ph).
Then LHS ~ (1 + lam + mu + beta)^2 V_k^2 and RHS ~ Bell_k (1 + rho)(...)^2: expected ratio ~ Bell_k (k = 0, 1: ~ 1).
Controls: G0 (bump inside zeta < 1), rho0, beta0, X0, dW0 (drop the d part), bell1.   usage: nice -n 19 python3 -I -B fc4_sharp.py"""
import json, math, hashlib
import numpy as np
rng = np.random.default_rng(1127)
STIR = {0: {0: 1}, 1: {1: 1}, 2: {1: 1, 2: 1}, 3: {1: 1, 2: 3, 3: 1}}; BELL = {0: 1, 1: 1, 2: 2, 3: 5}
P7 = np.polynomial.Polynomial([0, 0, 0, 0, 35, -84, 70, -20])
def zeta_d(x, m):
    return np.where(x < 16.25, P7.deriv(m)((np.minimum(x, 16.25) - 10.25)/6)/6**m if m else P7((np.minimum(x, 16.25) - 10.25)/6), 1.0 if m == 0 else 0.0)
def ginv_d(x, m):
    z0, z1, z2, z3 = (zeta_d(x, i) for i in range(4))
    return [1/z0, -z1/z0**2, 2*z1**2/z0**3 - z2/z0**2, -6*z1**3/z0**4 + 6*z1*z2/z0**3 - z3/z0**2][m]
W = lambda x: (1 + x*x)**-2
trap = lambda f, x: float(np.sum((f[1:] + f[:-1])*np.diff(x))/2)
Dk = lambda der, sig, k: sum(cc*sig**m*der[m] for m, cc in STIR[k].items())
def bump(x, x0, s, m):                                   # m-th derivative of exp(-((x - x0)/s)^2/2)
    t = (x - x0)/s; He = [1 + 0*t, t, t*t - 1, t**3 - 3*t][m]
    return (-1)**m*He*np.exp(-t*t/2)/s**m

def trial(c, ws, e0, k, x0, ctrl=None, n=120001):
    s = 0.12; lam, mu = rng.uniform(0.2, 1.0, 2); b22, b32, b33 = rng.uniform(0.05, 0.3, 3)
    q, ph = rng.uniform(0.3, 1.0), rng.uniform(0, 6.28)
    sig = np.linspace(14 - ws, 28 + ws, n); Y = sig + e0*np.sin(q*sig + ph); dY = 1 + e0*q*np.cos(q*sig + ph); assert dY.min() > 0 and Y[0] <= 14 and Y[-1] >= 28
    x = sig + c; wpd = [bump(x, x0, s, m) for m in range(4)]
    Dw = [Dk(wpd, sig, j) for j in range(4)]
    chi = [mu*Dw[j] for j in range(4)]
    z = [(1 + lam)*Dw[0] + chi[0], (1 + lam)*Dw[1] + chi[1], (1 + lam)*Dw[2] + chi[2] + b22*Dw[2], (1 + lam)*Dw[3] + chi[3] + b32*Dw[2] + b33*Dw[3]]
    F = lambda y: y**(1 - 2*k)*W(y + c)
    inn = (Y >= 14) & (Y <= 28)
    lhs = trap(np.where(inn, F(np.clip(Y, 14, 28))*z[k]**2*dY/Y, 0.0), sig)
    rho = max(0.0, max(float(np.max(dY*(sig/Y)**(2*m)*W(Y + c)/W(x))) for m in range(4)) - 1)
    dW = [trap(W(x)*(lam*wpd[m])**2, sig) for m in range(4)]; XR = [trap(W(x)*chi[j]**2, sig) for j in range(4)]
    bk = {0: {}, 1: {}, 2: {2: b22}, 3: {2: b32, 3: b33}}
    gd = [ginv_d(x, m) for m in range(4)]; G = [float(np.max(abs(Dk(gd, sig, i) - (1 if i == 0 else 0)))) for i in range(4)]
    xv = np.linspace(10.25 + 1e-9, 31.0, n); wv = [bump(xv, x0, s, m) for m in range(4)]
    V2 = [trap(W(xv)*sum(math.comb(m, i)*zeta_d(xv, i)*wv[m - i] for i in range(m + 1))**2, xv) for m in range(4)]
    yg = np.linspace(14, 28, 100001); tab = [float(np.max(F(yg)*yg**(2*m - 1)/W(yg + c))) for m in range(4)]
    if ctrl == 'G0': G = [0.0]*4
    if ctrl == 'rho0': rho = 0.0
    if ctrl == 'beta0': bk = {0: {}, 1: {}, 2: {}, 3: {}}
    if ctrl == 'X0': XR = [0.0]*4
    if ctrl == 'dW0': dW = [0.0]*4
    bell = (lambda j: 1) if ctrl == 'bell1' else (lambda j: BELL[j])
    base = lambda j, J: tab[0]*J[0] if j == 0 else bell(j)*sum(STIR[j][m]*tab[m]*J[m] for m in STIR[j])
    convK = lambda j: (math.sqrt(base(j, V2)) + sum(math.comb(j, i)*G[i]*math.sqrt(base(j - i, V2)) for i in range(j + 1)))**2
    convW = (1 + rho)*(math.sqrt(convK(k)) + sum(b*math.sqrt(convK(i)) for i, b in bk[k].items()))**2
    convD = (1 + rho)*(math.sqrt(base(k, dW)) + math.sqrt(tab[0]*XR[k]))**2
    return (math.sqrt(convW) + math.sqrt(convD))**2/lhs

if __name__ == '__main__':
    res = {}; NT = 10
    geos = dict(lean=(2.2490776515, 2.0**-19, 1e-6, (14.6, 15.4)),          # bump at sigma ~ 14.6-15.4: x in [16.85, 17.65], zeta = 1
                lean_sliver=(2.2490776515, 2.0**-19, 1e-6, (14.0003, 14.0006)),  # bump on the sliver x in [16.2491, 16.25] (s = 0.12 >> sliver: mostly outside)
                stress=(0.0, 0.5, 0.3, (17.5, 20.0)),                         # zeta = 1 at the bump; chart large
                stress_sliver=(0.0, 0.5, 0.3, (14.6, 15.2)))                  # c = 0: zeta(14.6) ~ 0.87, 1/zeta - 1 ~ 0.15
    for g, (c, ws, e0, (lo, hi)) in geos.items():
        for ctrl in (None, 'G0', 'rho0', 'beta0', 'X0', 'dW0', 'bell1'):
            r = np.array([[trial(c, ws, e0, k, rng.uniform(lo, hi) + c, ctrl) for k in range(4)] for _ in range(NT)])
            key = f'{g}/{ctrl or "statement"}'; res[key] = dict(min_ratio_by_k=r.min(axis=0).tolist(), violations_by_k=(r < 1).sum(axis=0).tolist())
            print('%-24s min RHS/LHS by k %s  violations by k %s of %d' % (key, ['%.8f' % v for v in r.min(axis=0)], (r < 1).sum(axis=0).tolist(), NT), flush=True)
    res['label'] = 'est (float test, not certified)'; res['script_sha256'] = hashlib.sha256(open(__file__, 'rb').read()).hexdigest()
    json.dump(res, open(__file__.replace('.py', '.json'), 'w'), indent=1)
