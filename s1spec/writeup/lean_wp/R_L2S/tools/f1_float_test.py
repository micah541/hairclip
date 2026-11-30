#!/usr/bin/env python3
"""R_L2S F-1: float sanity test (NOT a certificate) of the cross-term bound, abar = 1:
 2 int wA e^-s |z1 z2| <= (1/14) int wA z2^2 + (4/19) int_ramp wA z2^2 + (1/14 + 15/(19 ln2)) int_ramp wA z1^2,  z2 = z1'."""
import numpy as np, math
rng = np.random.default_rng(0)
lo, hi, l28, l350 = math.log(14), math.log(700), math.log(28), math.log(350)
s = np.linspace(lo, hi, 400001); ds = s[1] - s[0]
S = lambda t: (lambda u: 10*u**3 - 15*u**4 + 6*u**5)(np.clip(t, 0, 1))
eta = S((s - lo)/math.log(2))*(1 - S((s - l350)/math.log(2))); wA = 28*np.exp(-s)*eta**2
ramp = s <= l28
I = lambda f: float(np.sum((f[1:] + f[:-1])/2)*ds)
worst = 0
def test(z1, z2):
    L = 2*I(wA*np.exp(-s)*np.abs(z1*z2)); R = I(wA*z2**2)/14 + 4/19*I(wA*z2**2*ramp) + (1/14 + 15/(19*math.log(2)))*I(wA*z1**2*ramp)
    return L/R if R > 0 else 0
cases = []
for lam in (0.01, 0.1, 0.5, 1, 2, 3, 5, -0.5, -2):
    cases.append((np.exp(lam*(s - l28)), lam*np.exp(lam*(s - l28))))
for c in (l28 + 1e-3, l28 + 0.05, 3.5, 4.5, 5.5, 6.2):
    for wd in (0.01, 0.1, 0.5):
        z1 = np.tanh((s - c)/wd); cases.append((z1, (1 - z1**2)/wd)); z1b = 1/(1 + np.exp(-(s - c)/wd)); cases.append((z1b, z1b*(1 - z1b)/wd))
        g = np.exp(-((s - c)/wd)**2); cases.append((g, -2*(s - c)/wd**2*g)); cases.append((1 + 0*s + 0.01*g, 0.01*(-2*(s - c)/wd**2*g)))
for _ in range(300):
    K = rng.integers(1, 12); a = rng.normal(size=K); b = rng.normal(size=K); k = rng.integers(0, 40, size=K)*rng.uniform(0.2, 3)
    z1 = sum(a[i]*np.cos(k[i]*s) + b[i]*np.sin(k[i]*s) for i in range(K)) + rng.normal()*3
    z2 = sum(-a[i]*k[i]*np.sin(k[i]*s) + b[i]*k[i]*np.cos(k[i]*s) for i in range(K))
    cases.append((z1, z2))
r = [test(*c) for c in cases]
print('cases', len(r), 'max LHS/RHS', max(r)); assert max(r) < 1
