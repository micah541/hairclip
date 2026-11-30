#!/usr/bin/env python3
"""Cross-check: the Lean defs of CWFlow/Hairclip/LemmaO/Defs.lean (transcribed by hand below, in mpmath)
against lemmaO_v32_interval.consts (the certified script) for the v3.2 cone and far cases.
Estimated (floating, 60 digits); only checks that the transcription matches the script."""
import sys, json
from fractions import Fraction as F
from mpmath import mp, mpf, sqrt, findroot
mp.dps = 60
sys.path.insert(0, '/home/claude/s1spec/writeup/lemmaO_v32')
import lemmaO_v32_interval as S

def lean(X, M, K2, K3, w, Cs, t1):
    X, M, K2, K3, w = map(lambda q: mpf(q.numerator)/q.denominator, (X, M, K2, K3, w))
    rr = (mpf(16)/17)**3; aMin = (mpf(16)/17)**2
    A1 = rr; B0 = mpf(3)/4*rr; B1 = 3; CC1 = mpf(7)/2*rr; CC2 = mpf(5)/2*rr; CC3 = 19; CC4 = mpf(27)/2
    S1 = mpf(15)/8; S2 = 10/sqrt(3); S11 = mpf(10)/7
    wE = X-1-2*w; lam = sqrt(2*X); Z = S1/wE; Z2 = S2/wE**2; m = 2*wE; q = 12*Z**2+4*Z2; Zq = S1/w
    kappa = K3 + min(lam*M, K3); p1 = mpf(1)/4+M; k2 = K2+M; Gam = K3+lam*B0*K2**2
    rho0 = M*(1+CC2*K2)+B1*K2**3
    beta1 = 4*Z*k2*sqrt(m)+lam*A1*K2*k2+2*Z*A1*K2*p1*sqrt(m)+lam*CC2*K2*k2+2*Z*p1*CC2*K2*sqrt(m)
    gamma1 = 2*(Z**2+Z2)*p1*sqrt(m)*kappa+2*X*k2*rho0+2*Z*p1*rho0*m
    Lam1 = beta1**2/(2*aMin)+2*gamma1
    Ybar = lambda u: 2*Z*kappa+sqrt(kappa)*u**2
    omBar = lambda u: kappa*sqrt(kappa)*(sqrt(3*Z*kappa)+sqrt(sqrt(kappa))*u)
    nu0 = M+CC1*K2*(lam*M)+2*CC2*lam*M**2+CC3*K2**2*(lam*M+kappa)+lam*CC4*K2**4
    nuBar = lambda u: nu0+CC1*K2*Ybar(u)+2*CC2*omBar(u)
    f = lambda u: -aMin*u**8+(8*Z*Ybar(u)+q*kappa)*u**4+(u**4+8*Z*Ybar(u)+q*kappa)*nuBar(u)
    fmax = max(f(mpf(i)/2000*20) for i in range(2001))        # grid, display only
    Yc = 2*Zq*sqrt(Lam1)+sqrt(sqrt(Lam1*Cs)); ell = 2+2*w
    C1 = sqrt(min(sqrt(Lam1)*(Yc+Zq*sqrt(Lam1)), Lam1/ell+2*sqrt(Lam1)*Yc))
    C2 = sqrt(min(Yc*(sqrt(Cs)+Zq*Yc), Yc**2/ell+2*Yc*sqrt(Cs)))
    C0 = sqrt(2+w)*sqrt(Lam1)+mpf(1)/2*sqrt(2*S11/w)*Gam*sqrt(t1)
    return dict(kappa=kappa, Lambda1=Lam1, Cstar_grid=2*fmax, C1=C1, C2=C2, C0=C0)

out = {}
for name, X, M, K, w, t1 in (('cone X=3', F(3), F(12, 100), F(18, 100), F(271, 1000), 1.6001e-7),
                             ('far X=2', F(2), F(15, 100), F(3, 10), None, 6.134e-9)):
    if w is None:
        w = F(json.load(open('/home/claude/s1spec/writeup/lemmaO_v32/lemmaO_v32_consts.json'))['far_v32']['case']['w'])
    c = S.consts(X, M, K, K, w, t1=t1)
    Cs = mpf(float(c['Cstar'].mid()))
    L = lean(X, M, K, K, w, Cs, mpf(t1))
    row = {}
    for k in ('kappa', 'Lambda1', 'C1', 'C2', 'C0'):
        a = float(c[k].mid()); b = float(L[k]); row[k] = (a, b, abs(a-b)/abs(a))
    row['Cstar'] = (float(c['Cstar'].mid()), float(L['Cstar_grid']), None)
    out[name + f' w={w}'] = row
for k, v in out.items():
    print(k)
    for kk, (a, b, r) in v.items(): print(f'  {kk:8s} script {a:.10g}  lean-defs {b:.10g}  rel {r}')
