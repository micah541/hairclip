#!/usr/bin/env python3
"""WP20P: the strip-commutator divergence identity for E0_comm (sympy, exact).
(Σ_j coef_j f_j)·c0·f0 = A f0² + B f1² + Dw(G),  Dw(e) = De − P1 e  ((ρe)'/ρ),  A, B = coup_common.AB_poly(5).
Prints G and checks: identity exact; G has no c4, P3, P4, f3; every monomial of G has a factor c1, c2 or c3."""
import sympy as sp, sys
sys.path.insert(0, '/home/claude/s1spec/step3nl_v4c/agent_coup')
cs = sp.symbols('c0:6'); Ps = sp.symbols('P1:6'); k, m, p, q = sp.symbols('k m p q')
fs = sp.symbols('f0:6')
rules = {**{cs[i]: cs[i+1] for i in range(5)}, **{Ps[i]: Ps[i+1] for i in range(4)},
         k: m, m: p/4, p: -k*q, q: 1 + k*p, **{fs[i]: fs[i+1] for i in range(5)}}
def D(e): return sp.expand(sum(sp.diff(e, v)*r for v, r in rules.items() if e.has(v)))
def Dw(e): return sp.expand(D(e) - Ps[0]*e)
c0, c1, c2, c3, c4 = cs[:5]
coef = [c4 + k**2*c2 + (5*k*m + q/4)*c1, 4*c3 + 2*k**2*c1, 6*c2, 4*c1]
E = sp.expand(sum(coef[j]*fs[j] for j in range(4))*c0*fs[0])
# recursive IBP on monomials g f_i f_j
flux = 0; resid = 0
work = []
P = sp.Poly(E, *fs[:4])
for mon, cf in P.terms():
    idx = [i for i, e in enumerate(mon) for _ in range(e)]
    work.append((sp.expand(cf), idx[0], idx[1]))
while work:
    g, i, j = work.pop()
    if g == 0: continue
    if j == i or (i == 0 and j == 1 and False):
        resid += g*fs[i]*fs[j]; continue
    if j == i + 1:
        flux += g*fs[i]**2/2; work.append((-Dw(g)/2, i, i)); continue
    flux += g*fs[i]*fs[j-1]; work.append((-Dw(g), i, j-1)); work.append((-g, i+1, j-1))
flux = sp.expand(flux); resid = sp.expand(resid)
# merge: f1 f1, f0 f0 remain
import coup_common as CC
A, B = CC.AB_poly(5)
# map coup_common symbols to ours by name
sub = {s: sp.Symbol(s.name) for s in (A.free_symbols | B.free_symbols)}
A = A.xreplace(sub); B = B.xreplace(sub)
chk = sp.expand(resid - A*fs[0]**2 - B*fs[1]**2)
ok1 = chk == 0
ok2 = sp.expand(E - resid - Dw(flux)) == 0
ok3 = not any(flux.has(s) for s in (c4, Ps[2], Ps[3], fs[3], cs[5]))
ok4 = sp.expand(flux.subs({c1: 0, c2: 0, c3: 0})) == 0
print('identity resid = A f0^2 + B f1^2 :', ok1)
print('E = resid + Dw(G)               :', ok2)
print('G free of c4, P3, P4, f3        :', ok3)
print('G vanishes at c1=c2=c3=0        :', ok4)
print('G =', flux)
print('A_terms', len(sp.Add.make_args(A)), 'B =', B)
sys.exit(0 if (ok1 and ok2 and ok3 and ok4) else 1)
