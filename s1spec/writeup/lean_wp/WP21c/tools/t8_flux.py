#!/usr/bin/env python3
"""WP-21c: level-2 transport identity (I5-I7 at level 2) as one flux identity.
LHS W*D2v*(A v1 + B v0); RHS W*[((3/2)A' + P1 A/2 + B) v2^2 + (A''+B') v1 v2 - B' v0 v3 + B' P1 v0 v2];
R = W[(v3 - P1 v2)(A v1 + B v0) - v2 (A' v1 + A v2 + B v1) + A v2^2/2]."""
import sympy as sp
v = sp.symbols('v0:5'); P1,P2 = sp.symbols('P1 P2'); W = sp.Symbol('W')
A,Ap,App,Bc,Bp,Bpp = sp.symbols('A Ap App B Bp Bpp')
rules = {W: -P1*W, P1: P2, A: Ap, Ap: App, Bc: Bp, Bp: Bpp, v[0]: v[1], v[1]: v[2], v[2]: v[3], v[3]: v[4]}
def D(e): return sp.expand(sum(sp.diff(e, s)*r for s, r in rules.items()))
D2v = v[4] - 2*P1*v[3] + (P1**2 - P2)*v[2]
lhs = W*D2v*(A*v[1] + Bc*v[0])
rhs = W*((sp.Rational(3,2)*Ap + P1*A/2 + Bc)*v[2]**2 + (App + Bp)*v[1]*v[2] - Bp*v[0]*v[3] + Bp*P1*v[0]*v[2])
R = W*((v[3] - P1*v[2])*(A*v[1] + Bc*v[0]) - v[2]*(Ap*v[1] + A*v[2] + Bc*v[1]) + A*v[2]**2/2)
print('T8 residual:', sp.expand(lhs - rhs - D(R)))
print('uses Bpp:', Bpp in sp.expand(D(R)).free_symbols)
# energy V2 flux: R = W v2 q1 - W (v3 - P1 v2) q, q' = q1, q1' = q2
q,q1,q2 = sp.symbols('q q1 q2')
rules2 = {W: -P1*W, P1: P2, q: q1, q1: q2, v[2]: v[3], v[3]: v[4]}
def D2(e): return sp.expand(sum(sp.diff(e, s)*r for s, r in rules2.items()))
R2 = W*v[2]*q1 - W*(v[3] - P1*v[2])*q
print('energy V2 residual:', sp.expand(W*v[2]*q2 - W*D2v*q - D2(R2)))
