"""K6: sympy check of the three flux identities used in the Lean proofs (T1 Garding, T3 (I1), T2 IR commutator)."""
import sympy as sp
x = sp.symbols('x')
F = lambda n: sp.Function(n)(x)
psi = F('psi'); W = sp.exp(-psi); P = [None] + [sp.diff(psi, x, j) for j in range(1, 6)]
v = F('v'); vd = [sp.diff(v, x, j) for j in range(6)]
d = lambda e: sp.diff(e, x)
# ---- T1
a2, a1, a0 = F('a2'), F('a1'), F('a0')
h = P[1]**2 - P[2]
rr2 = lambda f: sp.diff(f, x, 2) - 2*P[1]*d(f) + h*f
A = 2*h - a2
V = a0 - (d(a1) - P[1]*a1)/2 + rr2(a2)/2 - rr2(h)/2
v0, v1, v2, v3, v4 = vd[:5]
R = (-W*v0*v3 + W*(v1 - P[1]*v0)*v2 + W*P[1]*v1**2 - W*h*v0*v1 + W*(d(h) - P[1]*h)*v0**2/2
     + W*a2*v0*v1 - W*(d(a2) - P[1]*a2)*v0**2/2 + W*a1*v0**2/2
     + W*A*v0*v1 - W*(d(A) - P[1]*A)*v0**2/2)
lhs = W*v0*(-v4 + a2*v2 + a1*v1 + a0*v0)
rhs = -W*v2**2 - W*A*v0*v2 + W*(V + rr2(A)/2)*v0**2
print("T1 flux residual:", sp.simplify(sp.expand(d(R) - (lhs - rhs))))
mu = -A**2/2 - rr2(A)/2 - V
print("T1 young residual:", sp.simplify(sp.expand((-W*v2**2 - W*A*v0*v2 + W*(V + rr2(A)/2)*v0**2) - (-W*v2**2/2 - W*mu*v0**2 - W*(v2 + A*v0)**2/2))))
# ---- T3
c = F('c')
R3 = W*c*v0*v3 - W*c*v1*v2 + W*c*P[1]*v0*v2
lhs3 = W*v0*d(c*v3)
rhs3 = W*c*v2**2 + W*(d(c) - 2*P[1]*c)*v1*v2 - W*(d(c)*P[1] + c*P[2] - P[1]**2*c)*v0*v2
print("T3 flux residual:", sp.simplify(sp.expand(d(R3) - (lhs3 - rhs3))))
# ---- T2
z = F('z'); g = F('g'); kk = F('k'); cc = F('cc')
zd = [sp.diff(z, x, j) for j in range(5)]; gd = [sp.diff(g, x, j) for j in range(4)]
comm = -4*zd[1]*gd[3] - 6*zd[2]*gd[2] - (4*zd[3] + 2*kk**2*zd[1])*gd[1] - (zd[4] + kk**2*zd[2] + cc*zd[1])*gd[0]
lhs2 = -W*z*g*comm
G1, G2, G3, G4 = W*z*zd[1], W*z*zd[2], W*z*zd[3], W*z*zd[4]; K = W*kk**2*z*zd[1]
A2 = -2*sp.diff(G1, x, 3) + 3*sp.diff(G2, x, 2) - 2*d(G3) + G4 - d(K) + W*z*(kk**2*zd[2] + cc*zd[1])
B2 = 6*d(G1) - 6*G2
R2 = (4*G1*gd[0]*gd[2] - 4*d(G1)*gd[0]*gd[1] + 2*sp.diff(G1, x, 2)*gd[0]**2 - 2*G1*gd[1]**2 + 6*G2*gd[0]*gd[1]
      - 3*d(G2)*gd[0]**2 + (2*G3 + K)*gd[0]**2)
print("T2 flux residual:", sp.simplify(sp.expand(d(R2) - (lhs2 - (A2*gd[0]**2 + B2*gd[1]**2)))))
# ---- T1 compact flux (the form used in Lean, K6/T1.lean)
hp = d(h)
Rc = W*(-v0*v3 + v1*v2 - P[1]*v0*v2 + P[1]*v1**2 + h*v0*v1 + sp.Rational(1, 2)*(P[1]*h - hp + a1)*v0**2)
gL = -W*v2**2/2 - W*mu*v0**2 - W*(v2 + A*v0)**2/2
print("T1 compact flux residual:", sp.simplify(sp.expand(d(Rc) - (lhs - gL))))
