"""D3: Lemma P(i) point term at s0 = ln 350 (sympy exact): net lower-endpoint term of the IBPs of the (3,3) and (2,3) pairs of
eps*om*cutQ2 (PW2Q) = (-c z2 z3 + c'/2 z2^2 - d/2 z2^2)(s0); c, d = z3^2, z2 z3 coefficients incl. eps*om."""
import sympy as sp
s, L2 = sp.symbols('s L2', positive=True)
t = (s - sp.log(350))/L2
S = lambda x: 10*x**3 - 15*x**4 + 6*x**5
eta = 1 - S(t); e1, e2, e3 = [sp.diff(eta, s, k) for k in (1, 2, 3)]
r1 = 2*eta*e1; r2 = -4*eta*e1 + 2*e1**2 + 2*eta*e2
R3 = -r2 + (2*eta*e1 - 4*e1**2 - 4*eta*e2 + 6*e1*e2 + 2*eta*e3)
K0 = sp.exp(-4*s)*28*sp.exp(-s)
a = {(i, r): sp.Function('a%d%d' % (i, r))(s) for i in range(3) for r in range(4)}
c = K0*(-3*a[1, 0]*r1 + 7*a[2, 0]*r1 + 4*a[2, 0]*r2 - 4*a[2, 1]*r1)
d = K0*(-2*a[0, 0]*r1 + 10*a[1, 0]*r1 - 2*a[1, 0]*r2 - 4*a[1, 1]*r1 - 12*a[2, 0]*r1 + 2*a[2, 0]*r2 + 2*a[2, 0]*R3
        + 10*a[2, 1]*r1 - 2*a[2, 1]*r2 - 2*a[2, 2]*r1)
z2, z3 = sp.symbols('z2 z3')
s0 = sp.log(350)
net = (-c*z2*z3 + sp.diff(c, s)/2*z2**2 - d/2*z2**2).subs(s, s0)
net = sp.simplify(net.doit())
print('net =', net)
print('c(s0) =', sp.simplify(c.subs(s, s0)))
# also the upper end s1 = ln 700: everything vanishes
s1 = sp.log(700); c, d = c.subs(L2, sp.log(2)), d.subs(L2, sp.log(2))
print('c, dc, d at 700:', [sp.simplify(sp.expand_log(x.subs(s, s1).doit(), force=True)) for x in (c, sp.diff(c, s), d)])
