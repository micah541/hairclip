"""K6: closed forms of the derivatives of G1 = W z z1, G2 = W z z2, G3 = W z z3, K = W k^2 z z1 (W' = -P1 W, P1' = P2,
P2' = P3, z_j' = z_{j+1}, k' = m), divided by W; used as explicit definitions in K6/HairT2Defs.lean."""
import sympy as sp
W, P1, P2, P3, P4, k, m, p = sp.symbols('W P1 P2 P3 P4 k m p')
z = sp.symbols('z0:6')
rules = {W: -P1*W, P1: P2, P2: P3, P3: P4, k: m, m: p/4}
rules.update({z[i]: z[i+1] for i in range(5)})
def D(e): return sp.expand(sum(sp.diff(e, s)*r for s, r in rules.items()))
G1 = W*z[0]*z[1]; G2 = W*z[0]*z[2]; G3 = W*z[0]*z[3]; K = W*k**2*z[0]*z[1]
out = {'G1p': D(G1), 'G1pp': D(D(G1)), 'G1ppp': D(D(D(G1))), 'G2p': D(G2), 'G2pp': D(D(G2)), 'G3p': D(G3), 'Kp': D(K)}
for n, e in out.items():
    print(n, '=', sp.factor_terms(sp.expand(e/W)))
