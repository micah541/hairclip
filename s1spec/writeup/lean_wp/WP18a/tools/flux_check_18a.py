"""WP-18a: sympy check of the flux identities used in CWFlow/Hairclip/Toolkit (Lean then checks R' with `ring`).
interp (Interp.lean, interp_identity): R = W f f' + W psi' f^2/2,  R' = W f'^2 - ( -W f f'' + W (psi'^2 - psi'') f^2 / 2 )
I10   (CutoffIBP.lean, cutoff_ibp_identity): R = W z v f,  R' = W v z f' - ( -W (z v' + (z' - psi' z) v) f )
sobolev (Sobolev.lean, W_sq_sub_eq_integral): (W f^2)' = 2 W f f' - W psi' f^2
hardy (Sobolev.lean, abs_le_hardy): W * |(1/W) g| = |g| for W > 0 (pointwise, no flux)."""
import sympy as sp
x = sp.symbols('x')
F = lambda n: sp.Function(n)(x)
psi = F('psi'); W = sp.exp(-psi); P1 = sp.diff(psi, x); P2 = sp.diff(psi, x, 2)
f = F('f'); f1 = sp.diff(f, x); f2 = sp.diff(f, x, 2)
R = W*f*f1 + W*P1*f**2/2
print("interp flux residual:", sp.simplify(sp.diff(R, x) - (W*f1**2 - (-W*f*f2 + W*(P1**2 - P2)*f**2/2))))
z = F('z'); v = F('v'); g = F('f')
R2 = W*z*v*g
print("I10 flux residual:", sp.simplify(sp.diff(R2, x) - (W*v*z*sp.diff(g, x) - (-W*(z*sp.diff(v, x) + (sp.diff(z, x) - P1*z)*v)*g))))
print("sobolev FTC residual:", sp.simplify(sp.diff(W*f**2, x) - (2*W*f*f1 - W*P1*f**2)))
