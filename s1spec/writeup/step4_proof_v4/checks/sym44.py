"""sym44.py [sym]: identities added in step4_proof_v4 / C1_identification_v45 (sympy residual 0).  usage: python3 -I sym44.py"""
import sympy as sp, sys
ok = []
def ck(name, *r):
    b = all(sp.simplify(v) == 0 for v in r); ok.append(b); print('ok  ' if b else 'FAIL', name)
# 1. change of base: P = G + e nu, P_x = (1-ke)T + e' nu; P_s = D + e_s nu - e dth T must be parallel to P_x
k, e, e1, DT, DN, th, es, m = sp.symbols('k e e1 DT DN dth es m')
Px = (1 - k * e, e1); Ps = (DT - e * th, DN + es)
s = sp.solve(Px[0] * Ps[1] - Px[1] * Ps[0], es)[0]
ck('e_s = -D_nu + e1 (D_T - e dth)/(1 - k e)', s - (-DN + e1 * (DT - e * th) / (1 - k * e)))
# 2. D' = dth nu: components in the moving frame T' = k nu, nu' = -k T
x = sp.symbols('x'); K, A, B, H = (sp.Function(n)(x) for n in ('K', 'A', 'B', 'H')); th0 = sp.Function('t')(x)
T = sp.Matrix([sp.cos(th0), sp.sin(th0)]); N = sp.Matrix([-sp.sin(th0), sp.cos(th0)])
D = A * T + B * N; dD = sp.diff(D, x).subs(sp.diff(th0, x), K)
ck("D' = H nu  <=>  D_T' = k D_nu, D_nu' = H - k D_T", *(dD.subs({sp.diff(A, x): K * B, sp.diff(B, x): H - K * A}) - H * N))
# 3. (SE) bump: d/dx [a1 int B du + (a2/l) B(u)] = (a1/l) B + (a2/l^2) B'
u, l, a1, a2, y = sp.symbols('u l a1 a2 y', positive=True); BB = sp.Function('BB'); F = sp.Function('F')
g = a1 * F(x / l) + a2 / l * BB(x / l); gp = sp.diff(g, x).doit()
v = sp.symbols('v'); r = gp - (a1 / l * F(v).diff(v).subs(v, x / l) + a2 / l ** 2 * BB(v).diff(v).subs(v, x / l)); ck('dth\' = dk (F\' = B)', r.doit())
# 4. fixed graph (S1), moving curve G_s = G + s e nu~:  u_s (1 - k u) = <V, nu (1 - k u) - u' T>, V = e nu~, angle psi = d - del
d, de, ku, uu = sp.symbols('d del ku uu'); psi = d - de; up = (1 - ku) * sp.tan(d)
us = e * (sp.cos(psi) * (1 - ku) - up * (-sp.sin(psi))) / (1 - ku)
ck('d/ds u_s = e cos(del)/cos(d)', sp.expand_trig(us - e * sp.cos(de) / sp.cos(d)))
# speed: |d/dsigma (S + u nu)| = (1 - ku)/cos d, so J dx = (1 - ku)/cos(d) dsigma
ck('sqrt((1-ku)^2 + u\'^2) = (1-ku)/cos d (squares)', (1 - ku) ** 2 + up ** 2 - (1 - ku) ** 2 / sp.cos(d) ** 2)
# 5. P1: v_n = -k_ss - (sine series coefficient of theta) decays: Duhamel monotonicity g' = e^{-lam t}(F - lam a)
lam, t, a, FF = sp.symbols('lam t a FF', positive=True); gg = sp.exp(-lam * t) * a + (1 - sp.exp(-lam * t)) / lam * FF
ck("g_n' = e^{-lam t}(F - lam a)", sp.diff(gg, t) - sp.exp(-lam * t) * (FF - lam * a))
# 6. graph over S1, curvature kap, angle d: u' = a T, d' = a kap sec d - k; second and third derivative as in Lemma lem:lamt; curvature of the normal graph G + e nu
U,TT,sc,Kp,Ks,k0,k1,k2=sp.symbols('U TT sc Kp Ks k0 k1 k2'); aa=1-k0*U
def Dg(f):
    dp=aa*Kp*sc-k0
    return sp.diff(f,U)*aa*TT+sp.diff(f,TT)*sc**2*dp+sp.diff(f,sc)*sc*TT*dp+sp.diff(f,Kp)*Ks*aa*sc+sp.diff(f,k0)*k1+sp.diff(f,k1)*k2
g2=Dg(aa*TT); g3=Dg(g2)
ck("u_2 = a^2 kap s^3 - a k s^2 - a k T^2 - k1 u T", sp.expand(g2-(aa**2*Kp*sc**3-aa*k0*sc**2-aa*k0*TT**2-k1*U*TT)))
rest=sp.expand(g3-(aa**3*sc**4*(Ks+3*TT*Kp**2)-3*aa*sc**3*(3*aa*k0*TT+k1*U)*Kp)); ck("u_3 - (...) is free of kap, kap_s", sp.diff(rest,Kp), sp.diff(rest,Ks))
X=sp.symbols('X'); K_=sp.Function('K_')(X); E_=sp.Function('E_')(X); a_=1-K_*E_
Gx=(a_,E_.diff(X)); Gxx=(a_.diff(X)-K_*Gx[1], Gx[1].diff(X)+K_*Gx[0]); J2=a_**2+E_.diff(X)**2
ck("kap_t J^3 = (1-k e) e_2 + (k1 e + k e1) e1 + k J^2", sp.expand(Gx[0]*Gxx[1]-Gx[1]*Gxx[0]-(a_*E_.diff(X,2)+(K_.diff(X)*E_+K_*E_.diff(X))*E_.diff(X)+K_*J2)))
print('ALL OK' if all(ok) else 'SOME FAIL'); sys.exit(0 if all(ok) else 1)
