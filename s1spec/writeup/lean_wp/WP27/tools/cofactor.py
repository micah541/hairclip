"""Cofactors for linear_combination: LHS - RHS = c1*(W*V-1) + c2*(V**2-1-P**2). usage: edit EXPRS, run."""
import sympy as sp, sys
P,V,W,K,F1,F2,F3,F4,Fa,Fb,Fc,Qp = sp.symbols('P V W K F1 F2 F3 F4 Fa Fb Fc Qp')
G = [W*V-1, V**2-1-P**2]
def cof(name, lhs, rhs):
    d = sp.expand(lhs-rhs)
    if d == 0: print(name, ': ring'); return
    q, r = sp.reduced(d, G, W, V, P, K, F1,F2,F3,F4,Fa,Fb,Fc,Qp, order='lex')
    assert sp.expand(r) == 0, (name, r)
    assert sp.expand(q[0]*G[0]+q[1]*G[1]-d) == 0
    print(name, ': linear_combination (' + str(sp.factor(q[0])).replace('**','^') + ') * eWV + (' + str(sp.factor(q[1])).replace('**','^') + ') * eV2')
# pdt K (base): K = Phi0, Phi1..4 = F1..F4
pdtP = -(P*K*V**2*F2 + V**2*F3)
pdtW = W**3*P*(P*K*V**2*F2 + V**2*F3)
pdxP = K*V**3; pdxK = V*F1; pdxV = P*K*V**2; pdxF2 = V*F3; pdxF3 = V*F4
pdx_pdtP = -(pdxP*K*V**2*F2 + P*pdxK*V**2*F2 + P*K*2*V*pdxV*F2 + P*K*V**2*pdxF2 + 2*V*pdxV*F3 + V**2*pdxF3)
lhs = pdx_pdtP*W**3 + pdxP*3*W**2*pdtW
cof('base', lhs, -F4 - K*K*F2 + (-P*F2)*F1)
# pdtW from pdtV: pdt W = -(pdt V) W^2, pdt V = P pdtP W
cof('pdtW', -(P*pdtP*W)*W**2, pdtW)
# step: Fa = Phi_{j+1}, Fb = Phi_{j+2}, Fc = Phi_{j+5}, Qp = qev(dsL Q_j)
pdxZ = -(pdxP*F2 + P*pdxF2)
lhs = pdtW*(V*Fa) + W*(-V*Fc + V*Qp + pdxZ*Fa + (-P*F2)*(V*Fb))
cof('step', lhs, -Fc + (Qp + (-1)*K*F2*Fa) + (-P*F2)*Fb)
# Step 3 flux identity. e,e1,e2 cutoff and derivatives; f0..f4 = Phi_j..Phi_{j+4}; F1 = Phi_1
e,e1,e2,f0,f1,f2,f3,f4 = sp.symbols('e e1 e2 f0 f1 f2 f3 f4')
dW = -P*K; dP = K*V**3; dK = V*F1
chi = e**4*W; dchi = 4*e**3*e1*W + e**4*dW
g = 4*e**3*e1*W**2 - e**4*W*P*K
dg = 12*e**2*e1**2*W**2 + 4*e**3*e2*W**2 + 4*e**3*e1*2*W*dW - (4*e**3*e1*W*P*K + e**4*dW*P*K + e**4*W*dP*K + e**4*W*P*dK)
# R = chi f0 f3 - (g f0 + chi f1) f2
dR = (dchi*f0*f3 + chi*(V*f1)*f3 + chi*f0*(V*f4)) - ((dg*f0 + g*(V*f1) + dchi*f1 + chi*(V*f2))*f2 + (g*f0 + chi*f1)*(V*f3))
chip = 4*e**3*e1*W - e**4*P*K
gp = 12*e**2*e1**2*W**2 + 4*e**3*e2*W**2 - 12*e**3*e1*W*P*K - e**4*K**2 - e**4*P*F1
G2 = [W*V-1, V**2-1-P**2]
def cof2(name, lhs, rhs):
    d = sp.expand(lhs-rhs)
    if d == 0: print(name, ': ring'); return
    q, r = sp.reduced(d, G2, W, V, P, K, F1, e,e1,e2,f0,f1,f2,f3,f4, order='lex')
    assert sp.expand(r) == 0, (name, r)
    print(name, ': linear_combination (' + str(sp.factor(q[0])).replace('**','^') + ') * eWV + (' + str(sp.factor(q[1])).replace('**','^') + ') * eV2')
cof2('flux', dR, e**4*f0*f4 - (e**4*f2**2 + 2*chip*f1*f2 + gp*f0*f2))
