#!/usr/bin/env python3
"""Exact-rational replay of Flux2.Flux2Arith at flux2Consts_hair (Flux2/Consts.lean, fa9efc4) and the room for
re-choosing the window literals (n3c, n3s, n4c, n4s, sig2c, sig2s): largest uniform inflation 1+e that keeps
Flux2Arith true with Cpp, Spp, Cp, Sp re-chosen (only  2*Cp <= twoC,  Sp <= s  are hard)."""
from fractions import Fraction as F
L = dict(N0bar='1.99249e-11', N1bar='3.25746e-12', N2bar='1.46185e-12', W57='1.3403048e-18', d110='0.411424', x3='2.93117',
         a3='4.43318', n3c='2.11713e-23', n3s='3.76614e-25', n4c='4.92680e-21', n4s='1.13419e-23', sig2c='1.99455e-8',
         sig2s='1.26324e-3', K0bar='3.40978e-21', Dpt='2.54222e-10', Xpt='2.73027e-10', K2pt='1.38996e-19',
         Cpp='1.10496e-20', Spp='4.395953e-23', s='1.03907e-21', Cp='2.65191e-26', Sp='1.05503e-28')
c = {k: F(v) for k, v in L.items()}
mu, eI, twoC, FL0, FL2 = F(2, 25), F(3, 100000), F('5.304e-26'), F('1.64e-20'), F('8e-20')
lam1 = lam2 = F(1)
def lhs(inf=F(1)):
    A = 2 * (1 / (2 * lam1) + F(1, 2)); B = 2 * (1 / (2 * lam2) + F(1, 2))
    Cpp = (A * c['x3'] ** 2 + B * c['a3'] ** 2) * c['n3c'] * inf + A * (c['d110'] * c['N2bar']) ** 2 * c['sig2c'] * inf + B * c['n4c'] * inf
    Spp = (A * c['x3'] ** 2 + B * c['a3'] ** 2) * c['n3s'] * inf + A * (c['d110'] * c['N2bar']) ** 2 * c['sig2s'] * inf + B * c['n4s'] * inf
    return Cpp, Spp
Cpp, Spp = lhs()
print('K2pt check:', c['Dpt'] * c['Xpt'] + c['Dpt'] ** 2 / 2 + c['Xpt'] ** 2 / 2 <= c['K2pt'])
print('Cpp formula/literal', float(Cpp / c['Cpp']), ' Spp', float(Spp / c['Spp']))
print('mu eI Cpp <= Cp', mu * eI * c['Cpp'] <= c['Cp'], float(mu * eI * c['Cpp'] / c['Cp']))
print('2Cp <= twoC', 2 * c['Cp'] <= twoC, 'room', float(twoC / (2 * c['Cp']) - 1))
print('Sp <= s room', float(c['s'] / c['Sp']))
print('s <= ...', c['s'] <= mu * (FL0 + eI * FL2) - mu * c['K0bar'] - mu * eI * c['K2pt'], float((mu * (FL0 + eI * FL2) - mu * c['K0bar'] - mu * eI * c['K2pt']) / c['s'] - 1))
# max uniform inflation of the six window literals: need 2*mu*eI*Cpp(inf) <= twoC
print('max uniform inflation of window literals: 1 +', float(twoC / (2 * mu * eI * Cpp) - 1))
# share of each term in Cpp
A = 2; 
t3 = (2 * c['x3'] ** 2 + 2 * c['a3'] ** 2) * c['n3c']; ts = 2 * (c['d110'] * c['N2bar']) ** 2 * c['sig2c']; t4 = 2 * c['n4c']
print('Cpp shares n3c, sig2c, n4c:', float(t3 / Cpp), float(ts / Cpp), float(t4 / Cpp))
