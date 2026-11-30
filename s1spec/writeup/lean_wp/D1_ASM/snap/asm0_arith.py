"""D1_ASM: exact-rational evaluation of the Lean level-0 source tree (Src0) with sqrt witnesses; checks the targets
Dsrc0, Ds0 (SA/Consts literals). Prints the witnesses used by Asm0Lit.lean."""
from fractions import Fraction as F
from decimal import Decimal as Dc, getcontext, ROUND_CEILING
getcontext().prec = 60
def Q(s): return F(Dc(s))
def sqrt_up(x, dig=18):
    s = Dc(x.numerator) / Dc(x.denominator); r = s.sqrt()
    q = (r * Dc(10) ** dig).to_integral_value(rounding=ROUND_CEILING) / Dc(10) ** dig
    q = F(q); assert q * q >= x; return q
J = {0: Q('6.0245e-12'), 1: Q('8.4668e-12')}; Sm = {0: Q('3.4546e-18'), 1: Q('4.8551e-18')}
kJ = Q('0.04242965427210914'); gp = Q('0.242926424639')
rhoR = Q('1.047361308792461e-9'); kapMix = F(48, 10**13); rhoT = (1 + rhoR) * (1 + kapMix) - 1
G0 = Q('1.9538373523638e-14'); G1 = Q('1.1862371793419e-9')
dW = {0: Q('1.2335110260276e-15') + Q('3.282136638993452e-22'), 1: Q('1.20938175604089e-17') + Q('3.759771677011875e-24')}
XR = {0: Q('1.8759034075858e-21'), 1: Q('8.988274946937615e-19')}
abar = Q('2.140390000000001e-7'); cbar = F(1, 4) + abar + abar / 14
Je = {m: J[m] * (1 + kJ) + Sm[m] / gp for m in (0, 1)}
rho = Q('5.500933918e-7')
for m in (0, 1): assert Sm[m] <= rho * J[m] * (1 + kJ), m
e0 = Q('0.02846984244738'); e1 = Q('0.0024212326178'); l = Q('31.70980987593'); dl = Q('0.3034')
amin_r = 1 / (1 + Q('0.05') ** 2) ** 2
W = {}
def k0(T, e, name):
    tw = (1 + rhoT) * (1 + G0) ** 2 * T * Je[0]
    sA = sqrt_up(T * dW[0]); sB = sqrt_up(T * XR[0]); W[name + '_sA'] = (T * dW[0], sA); W[name + '_sB'] = (T * XR[0], sB)
    td = (1 + rhoT) * (sA + sB) ** 2
    return ((1 + e) * tw + (1 + 1 / e) * td / gp, (1 + e) * tw, (1 + e) * rho * tw + (1 + 1 / e) * td)
def k1(T, e, name):
    T0 = T / 196
    s1 = sqrt_up(T * Je[1]); s0 = sqrt_up(T0 * Je[0]); W[name + '_s1'] = (T * Je[1], s1); W[name + '_s0'] = (T0 * Je[0], s0)
    tw = (1 + rhoT) * ((1 + G0) * s1 + G1 * s0) ** 2
    sA = sqrt_up(T * dW[1]); sB = sqrt_up(T0 * XR[1]); W[name + '_sA'] = (T * dW[1], sA); W[name + '_sB'] = (T0 * XR[1], sB)
    td = (1 + rhoT) * (sA + sB) ** 2
    return ((1 + e) * tw + (1 + 1 / e) * td / gp, (1 + e) * tw, (1 + e) * rho * tw + (1 + 1 / e) * td)
ti = k0(Q('7.1027276489258e4'), e0, 'infl'); tq = k0(Q('4.7288617550925e2'), e0, 'q')
tt = k1(Q('5.8566419238058e3'), e1, 'top')
tX = k0(Q('3.7634520440921e1'), e0, 'X'); tY = k1(Q('2.7625915216545e4'), e1, 'Y')
sXY = sqrt_up(tX[0] * tY[0]); W['XY'] = (tX[0] * tY[0], sXY)
tp = (sXY, (l * tX[1] + tY[1] / l) / 2, (l * tX[2] + tY[2] / l) / 2)
Ky = 1 / (4 * amin_r * dl); ty = k0(Q('4.2517811177559e-2'), e0, 'y')
D = cbar * ti[0] + tq[0] + tt[0] + tp[0] + Ky * ty[0]
C = cbar * ti[1] + tq[1] + tt[1] + tp[1] + Ky * ty[1]
S = cbar * ti[2] + tq[2] + tt[2] + tp[2] + Ky * ty[2]
Dsrc0 = Q('1.80864916607e-7'); Ds0 = Q('8.73827265793e-10')
print('D', float(D), 'room', float(Dsrc0 / D - 1)); print('C', float(C), 'room', float(Dsrc0 / C - 1)); print('S', float(S), 'room', float(Ds0 / S - 1))
for k, (x, q) in W.items(): print(k, float(x), q, float(q * q / x - 1))
print('rho checks', [float(Sm[m] / (J[m] * (1 + kJ))) for m in (0, 1)])
