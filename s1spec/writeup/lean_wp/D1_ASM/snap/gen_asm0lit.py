"""D1_ASM: generate the literal part of Asm0Lit.lean (level-0 source triple <= Dsrc0, Ds0).
Exact rationals; sqrt witnesses rounded up (18 decimals); component upper bounds rounded up to 16 significant digits.
Prints Lean text to stdout (pasted between the GEN markers of Asm0Lit.lean) and the margins to stderr."""
import sys
from fractions import Fraction as F
from decimal import Decimal as Dc, getcontext, ROUND_CEILING
getcontext().prec = 80
def Q(s): return F(Dc(s))
def dec(x): return Dc(x.numerator) / Dc(x.denominator)
def up_sig(x, sig=16):
    d = dec(x); q = Dc(1).scaleb(d.adjusted() - sig + 1); r = d.quantize(q, rounding=ROUND_CEILING)
    assert F(r) >= x; return r
def sqrt_up(x, dig=18):
    r = dec(x).sqrt(); q = (r * Dc(10) ** dig).to_integral_value(rounding=ROUND_CEILING) / Dc(10) ** dig
    assert F(q) ** 2 >= x; return q
J = {0: Q('6.0245e-12'), 1: Q('8.4668e-12')}; Sm = {0: Q('3.4546e-18'), 1: Q('4.8551e-18')}
kJ = Q('0.04242965427210914'); gp = Q('0.242926424639')
rhoR = Q('1.047361308792461e-9'); rhoM = (1 + rhoR) * (1 + F(48, 10**13)) - 1
G0 = Q('1.9538373523638e-14'); G1 = Q('1.1862371793419e-9')
dW = {0: Q('1.2335110260276e-15') + Q('3.282136638993452e-22'), 1: Q('1.20938175604089e-17') + Q('3.759771677011875e-24')}
XR = {0: Q('1.8759034075858e-21'), 1: Q('8.988274946937615e-19')}
abar = Q('2.140390000000001e-7'); cbar = F(1, 4) + abar + abar / 14
Je = {m: J[m] * (1 + kJ) + Sm[m] / gp for m in (0, 1)}
rho = Q('5.500933918e-7')
e0 = Q('0.02846984244738'); e1 = Q('0.0024212326178'); l = Q('31.70980987593'); dl = Q('0.3034')
aminR = 1 / (1 + F(5, 100) ** 2) ** 2; Ky = 1 / (4 * aminR * dl)
L = []
def k0(name, T, e):
    sA = sqrt_up(T * dW[0]); sB = sqrt_up(T * XR[0])
    tw = (1 + rhoM) * ((1 + G0) ** 2 * (T * Je[0])); td = (1 + rhoM) * (F(sA) + F(sB)) ** 2
    d = up_sig((1 + e) * tw + (1 + 1 / e) * td / gp); c = up_sig((1 + e) * tw); s = up_sig((1 + e) * rho * tw + (1 + 1 / e) * td)
    L.append('theorem lit_%s : cvU0 %s %s %s %s ≤ (%s, %s, %s) := cv0_lit (by norm_num [Je, Jm, sm, J0, s0, kappaJ, gp0]) %s' %
             (name, dec(T), e, sA, sB, d, c, s, 'trivial'))
    return (F(d), F(c), F(s)), (sA, sB)
def k1(name, T, e):
    T0 = T / 196
    s1 = sqrt_up(T * Je[1]); s0 = sqrt_up(T0 * Je[0]); sA = sqrt_up(T * dW[1]); sB = sqrt_up(T0 * XR[1])
    tw = (1 + rhoM) * ((1 + G0) * F(s1) + G1 * F(s0)) ** 2; td = (1 + rhoM) * (F(sA) + F(sB)) ** 2
    d = up_sig((1 + e) * tw + (1 + 1 / e) * td / gp); c = up_sig((1 + e) * tw); s = up_sig((1 + e) * rho * tw + (1 + 1 / e) * td)
    return (F(d), F(c), F(s)), (s1, s0, sA, sB)
out = {}
out['infl'] = k0('infl', Q('7.1027276489258e4'), e0); out['q'] = k0('q', Q('4.7288617550925e2'), e0)
out['X'] = k0('X', Q('3.7634520440921e1'), e0); out['y'] = k0('y', Q('4.2517811177559e-2'), e0)
out['top'] = k1('top', Q('5.8566419238058e3'), e1); out['Y'] = k1('Y', Q('2.7625915216545e4'), e1)
X = out['X'][0]; Y = out['Y'][0]
sXY = sqrt_up(X[0] * Y[0])
tp = (F(sXY), (l * X[1] + Y[1] / l) / 2, (l * X[2] + Y[2] / l) / 2)
tot = [cbar * out['infl'][0][i] + out['q'][0][i] + out['top'][0][i] + tp[i] + Ky * out['y'][0][i] for i in range(3)]
Dsrc0 = Q('1.80864916607e-7'); Ds0 = Q('8.73827265793e-10')
print('D room', float(Dsrc0 / tot[0] - 1), 'C room', float(Dsrc0 / tot[1] - 1), 'S room', float(Ds0 / tot[2] - 1), file=sys.stderr)
for k, (t, w) in out.items(): print(k, [str(dec(x)) for x in t], [str(x) for x in w])
print('sXY', sXY)
