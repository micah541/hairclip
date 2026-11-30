"""D1_L1: exact-rational evaluation of the Lean level-1 source tree (Src1) with sqrt witnesses; checks Dsrc1 (damped and
window constant) and Ds1 (SA/Consts literals). Point values e, l from out/asm1_trace.json (chain trace; any e, l > 0 admissible).
Writes out/asm1_arith.json."""
import json
from fractions import Fraction as F
from decimal import Decimal as Dc, getcontext, ROUND_CEILING
getcontext().prec = 60
def Q(s): return F(Dc(s))
def sqrt_up(x, dig=18):
    s = Dc(x.numerator) / Dc(x.denominator); r = s.sqrt()
    q = (r * Dc(10) ** dig).to_integral_value(rounding=ROUND_CEILING) / Dc(10) ** dig
    q = F(q); assert q * q >= x; return q
J = {0: Q('6.0245e-12'), 1: Q('8.4668e-12'), 2: Q('1.8738e-12')}; Sm = {0: Q('3.4546e-18'), 1: Q('4.8551e-18'), 2: Q('1.0745e-18')}
kJ = Q('0.04242965427210914'); gp = Q('0.241064546754')
rhoR = Q('1.047361308792461e-9'); rhoM = (1 + rhoR) * (1 + F(48, 10**13)) - 1
G = {0: Q('1.9538373523638e-14'), 1: Q('1.1862371793419e-9'), 2: Q('5.4012672378048e-5')}
b22 = Q('2.408140983675078e-9')
dW = {0: Q('1.2335110260276e-15') + Q('3.282136638993452e-22'), 1: Q('1.20938175604089e-17') + Q('3.759771677011875e-24'),
      2: Q('3.16995008999477e-19') + Q('1.605000044730744e-26')}
XR = {0: Q('1.8759034075858e-21'), 1: Q('8.988274946937615e-19'), 2: Q('4.724807033927677e-16')}
abar = Q('2.140390000000001e-7'); cbar = F(1, 4) + abar + abar / 14
Je = {m: J[m] * (1 + kJ) + Sm[m] / gp for m in (0, 1, 2)}
rho = Q('5.500933918e-7')
for m in (0, 1, 2): assert Sm[m] <= rho * J[m] * (1 + kJ), m
aminR = 1 / (1 + F(5, 100) ** 2) ** 2
W = {}
def trq(tw, td, e): return ((1 + e) * tw + (1 + 1 / e) * td / gp, (1 + e) * tw, (1 + e) * rho * tw + (1 + 1 / e) * td)
def k0(T, e, nm):
    tw = (1 + rhoM) * (1 + G[0]) ** 2 * T * Je[0]
    sA = sqrt_up(T * dW[0]); sB = sqrt_up(T * XR[0]); W[nm] = dict(sA=sA, sB=sB)
    return trq(tw, (1 + rhoM) * (sA + sB) ** 2, e)
def k1(T, e, nm):
    T0 = T / 196
    s1 = sqrt_up(T * Je[1]); s0 = sqrt_up(T0 * Je[0])
    tw = (1 + rhoM) * ((1 + G[0]) * s1 + G[1] * s0) ** 2
    sA = sqrt_up(T * dW[1]); sB = sqrt_up(T0 * XR[1]); W[nm] = dict(s1=s1, s0=s0, sA=sA, sB=sB)
    return trq(tw, (1 + rhoM) * (sA + sB) ** 2, e)
def k2(T1, T2, e, nm):
    T0 = T1 / 196
    s2 = sqrt_up(2 * (T1 * Je[1] + T2 * Je[2])); s1 = sqrt_up(T1 * Je[1]); s0 = sqrt_up(T0 * Je[0])
    tw = (1 + rhoM) * (1 + b22) ** 2 * ((1 + G[0]) * s2 + 2 * G[1] * s1 + G[2] * s0) ** 2
    sA = sqrt_up(2 * (T1 * dW[1] + T2 * dW[2])); sB = sqrt_up(T0 * XR[2]); W[nm] = dict(s2=s2, s1=s1, s0=s0, sA=sA, sB=sB)
    return trq(tw, (1 + rhoM) * (sA + sB) ** 2, e)
eA = Q('0.002430564886266'); eq0 = Q('0.02857957507322'); eF = Q('0.0009093814382145'); eY = Q('0.0008947827815592'); eT = Q('0.0009085573282639')
l12 = Q('18.66766735028'); d13 = Q('0.2054'); fw = Q('1.9406565552703')
ti = k1(Q('3.64368408125e7'), eA, 'infl')
tq0 = k0(Q('1.4450358061672e-1'), eq0, 'q0'); tq1 = k1(Q('2.0506254732939e5'), eA, 'q1')
tt = k2(Q('4.6417019158254e3'), Q('2.7606569409412e6'), eT, 'top')
tX = k1(Q('2.7628145416716e4'), eA, 'X'); tY = k2(Q('2.7628145416716e4'), Q('2.1660466081626e7'), eY, 'Y')
sXY = sqrt_up(tX[0] * tY[0]); W['XY'] = sXY
tp = (sXY, (l12 * tX[1] + tY[1] / l12) / 2, (l12 * tX[2] + tY[2] / l12) / 2)
Ky = 1 / (4 * aminR * d13); ty = k1(Q('2.0658297052316e2'), eA, 'y')
tf = k2(Q('5.1592067778111e1'), Q('3.0227651245118e4'), eF, 'foot')
parts = dict(infl=[cbar * x for x in ti], q0=tq0, q1=tq1, top=tt, cls12=tp, cls13=[Ky * x for x in ty], foot=[fw * x for x in tf])
tot = [sum(v[i] for v in parts.values()) for i in range(3)]
Dsrc1 = Q('9.82993935697e-5'); Ds1 = Q('5.26020036728e-8')
out = dict(parts={k: [float(x) for x in v] for k, v in parts.items()}, D=float(tot[0]), C=float(tot[1]), S=float(tot[2]),
           room_D=float(Dsrc1 / tot[0] - 1), room_C=float(Dsrc1 / tot[1] - 1), room_S=float(Ds1 / tot[2] - 1),
           tree=dict(D='9.8299393472029e-5', C='9.8081411497638e-5', S='5.2602003620393e-8'),
           witnesses={k: ({kk: str(vv) for kk, vv in v.items()} if isinstance(v, dict) else str(v)) for k, v in W.items()})
json.dump(out, open('/home/claude/s1spec/writeup/lean_wp/D1_L1/out/asm1_arith.json', 'w'), indent=1)
print(json.dumps({k: v for k, v in out.items() if k != 'witnesses'}, indent=1))
