"""D1_L2 fork D2 pre-check: the Lean-shaped level-2 ramp source tree src2 (11 parts) in arb (prec 200, outward), with
the Lean literals (SA/Consts, NumD1/NumD1L2 fields, Asm2Stmt weights) and the Lean conversion formulas (convWg/convDg,
true reading bounded by rhoM).  Lemma Phi by the D2 route: pointwise linear bound
  rampC3 <= A F + B G,  F = rampG Ffrm 2,  G = 2 (rampG Ffrm 3 + 25/4 rampG Ffrm 2),
  A = sqrtFmax/sqrt(m) (1/sqrt(l) + sqrt2 (3/4) lam),  B = sqrtFmax/sqrt(m) sqrt2 (1/4) lam^-3   (m = 28^-4, l = ln 2 >= d9),
  Fmax = (1+eF) convWg(FR; Vs)_2 + (1+1/eF) convDg(FR)_2, Vs from Lam <= peak^2 (V0 <= peak^2/mu, V2 <= peak^2/(mu epsI),
  V1 <= sqrt(V0 V2) + c1W V0).  k = 3 conversions with J3 := sqrt(Je2 Je4) + c1W Je2 (interp m = 3, Cauchy-Schwarz in time).
Compares with the chain tree (d1_tree_L2b_v5.json parts) and the SAlit targets Dsrc2, Ds2.  Writes out/d2_tree.json.
Usage: python3 -B d2_tree.py [d9|d16]"""
import re, json, sys
from fractions import Fraction as Fr
from flint import arb, ctx
ctx.prec = 200
H = '/mnt/c/Users/micahw/agents/lean/CWFlow/CWFlow/Hairclip/'
mode = sys.argv[1] if len(sys.argv) > 1 else 'd9'
def A(x): return arb(x) if not isinstance(x, Fr) else arb(x.numerator) / x.denominator
def lit(s): return Fr(s)
CS = open(H + 'SA/Consts.lean').read()
C = {m.group(1): Fr(m.group(2)) for m in re.finditer(r'^def (\w+) : ℝ := ([0-9.e\-]+)\s*$', CS, re.M)}
def c(n): return A(C[n])
def up(x): return x.upper()
# ---------------- constants
gp = c('gp2'); kJ = c('kappaJ'); rho0 = A(Fr('5.500933918e-7'))
rhoM = (1 + c('rhoR')) * (1 + A(Fr(48, 10**13))) - 1
Glit = [A(Fr('1.9538373523638e-14')), A(Fr('1.1862371793419e-9')), A(Fr('5.4012672378048e-5')), A(Fr('1.6394134304207e0'))]
b22, b32, b33 = c('b22R'), c('b32R'), c('b33R')
Jm = {0: c('J0'), 1: c('J1'), 2: c('J2'), 4: c('J4')}; sm = {0: c('s0'), 1: c('s1'), 2: c('s2'), 4: c('s4')}
for m in Jm: assert up(sm[m] - rho0 * Jm[m] * (1 + kJ)) <= 0, ('rho0', m)
Je = {m: Jm[m] * (1 + kJ) + sm[m] / gp for m in Jm}
Je[3] = (Je[2] * Je[4]).sqrt() + c('c1W') * Je[2]
dW = [c('dW%d' % m) + c('dWs%d' % m) for m in range(4)]; XR = [c('XR%d' % m) for m in range(4)]
LN2LO = {'d9': A(Fr('0.6931471803')), 'd16': A(Fr('0.6931471805599453'))}[mode]
BELL = [1, 1, 2, 5]; STIR = {(1, 1): 1, (2, 1): 1, (2, 2): 1, (3, 1): 1, (3, 2): 3, (3, 3): 1}
def base(a, J, k):
    if k == 0: return a[0] * J[0]
    return BELL[k] * sum((STIR[(k, m)] * a[m] * J[m] for m in range(1, k + 1)), arb(0))
from math import comb as binom
def convK(a, J, k):
    return (base(a, J, k).sqrt() + sum((binom(k, i) * Glit[i] * base(a, J, k - i).sqrt() for i in range(k + 1)), arb(0))) ** 2
BK = {(2, 2): b22, (3, 2): b32, (3, 3): b33}
def convWg(a, J, k, rho=rhoM):
    return (1 + rho) * (convK(a, J, k).sqrt() + sum((BK.get((k, i), arb(0)) * convK(a, J, i).sqrt() for i in range(k + 1)), arb(0))) ** 2
def convDg(a, k, rho=rhoM):
    return (1 + rho) * (base(a, dW, k).sqrt() + (a[0] * XR[k]).sqrt()) ** 2
def tab(k, T):   # T = [T_1..T_k] (k >= 1: a0 = T1/196); k = 0: [T0]
    if k == 0: return [A(T[0])]
    return [A(T[0]) / 196] + [A(t) for t in T]
def pt(x): return Fr(float(x.mid())).limit_denominator(10**12)
class Tr:
    def __init__(s, d, c_, s_): s.d, s.c, s.s = d, c_, s_
    def __add__(s, o): return Tr(s.d + o.d, s.c + o.c, s.s + o.s)
    def sc(s, k): return Tr(k * s.d, k * s.c, k * s.s)
    def j(s): return [float(s.d.upper()), float(s.c.upper()), float(s.s.upper())]
def cv(k, T, e=None):
    a = tab(k, T); tw = convWg(a, Je, k); td = convDg(a, k)
    if e is None: e = pt((td / gp / tw).sqrt())
    eA = A(e); return Tr((1 + eA) * tw + (1 + 1 / eA) * td / gp, (1 + eA) * tw, (1 + eA) * rho0 * tw + (1 + 1 / eA) * td), e, tw, td
def trp(X, Y, l=None):
    if l is None: l = pt((Y.c / X.c).sqrt())
    lA = A(l); return Tr((X.d * Y.d).sqrt(), (lA * X.c + Y.c / lA) / 2, (lA * X.s + Y.s / lA) / 2), l
abar = c('abar'); cbar = A(Fr(1, 4)) + abar + abar / 14
aminR = 1 / (1 + A(Fr(5, 100)) ** 2) ** 2
Ktop = 1 / (4 * aminR * A(Fr('0.3236'))); Ky24 = 1 / (4 * aminR * A(Fr('0.0019')))
W33 = A(Fr('6.0492430208256e0')); footw2 = A(Fr('3.1194216376337e3'))
Kphi = A(Fr('2.4399891990225e2')) + A(Fr('1.5166793824103e2')) + (A(Fr('1.6761677059161e1')) + A(Fr('5.0285031177416e1'))
       + A(Fr('3.3523354118321e1')) + A(Fr('1.8856886691531e1'))) / 3 + W33 * A(Fr('1.5835312516429e1')) / 3
L = lambda s: Fr(s)
E = {}   # chosen point values
parts = {}
t, E['infl'], _, _ = cv(2, [L('3.64368408125e7'), L('1.9788995744e10')]); parts['inflow'] = t.sc(cbar)
t, E['q0'], _, _ = cv(0, [L('2.2375062007936e0')]); parts['q0'] = t
t, E['q1'], _, _ = cv(1, [L('7.1504510596001e4')]); parts['q1'] = t
t, E['q2'], _, _ = cv(2, [L('4.320093203643e6'), L('2.9815543021256e9')]); parts['q2'] = t
t, E['topY'], _, _ = cv(2, [L('3.7498336115534e6'), L('1.0541625384787e9')]); parts['topY'] = t.sc(Ktop)
t, E['top2'], _, _ = cv(2, [L('4.5509648516289e5'), L('3.4291709739806e8')]); parts['top2'] = t
t, E['cls22'], _, _ = cv(2, [L('4.8621585516867e4'), L('2.7888683877841e7')]); parts['cls22'] = t
X, E['X23'], _, _ = cv(2, [L('3.3906566661822e3'), L('1.7008704385929e6')])
Y, E['Y23'], _, _ = cv(3, [L('3.3906566661822e3'), L('1.7008704385929e6'), L('9.0563925248641e8')])
parts['cls23'], E['l23'] = trp(X, Y)
t, E['y24'], _, _ = cv(2, [L('9.1814653565846e1'), L('3.6696749684594e4')]); parts['cls24'] = t.sc(Ky24)
FRT = [L('5.1592067778111e1'), L('3.0227651245118e4'), L('2.3698478625e7')]
TF, E['F2'], twF, tdF = cv(2, FRT[:2]); parts['foot'] = TF.sc(footw2)
TF3, E['F3'], twF3, tdF3 = cv(3, FRT)
TG = (TF3 + TF.sc(A(Fr(25, 4)))).sc(2)
# Fmax: pointwise conversion at one time with the Lam box
peak = c('peak'); mu = A(Fr(2, 25)); eI = A(Fr(3, 100000))
V = {0: peak ** 2 / mu, 2: peak ** 2 / (mu * eI)}; V[1] = (V[0] * V[2]).sqrt() + c('c1W') * V[0]
aF = tab(2, FRT[:2]); FwV = convWg(aF, V, 2); FdV = convDg(aF, 2)
E['Fmax'] = pt((FdV / FwV).sqrt()); eM = A(E['Fmax'])
Fmax = (1 + eM) * FwV + (1 + 1 / eM) * FdV
m_ = A(Fr(1, 28 ** 4))
lam = pt(((TG.d / TF.d).sqrt()).sqrt()); E['lam'] = lam; lA = A(lam)
cA = Fmax.sqrt() / m_.sqrt() * (1 / LN2LO.sqrt() + A(2).sqrt() * A(Fr(3, 4)) * lA)
cB = Fmax.sqrt() / m_.sqrt() * A(2).sqrt() * A(Fr(1, 4)) / lA ** 3
PHI = TF.sc(cA) + TG.sc(cB)
parts['Phi'] = PHI.sc(Kphi)
tot = Tr(arb(0), arb(0), arb(0))
for k_, v in parts.items(): tot = tot + v
Dsrc2, Ds2 = c('Dsrc2'), c('Ds2')
TREE = json.load(open('/home/claude/s1spec/step3nl_v4c_d1export_L2b/out/d1_tree_L2b_v5.json'))['tree']
out = dict(mode=mode, parts={k: v.j() for k, v in parts.items()}, total=tot.j(),
           Phi_D2=PHI.j(), Phi_chain_d=TREE['parts']['Phi'], Fmax=float(Fmax.upper()), Fmax_w=float(FwV.upper()), Fmax_d=float(FdV.upper()),
           cA=float(cA.upper()), cB=float(cB.upper()), TF=TF.j(), TG=TG.j(),
           room_D_over_pad=float(((Dsrc2 / tot.d - 1) * 10**9).lower()), room_C_over_pad=float(((Dsrc2 / tot.c - 1) * 10**9).lower()),
           room_S_over_pad=float(((Ds2 / tot.s - 1) * 10**9).lower()), ok=bool(up(tot.d - Dsrc2) < 0 and up(tot.c - Dsrc2) < 0 and up(tot.s - Ds2) < 0),
           points={k: str(v) for k, v in E.items()}, Kphi=float(Kphi.upper()))
json.dump(out, open('/home/claude/s1spec/writeup/lean_wp/R_L2/out/d2_quadsplit_repro_%s.json' % mode, 'w'), indent=1)
print(json.dumps({k: v for k, v in out.items() if k != 'points'}, indent=1))
if '--diag' in sys.argv:
    f = lambda x: float(x.mid())
    print('twF', f(twF), 'tdF', f(tdF), 'r=tdF/(gp twF)', f(tdF / gp / twF))
    print('twF3', f(twF3), 'tdF3', f(tdF3), 'r3', f(tdF3 / gp / twF3))
    # chain-route Phiw (w-only, same Lean J), and trc
    JG_w = 2 * (twF3 + A(Fr(25, 4)) * twF)
    Phiw = FwV.sqrt() * (twF / LN2LO.sqrt() + A(2).sqrt() * twF ** A(0.75) * JG_w ** A(0.25)) / m_.sqrt()
    tdc = (c('dR2') + c('chiR2')) * tdF
    e = (((tdc / gp / Phiw).log()) / 3).exp()
    print('Phiw', f(Phiw), 'trc d', f((1 + e) ** 2 * Phiw + (1 + 1 / e) ** 2 * tdc / gp), 'chain', TREE['parts']['Phi'])
    print('JF^3/4 JG^1/4 mine', f(TF.d ** A(0.75) * TG.d ** A(0.25)), 'w', f(twF ** A(0.75) * JG_w ** A(0.25)))
