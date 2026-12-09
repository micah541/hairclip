#!/usr/bin/env python3
"""LN gate part 2: how much can N2supR be raised before the Lean leaf conclusions (hairK.Eh = EhdispR, hairK.C0, hairK.C1,
k = 0,1,2, in the plain SAConsts.EhVec / C0of / C1of form of SA/Defs.lean with SA/Consts.lean literals) fail?
Read-only on the repo; arb 256 bit."""
import re, json
from fractions import Fraction as F
from flint import arb, fmpq, ctx
ctx.prec = 256
LEAN = '/mnt/c/Users/micahw/hairclip/lean/CWFlow/Hairclip'
def A(s): f = F(s); return arb(fmpq(f.numerator, f.denominator))
L = {}
for m in re.finditer(r'^def (\w+) : ℝ := ([0-9.eE+-]+)\s*$', open(LEAN + '/SA/Consts.lean').read(), re.M): L[m.group(1)] = A(m.group(2))
for m in re.finditer(r'^def (\w+) : ℝ := ([0-9.eE+-]+)\s*$', open(LEAN + '/SA/ConstsR.lean').read(), re.M): L[m.group(1)] = A(m.group(2))
HO = [A('1e-8') + A('1e-6'), A('1e-6') + A('5e-6'), A('1e-3') + A('1e-5')]
GP = [L['gp%d' % j] for j in range(3)]; F2 = [L['F2_%d' % j] for j in range(3)]
DSRC = [L['Dsrc%d' % j] for j in range(3)]; DS = [L['Ds%d' % j] for j in range(3)]
GH = [[0, 0, 0], [L['G10'], 0, 0], [L['G20'], L['G21'], 0]]
KAP = [[L['kap%d%d' % (i, j)] for j in range(3)] for i in range(3)]
E28 = 1 / arb(28) ** 4; AC = 1 / (1 + A('0.11') ** 2) ** 2; RX = [A('1.249'), A('1.249'), A('0.001')]
def rsup(gp, f2, a): return a + 2 * (f2 / gp ** 2) + 2 * (f2.sqrt() / gp) * (a + f2 / gp ** 2).sqrt()
def Eh(N2):
    E = []
    for j in range(3):
        a = HO[j] + DSRC[j] + (sum((GH[j][k] * E28 * E[k] for k in range(j)), arb(0)) + sum((KAP[j][k] * N2[k] for k in range(3)), arb(0))) / GP[j]
        E.append(rsup(GP[j], F2[j], a))
    return E
def C0(N2, k): return (Eh(N2)[k] + DSRC[k]) / (RX[k] * AC)
def C1(N2, k):
    E = Eh(N2); return (2 * F2[k] / GP[k] + sum((GH[k][i] * E28 * E[i] for i in range(k)), arb(0)) + sum((KAP[k][i] * N2[i] for i in range(3)), arb(0)) + DS[k]) / (RX[k] * AC)
EhL = [A('1.2004e-6'), A('1.0442e-4'), A('0.0567904')]
C0L = [A('1.1328e-6'), A('1.6626e-4'), A('116.3593')]; C1L = [A('1.5226e-9'), A('5.52694e-8'), A('0.2605999')]
N2R = [L['N2_0R'], L['N2_1R'], L['N2_2R']]
out = {}
def worst(eps):
    N2 = [x * (1 + A(eps)) for x in N2R]; E = Eh(N2)
    r = {('Eh%d' % j): (EhL[j] / E[j]).str(8) for j in range(3)}
    r.update({('C0_%d' % k): (C0L[k] / C0(N2, k)).str(8) for k in range(3)})
    r.update({('C1_%d' % k): (C1L[k] / C1(N2, k)).str(8) for k in range(3)})
    ok = all(EhL[j] >= E[j] for j in range(3)) and all(C0L[k] >= C0(N2, k) for k in range(3)) and all(C1L[k] >= C1(N2, k) for k in range(3))
    return r, bool(ok)
for eps in ('0', '1e-9', '1e-8', '1e-7', '1e-6', '1e-5', '1e-4', '1e-3', '1e-2', '5e-2'):
    r, ok = worst(eps); out[eps] = dict(rooms=r, all_hold=ok)
# also: additive pad on N2_k one at a time (max delta with all literals holding), bisection
def okvec(N2):
    E = Eh(N2); return all(EhL[j] >= E[j] for j in range(3)) and all(C0L[k] >= C0(N2, k) for k in range(3)) and all(C1L[k] >= C1(N2, k) for k in range(3))
single = {}
for k in range(3):
    lo, hi = 0.0, 10.0
    for _ in range(60):
        mid = (lo + hi) / 2; N2 = list(N2R); N2[k] = N2R[k] * (1 + A(repr(mid)))
        if okvec(N2): lo = mid
        else: hi = mid
    single['N2_%d' % k] = lo
out['max_relative_raise_single_component'] = single
print(json.dumps(out, indent=1))
