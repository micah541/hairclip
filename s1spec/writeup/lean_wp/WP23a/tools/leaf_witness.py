"""WP-23a: exact-rational evaluation of SA_leaf_statement at the Lean literals, with sqrt witnesses.
Reads the literals from SA/Consts.lean (exact decimal -> Fraction). Prints witness rationals and margins."""
import re, sys
from fractions import Fraction as Fr
from decimal import Decimal, getcontext
getcontext().prec = 60
src = open('/mnt/c/Users/micahw/agents/lean/CWFlow/CWFlow/Hairclip/SA/Consts.lean').read()
L = {}
for m in re.finditer(r'^def (\w+) : ℝ := ([0-9.e\-]+|1 / 524288)\s*$', src, re.M):
    v = m.group(2)
    L[m.group(1)] = Fr(1, 524288) if v == '1 / 524288' else Fr(Decimal(v))
def sqrt_up(x, digits=30):
    """rational u >= sqrt(x), u close"""
    d = Decimal(x.numerator) / Decimal(x.denominator)
    r = d.sqrt()
    u = Fr(r.quantize(Decimal(10) ** (r.adjusted() - digits), rounding='ROUND_CEILING'))
    assert u >= 0 and u * u >= x
    return u
gp = [L['gp0'], L['gp1'], L['gp2']]; F2 = [L['F2_0'], L['F2_1'], L['F2_2']]
Dsrc = [L['Dsrc0'], L['Dsrc1'], L['Dsrc2']]; Ds = [L['Ds0'], L['Ds1'], L['Ds2']]
Gh = [[0, 0, 0], [L['G10'], 0, 0], [L['G20'], L['G21'], 0]]
kap = [[L['kap%d%d' % (i, j)] for j in range(3)] for i in range(3)]
HO = [Fr(1, 10**8) + Fr(1, 10**6), Fr(1, 10**6) + Fr(5, 10**6), Fr(1, 10**3) + Fr(1, 10**5)]
e28 = Fr(1, 28**4)
ac = 1 / (1 + Fr(11, 100)**2)**2
r = [Fr(1249, 1000), Fr(1249, 1000), Fr(1, 1000)]
N2sup = [L['N2_0'], L['N2_1'], L['N2_2']]
N2ref4 = [4 * Fr(1, 10), 4 * Fr(2, 10), 4 * Fr(5)]
def rsup_up(g, f2, A):
    f = sqrt_up(f2); w = sqrt_up(A + f2 / g**2)
    return A + 2 * (f2 / g**2) + 2 * (f / g) * w, f, w
def run(Nb, name):
    out = {}
    oh = [sum(kap[j][k] * Nb[k] for k in range(3)) for j in range(3)]
    E = [None] * 3; W = []
    for j in range(3):
        coup = sum(Gh[j][k] * e28 * E[k] for k in range(j))
        A = HO[j] + Dsrc[j] + (coup + oh[j]) / gp[j]
        R, f, w = rsup_up(gp[j], F2[j], A)
        E[j] = R; W.append((A, f, w, R))
    C0 = [(E[k] + Dsrc[k]) / (r[k] * ac) for k in range(3)]
    C1 = [(2 * F2[k] / gp[k] + sum(Gh[k][i] * e28 * E[i] for i in range(k)) + oh[k] + Ds[k]) / (r[k] * ac) for k in range(3)]
    return E, C0, C1, W, oh
E, C0, C1, W, oh = run(N2sup, 'sup')
disp = [Fr('1.2004e-6'), Fr('1.0442e-4'), Fr('0.056789')]
for j in range(3): print('E%d' % j, float(E[j]), 'margin', float(disp[j] / E[j]))
for k, t in [(0, '1.1328e-6'), (1, '1.6626e-4')]: print('C0_%d' % k, float(C0[k]), float(Fr(t) / C0[k]))
for k, t in [(0, '1.5226e-9'), (1, '5.5258e-8')]: print('C1_%d' % k, float(C1[k]), float(Fr(t) / C1[k]))
E4, C04, C14, W4, oh4 = run(N2ref4, 'ref4')
print('C0_2', float(C04[2]), float(Fr('116.3593') / C04[2])); print('C1_2', float(C14[2]), float(Fr('0.2605999') / C14[2]))
import json
def s(x): return '%d / %d' % (x.numerator, x.denominator)
json.dump({'sup': {'W': [[s(v) for v in w] for w in W], 'E': [s(e) for e in E]},
           'ref4': {'W': [[s(v) for v in w] for w in W4], 'E': [s(e) for e in E4]}},
          open('/home/claude/s1spec/writeup/lean_wp/WP23a/tools/leaf_witness.json', 'w'), indent=1)
# ---- parts 4, 5 (B2', z1, ramp box) ----
Eh = disp
ellLo = Fr('0.6931471803') + Fr(1, 15)
cU = Fr(816, 625); a1 = Fr(3, 20000); p = Fr(5123, 5000); t = Fr(123, 5000)
def pw(x): return x * (1 + t * (x - 1))      # Bernoulli upper bound of x^p
def Score(E, lvl):
    if lvl == 0: X = Fr(60, 28) * E[0]; Y = (Fr(60, 28) * E[0]) * (Fr(60, 28) * E[1])
    else: X = Fr(60, 28) * E[1]; Y = (Fr(60, 28) * E[1]) * (Fr(60, 28) * E[1] + Fr(60, 28) * E[2])
    y = sqrt_up(Y, 12); s_ = sqrt_up(X / ellLo + 2 * y, 12)
    return X, Y, y, s_
S0 = Score(Eh, 0); S1 = Score(Eh, 1); S12 = Score([2 * e for e in Eh], 1)
for nm, v in [('S0', S0), ('S1', S1), ('S1_2E', S12)]: print(nm, 'y', v[2], 's', v[3])
U60 = cU * a1 * pw(Fr(60)); U28 = cU * a1 * pw(Fr(28))
chk = [('4a', S0[3] + L['dC0'], Fr('0.0153')), ('4b', S1[3] + L['dC1'] + L['chiC1'], Fr('0.6')),
       ('4c', U60 + S0[3], Fr('0.11')), ('4d', p * U60 + S1[3], Fr('0.52')), ('4e', S12[3], Fr('0.148')),
       ('5a', L['sI1'] + U28 + L['dR0'] + L['chiR0'], Fr(1, 20)), ('5b', L['sI1'] + L['dR0'] + L['chiR0'], Fr(1, 50)),
       ('5c', L['M1ver'] * (28 + L['ws19']) / 28 + L['dR1'] + L['chiR1'], Fr(52, 100)),
       ('5d', L['M1ver'] * (28 + L['ws19']) / 28 + L['dR1'] + L['chiR1'] + p * U28, Fr(52, 100))]
for nm, lhs, rhs in chk: print(nm, float(lhs), '<', float(rhs), 'ok' if lhs < rhs else 'FAIL', 'ratio', float(rhs / lhs))
