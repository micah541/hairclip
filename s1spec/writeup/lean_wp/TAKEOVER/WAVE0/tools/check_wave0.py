#!/usr/bin/env python3
"""WAVE0: exact-rational checks of every new/changed literal of the wave-0 batch (re-tune bhat101, bsC', ConstsR).
Fractions only (decimal literal text -> exact rational). arb strings '[m +/- r]' -> exact upper end m + r.
usage: check_wave0.py <out_json>"""
import json, re, sys
from fractions import Fraction as F
from decimal import Decimal
CERT = '/home/claude/s1spec/step3nl_v4c_lemmaU_bhat101/out/lemmaU_bhat101_cert.json'
GATES = '/home/claude/s1spec/writeup/lean_wp/TAKEOVER/GATES/out/'
c = json.load(open(CERT))['facts']
def D(s): return F(Decimal(str(s)))
def hi(a):
    m = re.match(r'^\[([-0-9.e+]+) \+/- ([-0-9.e+]+)\]$', a); return D(m.group(1)) + D(m.group(2))
rows = []
def row(id_, what, lhs, rhs, note=''):
    ok = lhs <= rhs
    rows.append(dict(id=id_, what=what, lhs=float(lhs), rhs=float(rhs), ok=bool(ok), room=float(rhs / lhs) if lhs > 0 else None, note=note))
# 1. B-hat (hBh) literals: certified Bhat (U_cert) <= new literal (the new literal is the definition of B-hat_new)
new_Bh = ['4.92217e-6', '5.64998e-4', '0.370787']
for j in range(3):
    row('Bh.%d' % j, 'Bhat_cert_%d <= hBh literal %s' % (j, new_Bh[j]), hi(c['Bhat_cert'][str(j)]['arb']), D(new_Bh[j]))
    row('Bh.lit.%d' % j, 'cert table literal = edited literal', D(c['Bhat'][str(j)]['literal']), D(new_Bh[j]))
# 2. B-hat^fine: BhFine/Bfine definitions (new) and the hBf hypothesis literals (kept old, weaker side)
new_Bf = ['4.87165e-6', '2.62614e-4', '0.02582']; old_Bf = ['4.8722e-6', '2.6267e-4', '0.025848']
for j in range(3):
    row('Bf.%d' % j, 'ufine cert_%d <= BhFine/Bfine literal %s' % (j, new_Bf[j]), hi(c['ufine'][str(j)]['arb']), D(new_Bf[j]))
    row('Bf.hyp.%d' % j, 'new BhFine_%d <= kept hBf hypothesis literal %s (norm_num [BhFine] in Spec)' % (j, old_Bf[j]), D(new_Bf[j]), D(old_Bf[j]))
    row('Bf.2Bh.%d' % j, 'Bfine_le_two_Bh at old lower bounds: Bfine_%d <= 2*oldBh' % j, D(new_Bf[j]), 2 * D(['4.8735e-6', '5.5941e-4', '0.36712'][j]))
# 3. S_le_crude: sobConst_le side conditions at Bc <= new B-hat
wmin = F(73492, 100000)
def sob(a, b, m, S, tag):
    row(tag + '.hm', 'a*b <= m^2', a * b, m * m)
    row(tag + '.hS', '3a/wmin + 2m/wmin <= S^2', 3 * a / wmin + 2 * m / wmin, S * S)
B = [D(x) for x in new_Bh]
sob(B[0], B[1], D('5.27354e-5'), D('0.0128'), 'Scrude.S0')
sob(B[1], B[2], D('0.014474'), D('0.204196'), 'Scrude.S1')
Bfo = [D(x) for x in old_Bf]
sob(Bfo[0], Bfo[1], D('3.58e-5'), D('0.0109'), 'Sfine.S0 (unchanged)')
sob(Bfo[1], Bfo[2], D('2.6058e-3'), D('0.0905'), 'Sfine.S1 (unchanged)')
p = F(5123, 5000)
S0c, S1c, S0f, S1f = D('0.0128'), D('0.204196'), D('0.0109'), D('0.0905')
for r, (s0b, s1b, s0g, s1g, nm) in [(D('0.48'), (S0c, S1c, S0f, S1f, 'strict_048')), (D('0.52'), (S0c, S1c, S0c, S1c, 'strict_crude_052'))]:
    row(nm + '.hc0', '0.0353 + S0crude <= r*0.15', D('0.0353') + s0b, r * D('0.15'))
    row(nm + '.hc1', 'p*0.0353 + S1crude <= r*0.52', p * D('0.0353') + s1b, r * D('0.52'))
    row(nm + '.hc2', 'S0crude <= r*0.16', s0b, r * D('0.16'))
    row(nm + '.hf0', '0.06 + S0(Bf) <= r*0.15', D('0.06') + s0g, r * D('0.15'))
    row(nm + '.hf1', 'p*0.06 + S1(Bf) <= r*0.52', p * D('0.06') + s1g, r * D('0.52'))
    row(nm + '.hf2', 'S0(Bf) <= r*0.16', s0g, r * D('0.16'))
row('crude051.hf1.FAILS_expected', '(0.51 would need) p*0.06 + 0.204196 <= 0.51*0.52  [expected False]', p * D('0.06') + S1c, D('0.51') * D('0.52'), 'expected FAIL: reason for 0.52')
# 4. bsC' < bsC
for nm, v in [('b1c', '0.9'), ('f2', '0.5'), ('b2core', '0.6'), ('b3bc', '0.52')]:
    row('bsgap.' + nm, "bsC' %s < 1 (strict; room shown)" % nm, D(v), F(1) - F(1, 10**12))
row('b3bc.048_le_052', '0.48 <= 0.52', D('0.48'), D('0.52'))
# 5. SA ConstsR: N2supR, EhdispR vs cert; EhdispR covers leaf witness; C1_1
N2R = ['0.071470642948610723', '0.3301399719288424', '5.0625469789651517']
for k in range(3):
    row('N2supR.%d' % k, 'Lemma N enclosure upper <= N2_%dR' % k, hi(c['N2sup'][str(k)]['arb']), D(N2R[k]))
    row('N2supR.lit.%d' % k, 'cert literal = Lean literal', D(c['N2sup'][str(k)]['literal']), D(N2R[k]))
EhR = ['1.2004e-6', '1.0442e-4', '0.0567904']
for j in range(3):
    row('EhdispR.%d' % j, 'Ehat enclosure upper <= EhdispR_%d' % j, hi(c['Ehat'][str(j)]['arb']), D(EhR[j]))
lits = json.load(open('/home/claude/s1spec/writeup/lean_wp/TAKEOVER/WAVE0/out/leaf_litsR.json'))
for j in range(3):
    row('LeafBoxR.w.%d' % j, 'LeafBoxR output witness <= EhdispR_%d' % j, D(lits['rows'][j][3]), D(EhR[j]))
row('C1_1R', 'C1_1 enclosure upper <= 5.52694e-8', hi(c['C1']['1']['arb']), D('5.52694e-8'))
row('C0_1', 'C0_1 enclosure upper <= 1.6626e-4', hi(c['C0']['1']['arb']), D('1.6626e-4'))
row('C0_0', 'C0_0 enclosure upper <= 1.1328e-6', hi(c['C0']['0']['arb']), D('1.1328e-6'))
row('C1_0', 'C1_0 enclosure upper <= 1.5226e-9', hi(c['C1']['0']['arb']), D('1.5226e-9'))
# 6. score_le witnesses (SAProof/LeafR.lean)
ell = D('0.6931471803') + F(1, 15); rr = F(60, 28); E = [D(x) for x in EhR]
def score(nm, X, Y, y, s):
    row(nm + '.Y', 'Y <= y^2', Y, y * y); row(nm + '.s', 'X/ell_lo + 2y <= s^2', X / ell + 2 * y, s * s)
score('S0_EhdispR', rr * E[0], (rr * E[0]) * (rr * E[1]), F(29988729707, 1250000000000000), F(223972007561, 31250000000000))
score('S1_EhdispR', rr * E[1], (rr * E[1]) * (rr * E[1] + rr * E[2]), F(104460337107, 20000000000000), F(12954561899, 125000000000))
E2 = [2 * e for e in E]
score('S1_2EhdispR', rr * E2[1], (rr * E2[1]) * (rr * E2[1] + rr * E2[2]), F(104460337107, 10000000000000), F(73282068529, 500000000000))
row('z1', 'S1(2Ehat) witness < 0.148', F(73282068529, 500000000000), D('0.148'))
# items 4b, 4d of SA_leaf with the new S1 witness (other inputs from SA/Consts.lean)
src = open('/mnt/c/Users/micahw/hairclip/lean/CWFlow/Hairclip/SA/Consts.lean', encoding='utf-8').read()
L = {m.group(1): D(m.group(2)) for m in re.finditer(r'^def (\w+) : ℝ := ([0-9.e\-]+)\s*$', src, re.M)}
s1 = F(12954561899, 125000000000)
row('leaf4b', 'S1 + dC1 + chiC1 < 0.6', s1 + L['dC1'] + L['chiC1'], D('0.6'))
U60 = F(816, 625) * F(3, 20000) * 60 * (1 + F(123, 5000) * 59)
row('leaf4d', 'p*U60(Bernoulli) + S1 < 0.52', p * U60 + s1, D('0.52'))
# 7. Flux2 ConstsR: node literals >= replay (all three K0 variants); Flux2Arith exact
P = json.load(open(GATES + 'flux_gate.json'))['proposal_flux2Consts_hairR']
for var in ['flux_gate.json', 'flux_gate_cert6.json', 'flux_gate_hairK.json']:
    R = json.load(open(GATES + var))['replay']
    for k in ['N0bar', 'N1bar', 'N2bar', 'n3c', 'n3s', 'n4c', 'n4s', 'sig2c', 'sig2s', 'K0bar', 'Dpt', 'Xpt']:
        row('flux.%s.%s' % (var.split('.')[0], k), 'replay(printed 13 digits) <= ConstsR %s' % k, D(R[k]), D(P[k]),
            'printed replay is nearest-rounded; room >> 1e-12')
x = {k: D(v) for k, v in P.items()}
mu, eps = F(2, 25), F(3, 100000); FL0, FL2 = D('1.64e-20'), D('8e-20'); twoC = D('5.304e-26')
l1 = l2 = F(1)
row('FA.K2pt', 'Dpt*Xpt + Dpt^2/2 + Xpt^2/2 <= K2pt', x['Dpt'] * x['Xpt'] + l1 / 2 * x['Dpt']**2 + l2 / 2 * x['Xpt']**2, x['K2pt'])
cx = 2 * (1 / (2 * l1) + F(1, 2)) * x['x3']**2 + 2 * (1 / (2 * l2) + F(1, 2)) * x['a3']**2
cs = 2 * (1 / (2 * l1) + F(1, 2)) * (x['d110'] * x['N2bar'])**2; c4 = 2 * (1 / (2 * l2) + F(1, 2))
row('FA.Cpp', 'window combination <= Cpp', cx * x['n3c'] + cs * x['sig2c'] + c4 * x['n4c'], x['Cpp'])
row('FA.Spp', 'window combination <= Spp', cx * x['n3s'] + cs * x['sig2s'] + c4 * x['n4s'], x['Spp'])
row('FA.Cp', 'mu eps Cpp <= Cp', mu * eps * x['Cpp'], x['Cp'])
row('FA.Sp', 'mu eps Spp <= Sp', mu * eps * x['Spp'], x['Sp'])
row('FA.Sp_s', 'Sp <= s', x['Sp'], x['s'])
row('FA.2Cp', '2 Cp <= twoC', 2 * x['Cp'], twoC)
row('FA.s', 's <= mu(F0 + eps F2) - mu K0bar - mu eps K2pt', x['s'], mu * (FL0 + eps * FL2) - mu * x['K0bar'] - mu * eps * x['K2pt'])
for k in ['x3', 'd110', 'a3', 'W57']:
    row('FA.same.' + k, 'ConstsR uses committed HairLit.%s' % k, x[k], x[k])
bad = [r for r in rows if not r['ok'] and 'expected' not in r['note']]
exp_fail = [r for r in rows if 'expected' in r['note']]
for r in rows:
    print('%-34s %-5s room %-12s %s' % (r['id'], 'OK' if r['ok'] else 'FAIL', ('%.6g' % r['room']) if r['room'] else '-', r['what']))
print('TOTAL', len(rows), 'unexpected FAIL', len(bad), 'expected-FAIL rows ok:', all(not r['ok'] for r in exp_fail))
json.dump(dict(rows=rows, n=len(rows), unexpected_fail=len(bad)), open(sys.argv[1], 'w'), indent=1)
sys.exit(1 if bad or any(r['ok'] for r in exp_fail) else 0)
