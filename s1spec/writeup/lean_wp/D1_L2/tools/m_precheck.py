"""fork M pre-check: every field of PW2Main.Nums2 (and the Reg2 Ytilde checks) in exact rationals, Lean's formulas.
Inputs: out/b_consts.json (base YC, U per box), out/c1_consts.json (L4 region sups, fw, of), out/c2_consts.json (S33 region
sups [LS2, LS3, LSU], fw, of), out/d3_consts.json (k0, k1, k2, dl) when present; zone constants for (50,60) and (250,350)
from out/c1_zone.json / out/c2_zone.json when present (else marked MISSING).  Floats in the inputs are read exactly
(Fraction(str)) -- the final Lean proof re-does each inequality by norm_num on the exact defs.
Usage: (ulimit -v 800000; nice -n 19 python3 -B m_precheck.py) -> out/m_precheck.json"""
import json, os, sys
from fractions import Fraction as F
O = '/home/claude/s1spec/writeup/lean_wp/D1_L2/out/'
def ld(n):
    p = O + n
    return json.load(open(p)) if os.path.exists(p) else None
def fr(x):
    if isinstance(x, list):            # (r0, r1) = r0 + r1/ln2, ln2 lower d9 -> upper bound
        return fr(x[0]) + fr(x[1]) / LN2LO
    return F(str(x))
LN2LO = F('0.6931471803')
b, c1, c2, d3 = ld('b_consts.json'), ld('c1_consts.json'), ld('c2_consts.json'), ld('d3_consts.json')
z1, z2 = ld('c1_zone.json'), ld('c2_zone.json')
inv = lambda x: 1 / x
aminR = inv((1 + F(5, 100)**2)**2); ac = inv((1 + F(11, 100)**2)**2); aS = inv((1 + F(3, 20)**2)**2); aO = inv((1 + F(1, 2)**2)**2)
YaL, Y1L, Y2L = F('684.88806856386'), F('858.13333727923'), F('8036.3070959966')
cp2 = [F(137, 100) * aminR, F(1688999, 10**6) * ac, F(844499, 500000) * ac, F(382897, 250000) * ac, F(1523979, 10**6) * aS,
       F(761989, 500000) * aS, F(641731, 500000) * aS, F(724999, 500000) * aO]
Gh22 = F('8.0183760873046e4'); e28 = inv(F(28)**4); G20 = F('3.01543762439'); G21 = F('118.552128707')
kap = [F('6.23115865475e-9'), F('3.91448135496e-8'), F('1.24150809521e-5')]; footw2 = F('3.1194216376337e3')
supRho = F('2.5701748939521e-11'); rExp2 = F(1, 1000); dTop, d24 = F('0.3236'), F('0.0019')
P1a = (Y1L - YaL) * F(15, 8) / (1 - F(40, 50)); P2a = (Y1L - YaL) * 6 / (1 - F(40, 50))**2
P1b = (Y2L - Y1L) * F(15, 8) / (1 - F(175, 250)); P2b = (Y2L - Y1L) * 6 / (1 - F(175, 250))**2
def Ghat(Y0, Y, c, p1, p2): return Y0 + Y * (Y / (4 * c) + F(25, 2)) + 5 * p1 + p2 / 2
YC = {k: [F(x) for x in b['boxes'][k]['YC']] for k in ('core', 'seg', 'O')}; U = {k: F(b['boxes'][k]['U']) for k in YC}
reg1 = {k: (fr(c1['regions'][k]['LY2_up_d9_exact']), fr(c1['regions'][k]['LY3_up_d9_exact'])) for k in YC}
reg2 = {k: (F(c2['regions_d9hi'][k][1]), F(c2['regions_d9hi'][k][0]), F(c2['regions_d9hi'][k][2])) for k in YC}   # c2 order is [Y3, Y2, U]
A2 = {k: reg1[k][0] + reg2[k][0] for k in YC}; A3 = {k: reg1[k][1] + reg2[k][1] for k in YC}; Uu = {k: reg2[k][2] for k in YC}
fw1 = fr(c1['fw_up_d9_exact']) if 'fw_up_d9_exact' in c1 else F(str(c1['fw_up_d9'])); fw2 = F(c2['fw_S33']['lnlo'])
of1 = F(str(c1['of_float'])); of2 = F(c2['of_S33']['float'])
zone = {}
mz = ld('m_zone.json')
if mz:
    zone['R'] = (F(mz['A2']['R']), F(mz['A3']['R']) - 0, F(mz['Uu']['R']))
    zone['M'] = (F(mz['A2']['M']), None, F(mz['Uu']['M']))
for nm in ():                  # (50,60) and (250,350): A2, Ycoef (YC3 + Y3 sup), Uu
    if z1 and z2 and nm in z1 and nm in z2:
        zone[nm] = (fr(z1[nm]['A2']) + fr(z2[nm]['A2']), fr(z1[nm]['Y3']) + fr(z2[nm]['Y3']), fr(z2[nm]['U']))
chk = {}
def ck(name, lhs, rhs):
    chk[name] = dict(ok=lhs <= rhs, lhs=float(lhs), rhs=float(rhs), room_rel=float((rhs - lhs) / abs(rhs)) if rhs else None)
ck('q0 YC0C <= Fq20 G', YC['core'][0], F('3.0154376213665e0'))
ck('q1 YC1C <= Fq21 G', YC['core'][1], F('1.1855212858759e2'))
ck('r0 ramp Ghat <= Fq22 G', Ghat(YC['core'][2] + A2['core'], YaL, cp2[0], 0, 0), F('9.5088494864409e4'))
ck('r1 [28,40]', inv(F(28)**4) * Ghat(YC['core'][2] + A2['core'], YaL, cp2[1], 0, 0), e28 * Gh22)
ck('r2 [40,50]', inv(F(40)**4) * Ghat(YC['core'][2] + A2['core'], Y1L, cp2[2], P1a, P2a), e28 * Gh22)
if 'R' in zone: ck('r3 [50,60]', inv(F(50)**4) * Ghat(YC['core'][2] + zone['R'][0], Y1L, cp2[3], 0, 0), e28 * Gh22)
ck('r4 [60,175]', inv(F(60)**4) * Ghat(YC['seg'][2] + A2['seg'], Y1L, cp2[4], 0, 0), e28 * Gh22)
ck('r5 [175,250]', inv(F(175)**4) * Ghat(YC['seg'][2] + A2['seg'], Y2L, cp2[5], P1b, P2b), e28 * Gh22)
if 'M' in zone: ck('r6 [250,350]', inv(F(250)**4) * Ghat(YC['seg'][2] + zone['M'][0], Y2L, cp2[6], 0, 0), e28 * Gh22)
ck('r7 O', inv(F(350)**4) * Ghat(YC['O'][2] + A2['O'], Y2L, cp2[7], 0, 0), e28 * Gh22)
for k, y, nm in ((0, 28, 'core'), (0, 60, 'seg'), (0, 350, 'O'), (1, 28, 'core'), (1, 60, 'seg'), (1, 350, 'O')):
    ck('c%d %s' % (k, nm), inv(F(y)**4) * YC[nm][k], e28 * (G20 if k == 0 else G21))
ck('YaL: YC3C + A3core', YC['core'][3] + A3['core'], YaL)
ck('Y1L: YC3S + A3seg', YC['seg'][3] + A3['seg'], Y1L)
ck('Y2L: YC3O + A3O', YC['O'][3] + A3['O'], Y2L)
if 'R' in zone: ck('Y1L: [50,60] YC3C + Y3', YC['core'][3] + zone['R'][1], Y1L)
chk['Y2L: [250,350]'] = dict(ok=None, note='via F3 link: YC3S + LY3 + LS3 <= Yz2(tz) <= 5663.153 <= Y2L (m_link.py)')
ck('d0 ramp', (F(137, 100) + dTop + d24) * aminR + U['core'] + Uu['core'], 2 * aminR)
ck('dC [28,40]', rExp2 * ac, 2 * ac - U['core'] - Uu['core'] - cp2[1])
ck('d2 [40,50]', rExp2 * ac, 2 * ac - U['core'] - Uu['core'] - cp2[2])
if 'R' in zone: ck('dR [50,60]', rExp2 * ac, 2 * ac - U['core'] - zone['R'][2] - cp2[3])
ck('dS [60,175]', rExp2 * ac, 2 * aS - U['seg'] - Uu['seg'] - cp2[4])
ck('d5 [175,250]', rExp2 * ac, 2 * aS - U['seg'] - Uu['seg'] - cp2[5])
if 'M' in zone: ck('dM [250,350]', rExp2 * ac, 2 * aS - U['seg'] - zone['M'][2] - cp2[6])
g3 = ld('d3_gen.json')
if g3 and 'k0' in g3:
    d3 = dict(k=[g3['k0'], g3['k1'], g3['k2']], dl=g3['dl'])
if d3 and 'k' in d3:
    k0, k1, k2, dl = (F(x) for x in (d3['k'][0], d3['k'][1], d3['k'][2], d3['dl']))
    ck('dO', 0, 2 * aO - U['O'] - Uu['O'] - cp2[7] - dl * aO)
    ck('k0', k0, kap[0]); ck('k1', k1, kap[1]); ck('k2', k2 + of1 + of2 + Y2L * supRho, kap[2])
else:
    chk['dO, k0..k2'] = dict(ok=None, note='MISSING d3 constants')
ck('fw', fw1 + fw2, footw2)
miss = [n for n in ('R', 'M') if n not in zone]
out = dict(checks=chk, missing_zones=miss, all_ok=all(v['ok'] for v in chk.values() if v['ok'] is not None))
json.dump(out, open(O + 'm_precheck.json', 'w'), indent=1)
for n, v in chk.items(): print('%-28s %s  room %s' % (n, v['ok'], v.get('room_rel')))
print('missing zones:', miss, ' all_ok(present):', out['all_ok'])
