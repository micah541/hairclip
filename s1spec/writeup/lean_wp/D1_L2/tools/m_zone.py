"""fork M: Lean-formula region/zone constants for Reg2 (exact rationals; ln2 >= 0.6931471803, pi <= 63/20, log(6/5) >= 1/6,
log(7/5) >= 2/7).  C2 densities (PW2S33Defs) and C1 (PW2L4Defs) from their consts JSONs.  -> out/m_zone.json"""
import json
from fractions import Fraction as F
O = '/home/claude/s1spec/writeup/lean_wp/D1_L2/out/'
c1 = json.load(open(O + 'c1_consts.json')); c2 = json.load(open(O + 'c2_consts.json'))['consts']; b = json.load(open(O + 'b_consts.json'))
LN2 = F('0.6931471803'); PI = F(63, 20); L65 = F(1, 6); L75 = F(2, 7)
def pr(x): return F(x[0]) + F(x[1]) / LN2 if isinstance(x, list) else F(x)
inv = lambda x: 1 / x
ac = inv((1 + F(11, 100)**2)**2); aS = inv((1 + F(3, 20)**2)**2); aO = inv((1 + F(1, 2)**2)**2)
WsC, WsS, WsO = F(c2['WsC']), F(c2['WsS']), F(c2['WsO'])
mu33c, mu23c, d34c, dlS = F(c2['mu33c']), F(c2['mu23c']), F(c2['d34c']), F(c2['dlS'])
mu33o, mu23o, d34o, dlF = F(c2['mu33o']), F(c2['mu23o']), F(c2['d34o']), F(c2['dlF'])
Z1 = F(583, 500)
muS33g = F('682261067039872211454857675695174387327278589295814036551559') / F('3213876088517980551083924184682325205044405987565585670602752')
muHs2 = F('1299810056455438746068329988272923875453254968534697107833069') / F('25108406941546723055343157692830665664409421777856138051584')
muHs3 = F('986543438317792811394739123499818802601169818991717503170413') / F('6277101735386680763835789423207666416102355444464034512896')
cHs3 = WsO / 6 * 3 * Z1; cHs2 = WsO / 6 * 5 * Z1
cfS = F(13, 25) * F(15, 8) / LN2
KG1 = F(3, 2) / (2 * mu33c) + F(1, 2) / (2 * mu23c) + cfS * F(1, 20) / (5 * WsC)
KQ1 = F(3, 2) * mu33c / 2 + F(9, 4) / (4 * d34c); KR1 = F(1, 2) * mu23c / 2 + F(1, 4) / (4 * d34c); KU1 = 2 * d34c + dlS
KG2 = F(3, 2) / (2 * mu33o) + F(1, 2) / (2 * mu23o) + Z1 * muS33g / 4
KQ2 = F(3, 2) * mu33o / 2 + F(9, 4) / (4 * d34o); KR2 = F(1, 2) * mu23o / 2 + F(1, 4) / (4 * d34o); KU2 = 2 * d34o + dlF
def S33(cc, ss, qq, M, w1, wd1, w2, wd2):
    gs1 = (5 * cc + qq) * w1 + cc * abs(wd1); gs2 = (5 * ss + qq) * w2 + ss * abs(wd2)
    LS3 = KG1 * gs1**2 + KQ1 * cc**2 * M**2 + KG2 * gs2**2 + KQ2 * ss**2 * M**2 + cHs3 / 2 * muHs3 * ss**2 * (M / Z1)**2
    LS2 = KR1 * (5 * cc + qq)**2 * M**2 + KR2 * (5 * ss + qq)**2 * M**2 + cHs2 / 2 * muHs2 * (ss + qq / 5)**2 * (M / Z1)**2
    LSU = KU1 * cc**2 * w1**2 + KU2 * ss**2 * w2**2
    return LS2, LS3, LSU
LY = {k: (pr(c1['regions'][k]['LY2']), pr(c1['regions'][k]['LY3'])) for k in ('core', 'seg', 'O')}
YC3 = {k: F(b['boxes'][k]['YC'][3]) for k in ('core', 'seg', 'O')}
YaL, Y1L, Y2L = F('684.88806856386'), F('858.13333727923'), F('8036.3070959966')
out = {}
reg = {}
reg['C'] = S33(1, 0, 0, F(13, 25), WsC, 0, 0, 0)
wdm = (WsS - WsC) * F(15, 8) / L65
reg['R'] = (KR1 * 25 * F(13, 25)**2, KG1 * (5 * WsS + wdm)**2 + KQ1 * F(13, 25)**2, KU1 * WsS**2)
reg['S'] = S33(1, 0, 0, F(61, 100), WsS, 0, 0, 0)
reg['O'] = S33(0, 1, 0, Z1, 0, 0, WsO, 0)
Qm = PI * F(15, 8) / L75; M = F(61, 100)
W2S = F(b['boxes']['seg']['W2']); K21, K22 = pr(c1['K']['21']), pr(c1['K']['22']); Bq1, Bq2 = pr(c1['Bq']['1']), pr(c1['Bq']['2'])
LY2M = W2S**2 * (K21 + K22) + (5 + Qm)**2 * M**2 * (Bq1 + Bq2)
LS2M = KR1 * (5 + Qm)**2 * M**2 + KR2 * (5 + Qm)**2 * M**2 + cHs2 / 2 * muHs2 * (1 + Qm / 5)**2 * (M / Z1)**2
UuM = max(KU1 * WsS**2, KU2 * WsO**2)
A2 = dict(C=LY['core'][0] + reg['C'][0], R=LY['core'][0] + reg['R'][0], S=LY['seg'][0] + reg['S'][0], M=LY2M + LS2M, O=LY['O'][0] + reg['O'][0])
A3 = dict(C=LY['core'][1] + reg['C'][1], R=LY['core'][1] + reg['R'][1], S=LY['seg'][1] + reg['S'][1], O=LY['O'][1] + reg['O'][1])
Uu = dict(C=reg['C'][2], R=reg['R'][2], S=reg['S'][2], M=UuM, O=reg['O'][2])
chk = {}
def ck(n, l, r): chk[n] = dict(ok=l <= r, lhs=float(l), rhs=float(r), room_rel=float((r - l) / r))
ck('Y core', YC3['core'] + A3['C'], YaL); ck('Y [50,60]', YC3['core'] + A3['R'], Y1L); ck('Y seg', YC3['seg'] + A3['S'], Y1L); ck('Y O', YC3['O'] + A3['O'], Y2L)
U = {k: F(b['boxes'][k]['U']) for k in ('core', 'seg', 'O')}
cp = dict(R=F(382897, 250000) * ac, M=F(641731, 500000) * aS)
ck('dR budget', F(1, 1000) * ac, 2 * ac - U['core'] - Uu['R'] - cp['R'])
ck('dM budget', F(1, 1000) * ac, 2 * aS - U['seg'] - Uu['M'] - cp['M'])
json.dump(dict(A2={k: str(v) for k, v in A2.items()}, A3={k: str(v) for k, v in A3.items()}, Uu={k: str(v) for k, v in Uu.items()},
               A2f={k: float(v) for k, v in A2.items()}, Uuf={k: float(v) for k, v in Uu.items()}, checks=chk), open(O + 'm_zone.json', 'w'), indent=1)
for n, v in chk.items(): print(n, v)
print({k: float(v) for k, v in A2.items()}, {k: float(v) for k, v in Uu.items()})
