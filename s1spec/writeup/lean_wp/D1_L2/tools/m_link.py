"""fork M: pre-check of the F3 link on (ln250, ln350): YC3S + LY3 + LS3 <= Yz2(tz s), coefficient by coefficient, values as pairs
r0 + r1/ln2 (exact), compared with ln2 in Mathlib's d9 interval [0.6931471803, 0.6931471808]."""
import json
from fractions import Fraction as F
O = '/home/claude/s1spec/writeup/lean_wp/D1_L2/out/'
c1 = json.load(open(O + 'c1_consts.json')); c2 = json.load(open(O + 'c2_consts.json'))['consts']; b = json.load(open(O + 'b_consts.json'))
LO, HI = F('0.6931471803'), F('0.6931471808')
P = lambda r0, r1=0: (F(r0), F(r1))
add = lambda a, b: (a[0] + b[0], a[1] + b[1]); sc = lambda k, a: (k * a[0], k * a[1])
def le(a, b):     # a <= b for all ln2 in [LO, HI]
    d0, d1 = a[0] - b[0], a[1] - b[1]
    w = d0 + d1 / LO if d1 > 0 else d0 + d1 / HI
    return w <= 0, float(-w)
WsC, WsS, WsO = F(c2['WsC']), F(c2['WsS']), F(c2['WsO'])
mu33c, mu23c, d34c = F(c2['mu33c']), F(c2['mu23c']), F(c2['d34c']); mu33o, mu23o, d34o = F(c2['mu33o']), F(c2['mu23o']), F(c2['d34o'])
Z1 = F(583, 500); M = F(61, 100)
muHs3 = F('986543438317792811394739123499818802601169818991717503170413') / F('6277101735386680763835789423207666416102355444464034512896')
cHs3 = WsO / 6 * 3 * Z1
KG1 = add(P(F(3, 2) / (2 * mu33c) + F(1, 2) / (2 * mu23c)), P(0, F(13, 25) * F(15, 8) * F(1, 20) / (5 * WsC)))
KQ1 = F(3, 2) * mu33c / 2 + F(9, 4) / (4 * d34c); KQ2 = F(3, 2) * mu33o / 2 + F(9, 4) / (4 * d34o)
YC3S = F(b['boxes']['seg']['YC'][3])
LY3a = tuple(F(x) for x in c1['zone_250_350']['LY3_side_a']) if isinstance(c1['zone_250_350']['LY3_side_a'], list) else tuple(F(x) for x in eval(c1['zone_250_350']['LY3_side_a']))
LY3b = tuple(F(x) for x in eval(c1['zone_250_350']['LY3_side_b'])) if isinstance(c1['zone_250_350']['LY3_side_b'], str) else tuple(F(x) for x in c1['zone_250_350']['LY3_side_b'])
ex = json.load(open('/home/claude/s1spec/step3nl_v4c_d1export_L2c/out/d1_export_L2c.json'))['fields']['F3/zone_250_350/2/Ycoef_sup']
rows = ex['comps'] if isinstance(ex['comps'], list) else eval(ex['comps'])
a = rows[0]; bb = rows[1]; g = rows[2]
Aa, Ba, Ca = P(a[1], a[2]), P(a[3], a[4]), P(a[5], a[6]); Ab = P(bb[1], bb[2])
ours = dict(Aa=add(add(P(YC3S), LY3a), add(sc(25 * WsS**2, KG1), P(KQ1 * M**2))), Ba=sc(10 * WsS**2, KG1), Ca=sc(WsS**2, KG1),
            Ab=add(add(P(YC3S), LY3b), P(KQ2 * M**2 + cHs3 / 2 * muHs3 * (M / Z1)**2)))
res = {}
for k, Y in (('Aa', Aa), ('Ba', Ba), ('Ca', Ca), ('Ab', Ab)):
    ok, room = le(ours[k], Y); res[k] = dict(ok=ok, room_abs=room, ours=float(ours[k][0] + ours[k][1] / LO), field=float(Y[0] + Y[1] / LO))
json.dump(res, open(O + 'm_link.json', 'w'), indent=1)
for k, v in res.items(): print(k, v)
