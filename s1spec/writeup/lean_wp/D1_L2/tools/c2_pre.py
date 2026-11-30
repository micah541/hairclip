"""D1_L2 fork C2 pre-check (exact rationals): the S33 allocation constants of level 2 in Lean's formulas (= weights_t2.alloc /
l2tree.alloc_arb S33 block + outer foot (H3)-(H6)), from Lean's literals.  ln 2 kept symbolic: etap = 15/(8 ln2); values reported
with LN2LO (d9 lower bound) -> upper bounds of 1/ln2-terms.  Checks vs export nodes footw, outer_foot_N2, W33, F3 row g (Kg, wS, dW).
Usage: python3 -B c2_pre.py"""
import re, json, sys
from fractions import Fraction as F
H = '/mnt/c/Users/micahw/agents/lean/CWFlow/CWFlow/Hairclip/SAD1/'
src = open(H + 'PW0Num.lean').read()
def tab(name):
    m = re.search(r'def %s : ℕ → ℝ\n((?:\s+\| \d+ => [0-9.e\-+]+\n)+)' % name, src)
    return {int(a): F(b) for a, b in re.findall(r'\| (\d+) => ([0-9.e\-+]+)', m.group(1))}
Fa = {k: tab('Fa' + k) for k in 'CSO'}; Fb = {k: tab('Fb' + k) for k in 'CSO'}
Ws = {k: 6 * Fa[k][1] + 11 * Fb[k][0] for k in 'CSO'}
ac = 1 / (1 + F(11, 100) ** 2) ** 2; aO = 1 / (1 + F(1, 2) ** 2) ** 2
sp = open(H + 'PW2Spec.lean').read()
def rat(n): m = re.search(r'def %s : ℝ := (\d+) / (\d+)' % n, sp); return F(int(m.group(1)), int(m.group(2)))
muL4_2, muL4_3, muS33g, muHs2, muHs3 = (rat(n) for n in ('muL4_2', 'muL4_3', 'muS33g', 'muHs2', 'muHs3'))
Z1 = F(1166, 1000); M1c = F(13, 25); M1s = F(61, 100)
HF = F('3.3420330496712e-11'); HS = F('3.9099510203431e-9'); Ceta = F('1.5835312516429e1'); W33 = F('6.0492430208256e0')
footw2 = F('3.1194216376337e3'); ofnode = F('9.945062186016e-8')
LN2LO = F('0.6931471803'); LN2HI = F(108304247, 156250000)
# P1 (core reference), P2 (O reference)
wc, wsS, wO = Ws['C'], Ws['S'], Ws['O']
mu33c, mu23c, d34c, dlS, D, grc = 5 * wc / M1c, wc / M1c, ac / 10 / wc ** 2, ac / 100 / wc ** 2, F(1, 20), 5 * wc
mu33o, mu23o, d34o = 5 * wO / Z1, wO / Z1, aO / 10 / wO ** 2
dlF = F(1, 100) * aO / wO ** 2; c3 = wO / 6 * 3 * Z1; c2 = wO / 6 * 5 * Z1
cfS_over = M1c * F(15, 8)          # cfS = cfS_over / ln2
def P1(M, c, q, w, wd, L2):        # z3, z2, z4 densities of piece P1 at sqrt(chi)=c (L2 = value used for ln 2)
    cfS = cfS_over / L2; g = (5 * c + q) * w + c * wd
    Y3 = F(3, 2) * mu33c / 2 * c * c * M * M + F(3, 2) / (2 * mu33c) * g * g + F(9, 4) * c * c * M * M / (4 * d34c) + F(1, 2) / (2 * mu23c) * g * g + cfS * D * g * g / grc
    X2 = M * (5 * c + q)
    Y2 = F(1, 2) * mu23c / 2 * X2 * X2 + F(1, 4) * X2 * X2 / (4 * d34c)
    U = (2 * d34c + dlS) * c * c * w * w
    return Y3, Y2, U
def P2(M, c, q, w, wd):
    g = (5 * c + q) * w + c * wd
    Y3 = F(3, 2) * mu33o / 2 * c * c * M * M + F(3, 2) / (2 * mu33o) * g * g + F(9, 4) * c * c * M * M / (4 * d34o) + F(1, 2) / (2 * mu23o) * g * g \
        + Z1 / 4 * muS33g * g * g + c3 / 2 * muHs3 * c * c * (M / Z1) ** 2
    X2 = M * (5 * c + q)
    Y2 = F(1, 2) * mu23o / 2 * X2 * X2 + F(1, 4) * X2 * X2 / (4 * d34o) + c2 / 2 * muHs2 * (c + q / 5) ** 2 * (M / Z1) ** 2
    U = (2 * d34o + dlF) * c * c * w * w
    return Y3, Y2, U
out = {}; ok = True
def chk(name, cond, info=''):
    global ok
    ok = ok and cond; print(('PASS ' if cond else 'FAIL ') + name, info); out.setdefault('checks', {})[name] = dict(ok=cond, info=str(info))
for L2n, L2 in (('d9lo', LN2LO), ('d9hi', LN2HI)):
    r = {}
    r['core'] = P1(M1c, 1, 0, wc, 0, L2); r['seg'] = P1(M1s, 1, 0, wsS, 0, L2); r['O'] = P2(Z1, 1, 0, wO, 0)
    out['regions_' + L2n] = {k: [str(float(x)) for x in v] for k, v in r.items()}
fw_S33 = lambda L2: (cfS_over / L2) * grc / (4 * D) + (cfS_over / L2) ** 2 / (4 * dlS)
from math import sqrt
of_S33_noroot = Z1 / 4 * HF / muS33g + (Z1 / 2) ** 2 * HF / (4 * dlF) + c3 / 2 * HS / muHs3 + c2 / 2 * HS / muHs2
of_root = wO / 6 * Z1 * F(sqrt(float(HS * HF)))
# L4 parts (fork C1's formulas = weights_t2 alloc L4 foot / O foot), for the node comparison only
W2C = 2 * Fa['C'][1] + 4 * Fb['C'][0]; W3C = 26 * Fa['C'][1] + 40 * Fb['C'][0] + F(78, 25) * Fa['C'][2] + F(639369, 50000) * Fb['C'][1]
fw_L4 = lambda L2: 2 * M1c * F(15, 8) / L2 * (W2C / (4 * F(1, 2)) + W3C / (4 * F(1, 20)))
of_L4 = Z1 / 2 * HF / muL4_2 + Z1 / 2 * HF / muL4_3
for L2n, L2 in (('lo', LN2LO), ('hi', LN2HI)):
    tot = fw_S33(L2) + fw_L4(L2)
    print('footw (ln2 %s): S33 %.15g + L4 %.15g = %.15g vs node %.15g' % (L2n, fw_S33(L2), fw_L4(L2), tot, footw2))
chk('footw_S33+L4(d9lo) <= footw2', fw_S33(LN2LO) + fw_L4(LN2LO) <= footw2, float(footw2 - fw_S33(LN2LO) - fw_L4(LN2LO)))
oftot = of_S33_noroot + of_root + of_L4
print('outer foot: S33 %.15g (root part %.6g) + L4 %.15g = %.15g vs node %.15g' % (of_S33_noroot + of_root, of_root, of_L4, oftot, ofnode))
chk('of_S33+L4 ~ node', abs(oftot / ofnode - 1) < F(1, 10 ** 10), float(oftot / ofnode - 1))
chk('WsC <= W33', wc <= W33, float(W33 - wc))
chk('WsS <= 8.0014218296859', wsS <= F('8.0014218296859'), float(F('8.0014218296859') - wsS))
chk('WsO - WsS <= 6.8055271469067', wO - wsS <= F('6.8055271469067'), float(F('6.8055271469067') - (wO - wsS)))
chk('WsC <= WsS <= WsO', wc <= wsS <= wO)
KG = F(3, 2) / (2 * mu33o) + F(1, 2) / (2 * mu23o) + Z1 / 4 * muS33g
chk('KG <= Kg literal 0.093380108272694', KG <= F('0.093380108272694'), float(F('0.093380108272694') - KG))
# H4 at O: dlF wO^2 = aO/100
chk('dlF wO^2 = aO/100', dlF * wO ** 2 == aO / 100)
out['consts'] = {k: str(v) for k, v in dict(WsC=wc, WsS=wsS, WsO=wO, mu33c=mu33c, mu23c=mu23c, d34c=d34c, dlS=dlS, mu33o=mu33o, mu23o=mu23o, d34o=d34o,
    dlF=dlF, c3=c3, c2=c2, KG=KG, cfS_times_ln2=cfS_over, of_S33_rational_part=of_S33_noroot).items()}
out['fw_S33'] = dict(form='cfS*grc/(4D) + cfS^2/(4 dlS), cfS = (13/25)(15/8)/ln2', lnlo=str(float(fw_S33(LN2LO))), lnhi=str(float(fw_S33(LN2HI))),
                     coef_1_over_ln2=str(cfS_over * grc / (4 * D)), coef_1_over_ln2sq=str(cfS_over ** 2 / (4 * dlS)))
out['of_S33'] = dict(rational=str(of_S33_noroot), root_term='WsO/6*Z1*sqrt(HS*HF)', float=str(float(of_S33_noroot + of_root)))
out['all_ok'] = ok
json.dump(out, open('/home/claude/s1spec/writeup/lean_wp/D1_L2/out/c2_consts.json', 'w'), indent=1)
print('ALL OK' if ok else 'SOME FAIL')
