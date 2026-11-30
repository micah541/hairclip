"""D1_L2 fork C1 pre-check (exact rationals; ln 2 kept symbolic as pairs (r0, r1) = r0 + r1/ln 2): the level-2 localised L4
allocation (groups r = 2, 3) in Lean's form, vs the chain (weights_t2.alloc + O foot, arb, true ln 2).
Lean densities (PW2L4Defs.lean):
  LY2 = chi1 W2f^2 K21 + g1^2 M1f^2 (1/(2 mb21) + 1/(2 mb31)) + chi2 W2f^2 K22 + g2^2 M1f^2 (1/(2 mb22) + 1/(2 mb32))
  LY3 = chi1 W3f^2 K31 + chi1 M1f^2 3 (1/(2 ma21) + 1/(2 ma31)) + chi2 W3f^2 K32 + chi2 M1f^2 3 (1/(2 ma22) + 1/(2 ma32))
  LU = 0 (n = 4: no z4 product in the L4 identity at level 2)
  piece 1 (core constants): ma_r1 = (13/25)/WrC, mb_r1 = 5 (13/25)/WrC, e_r1 = 2 cf D_r/WrC (D_2 = 1/2, D_3 = 1/20), cf = 2 (13/25)(15/8)/ln2
  piece 2 (O constants): ma_r2 = Z1/WrO, mb_r2 = 5 Z1/WrO, e_r2 = Z1 muL4_r, Z1 = 583/500
  K_rp = 3 ma/2 + mb/2 + e/2;  fw = cf (W2C/(4 D_2) + W3C/(4 D_3));  of = Z1 HF/(2 muL4_2) + Z1 HF/(2 muL4_3), HF = NumD1 literal.
Usage: (ulimit -v 800000; nice -n 19 python3 -B c1_pre.py)"""
import sys, os, re, json
from fractions import Fraction as F
H = '/mnt/c/Users/micahw/agents/lean/CWFlow/CWFlow/Hairclip/SAD1/'
OUT = '/home/claude/s1spec/writeup/lean_wp/D1_L2/out/c1_consts.json'
num = open(H + 'PW0Num.lean').read()
def lits(name):
    m = re.search(r'def ' + name + r' : ℕ → ℝ\n((?:  \| \d => [0-9.e\-+]+\n)+)', num)
    return {int(a): F(b) for a, b in re.findall(r'\| (\d) => ([0-9.e\-+]+)', m.group(1))}
Fa = {X: lits('Fa' + X) for X in 'CSO'}; Fb = {X: lits('Fb' + X) for X in 'CSO'}
# PW2W formulas (checked against the Lean text below)
W2 = {X: 2 * Fa[X][1] + 4 * Fb[X][0] for X in 'CSO'}
W3 = {'C': 26 * Fa['C'][1] + 40 * Fb['C'][0] + F(78, 25) * Fa['C'][2] + F(639369, 50000) * Fb['C'][1],
      'S': 26 * Fa['S'][1] + 40 * Fb['S'][0] + F(78, 25) * Fa['S'][2] + F(211122, 15625) * Fb['S'][1],
      'O': 6 * Fa['O'][2] + 26 * Fa['O'][1] + 40 * Fb['O'][0] + F(32489889, 1250000) * Fb['O'][1]}
w = open(H + 'PW2W.lean').read()
for s in ['def W2C : ℝ := 2 * PW0.FaC 1 + 4 * PW0.FbC 0', 'def W3C : ℝ := 26 * PW0.FaC 1 + 40 * PW0.FbC 0 + 78 / 25 * PW0.FaC 2 + 639369 / 50000 * PW0.FbC 1',
          'def W3S : ℝ := 26 * PW0.FaS 1 + 40 * PW0.FbS 0 + 78 / 25 * PW0.FaS 2 + 211122 / 15625 * PW0.FbS 1',
          'def W3O : ℝ := 6 * PW0.FaO 2 + 26 * PW0.FaO 1 + 40 * PW0.FbO 0 + 32489889 / 1250000 * PW0.FbO 1',
          'def W2S : ℝ := 2 * PW0.FaS 1 + 4 * PW0.FbS 0', 'def W2O : ℝ := 2 * PW0.FaO 1 + 4 * PW0.FbO 0']:
    assert s in w, s
spec = open(H + 'PW2Spec.lean').read()
muL4 = {r: F(*map(int, re.search(r'def muL4_%d : ℝ := (\d+) / (\d+)' % r, spec).groups())) for r in (2, 3)}
HF = F('3.3420330496712e-11')
assert 'HF : ∀ t ∈ Icc (0 : ℝ) 1, 4 * epsOmY (yO t) * (LemmaO.sPoly1 t / Real.log 2) ^ 2 ≤ 3.3420330496712e-11' in open(H + 'NumD1.lean').read()
Z1 = F(583, 500); M1C = F(13, 25); M1S = F(61, 100); D = {2: F(1, 2), 3: F(1, 20)}
CF1 = 2 * M1C * F(15, 8)                     # cf = CF1 / ln 2
Wr = {2: W2, 3: W3}
# pairs (r0, r1) = r0 + r1/ln2
def P(a, b=F(0)): return (F(a), F(b))
def add(*xs): return (sum((x[0] for x in xs), F(0)), sum((x[1] for x in xs), F(0)))
def sc(c, x): return (c * x[0], c * x[1])
ma = {(r, 1): M1C / Wr[r]['C'] for r in (2, 3)}; mb = {(r, 1): 5 * M1C / Wr[r]['C'] for r in (2, 3)}
ma.update({(r, 2): Z1 / Wr[r]['O'] for r in (2, 3)}); mb.update({(r, 2): 5 * Z1 / Wr[r]['O'] for r in (2, 3)})
e = {(r, 1): P(0, 2 * CF1 * D[r] / Wr[r]['C']) for r in (2, 3)}; e.update({(r, 2): P(Z1 * muL4[r]) for r in (2, 3)})
K = {k: add(P(3 * ma[k] / 2 + mb[k] / 2), sc(F(1, 2), e[k])) for k in ma}
Bq = {p: 1 / (2 * mb[(2, p)]) + 1 / (2 * mb[(3, p)]) for p in (1, 2)}        # coefficient of g_p^2 M^2 in LY2
Aq = {p: 3 * (1 / (2 * ma[(2, p)]) + 1 / (2 * ma[(3, p)])) for p in (1, 2)}  # coefficient of chi_p M^2 in LY3
fw = P(0, CF1 * (W2['C'] / (4 * D[2]) + W3['C'] / (4 * D[3])))
of = Z1 * HF / (2 * muL4[2]) + Z1 * HF / (2 * muL4[3])
def LY(chi1, chi2, g1sq, g2sq, X, M):
    """LY2, LY3 at a point with partition values (exact rationals), region weights X, M1f = M"""
    y2 = add(sc(chi1 * W2[X] ** 2, K[(2, 1)]), P(g1sq * M * M * Bq[1]), sc(chi2 * W2[X] ** 2, K[(2, 2)]), P(g2sq * M * M * Bq[2]))
    y3 = add(sc(chi1 * W3[X] ** 2, K[(3, 1)]), P(chi1 * M * M * Aq[1]), sc(chi2 * W3[X] ** 2, K[(3, 2)]), P(chi2 * M * M * Aq[2]))
    return y2, y3
reg = {'core': LY(1, 0, 25, 0, 'C', M1C), 'seg': LY(1, 0, 25, 0, 'S', M1S), 'O': LY(0, 1, 0, 25, 'O', Z1)}
LN2LO = F('0.6931471803')                     # Real.log_two_gt_d9
def up(x): return x[0] + x[1] / LN2LO          # upper value (r1 >= 0 everywhere here)
for x in [fw] + [v for k in reg for v in reg[k]]: assert x[1] >= 0
# ---------------- chain comparison (arb, true ln 2)
C = '/home/claude/s1spec/writeup/lemmaU/bulk/fix13_v37chain/t2_A'
sys.path.insert(0, C + '/rigor'); sys.dont_write_bytecode = True
cwd = os.getcwd(); os.chdir(C)
import weights_t2 as WT, arlib as L
from arlib import WX, Q_, A, arb
os.chdir(cwd)
T = WX.build_tables(); LN2 = arb(2).log()
def ab(x): return arb(x[0].numerator) / x[0].denominator + arb(x[1].numerator) / x[1].denominator / LN2
def fa(q): return arb(q.numerator) / q.denominator
RC = WT.Reg('core', '11/100', '52/100', '1/20', '1/50', '52/100'); RS = WT.Reg('seg', '15/100', '52/100', '8/100', '161/1000', '61/100')
RO = WT.Reg('O', '1/2', '1', '162/1000', '331/500', '1166/1000')
dd = {}
for nm, R in (('core', RC), ('seg', RS), ('O', RO)):
    d = R.level(T, 2); d['M1'] = R.M1; d['amin'] = R.amin; dd[nm] = d
CC = WT.piece_constants([dd['core'], dd['seg']], 2); CO = WT.piece_constants(dd['O'], 2)
def l4only(d): x = dict(d); x['S33'] = arb(0); return x
etap = A(Q_(15, 8)) / LN2; M1r = A(Q_(52, 100))
rep = {}; ok = True
def cmp(tag, lean, chain, rtol=1e-11):
    global ok
    rel = abs(float(((lean - chain) / chain).mid())); good = rel < rtol; ok = ok and good
    rep[tag] = dict(lean=float(lean.mid()), chain=float(chain.mid()), rel=rel, ok=good); return good
for nm, CCx, ft in (('core', CC, (M1r, etap)), ('seg', CC, (M1r, etap)), ('O', CO, None)):
    YC, used, fwc = WT.alloc(l4only(dd[nm]), CCx, 2, foot=ft)
    assert used == 0 or abs(float(used.mid())) == 0
    y2, y3 = YC[2], YC[3]
    if nm == 'O':                                   # chain O foot with the chain's mu vs Lean's muL4 (compared separately)
        for r in (2, 3):
            Wo = dd['O']['L4'][r]; muc = (dd['O']['YC'][r] + 1) / (RO.M1 * Wo * Wo)
            rep['O_mu_%d_lean_over_chain' % r] = float((fa(muL4[r]) / muc).mid())
            (YC.__setitem__(r, YC[r] + RO.M1 / 2 * fa(muL4[r]) * Wo * Wo))
        y2, y3 = YC[2], YC[3]
    cmp(nm + '/LY2', ab(reg[nm][0]), y2); cmp(nm + '/LY3', ab(reg[nm][1]), y3)
    if nm == 'core': cmp('fw', ab(fw), fwc)
# zone [250,350]: side a = seg data, core constants, foot; side b = seg data, O constants, + halves (H1),(H2) (Lean route)
import math
for t in (F(1, 7), F(1, 3), F(1, 2), F(4, 5), F(9, 10)):
    tt = fa(t); th = arb.pi() / 2 * WT.S_(tt); c2 = th.cos() ** 2; s2 = th.sin() ** 2
    q = arb.pi() * abs(WT.S1_(tt)) / (arb(7) / 5).log()
    YA, _, _ = WT.alloc(l4only(dd['seg']), CC, 2, chi=c2, q=q, foot=(M1r, etap))
    YB, _, _ = WT.alloc(l4only(dd['seg']), CO, 2, chi=s2, q=q, YC=YA)
    for r in (2, 3): YB[r] += RO.M1 / 2 * fa(muL4[r]) * s2 * dd['seg']['L4'][r] ** 2
    # Lean at the same point (float partition -> evaluate the Lean formula in arb)
    g1 = 5 * th.cos().__abs__() + q; g2 = 5 * th.sin().__abs__() + q
    def lean(rk):
        X, Mq = 'S', M1S
        if rk == 2: return (c2 * fa(W2[X]) ** 2 * ab(K[(2, 1)]) + g1 ** 2 * fa(Mq * Mq * Bq[1]) + s2 * fa(W2[X]) ** 2 * ab(K[(2, 2)]) + g2 ** 2 * fa(Mq * Mq * Bq[2]))
        return (c2 * fa(W3[X]) ** 2 * ab(K[(3, 1)]) + c2 * fa(Mq * Mq * Aq[1]) + s2 * fa(W3[X]) ** 2 * ab(K[(3, 2)]) + s2 * fa(Mq * Mq * Aq[2]))
    cmp('zone t=%s/LY2' % t, lean(2), YB[2]); cmp('zone t=%s/LY3' % t, lean(3), YB[3])
cmp('of(lean HF lit) vs chain-form with lean mu', fa(of), sum((RO.M1 / 2 * fa(HF) / fa(muL4[r]) for r in (2, 3)), arb(0)))
def s(x): return [str(x[0]), str(x[1])]
out = dict(note=__doc__, ok=ok, ln2_lower='0.6931471803 (Real.log_two_gt_d9)', pairs='value = r0 + r1/ln2',
           W2={k: str(v) for k, v in W2.items()}, W3={k: str(v) for k, v in W3.items()}, muL4={r: str(v) for r, v in muL4.items()},
           K={'%d%d' % k: s(v) for k, v in K.items()}, ma={'%d%d' % k: str(v) for k, v in ma.items()}, mb={'%d%d' % k: str(v) for k, v in mb.items()},
           Bq={p: str(v) for p, v in Bq.items()}, Aq={p: str(v) for p, v in Aq.items()},
           regions={k: dict(LY2=s(v[0]), LY3=s(v[1]), LY2_up_d9=float(up(v[0])), LY3_up_d9=float(up(v[1])),
                            LY2_up_d9_exact=str(up(v[0])), LY3_up_d9_exact=str(up(v[1]))) for k, v in reg.items()},
           zone_250_350=dict(LY3='c^2*(W3S^2 K31 + M1S^2 Aq1) + s^2*(W3S^2 K32 + M1S^2 Aq2)  [no q term]',
                             LY3_side_a=s(add(sc(W3['S'] ** 2, K[(3, 1)]), P(M1S * M1S * Aq[1]))),
                             LY3_side_b=s(add(sc(W3['S'] ** 2, K[(3, 2)]), P(M1S * M1S * Aq[2]))),
                             LY2='c^2 W2S^2 K21 + (5|c|+Q)^2 M1S^2 Bq1 + s^2 W2S^2 K22 + (5|s|+Q)^2 M1S^2 Bq2, Q = 2|thd|'),
           fw=s(fw), fw_up_d9=float(up(fw)), fw_up_d9_exact=str(up(fw)), of=str(of), of_float=float(of), checks=rep)
json.dump(out, open(OUT, 'w'), indent=1)
for k, v in rep.items(): print(k, v)
print('fw_up', float(up(fw)), 'of', float(of)); print({k: (float(up(v[0])), float(up(v[1]))) for k, v in reg.items()})
print('ALL OK' if ok else 'FAIL')
