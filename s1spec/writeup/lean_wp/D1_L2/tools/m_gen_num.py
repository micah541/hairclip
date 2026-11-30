"""fork M: append the Nums2 instance and the Reg2 numeric facts to SAD1/PW2Num.lean (head written by hand, kept above the marker)."""
H = '/mnt/c/Users/micahw/agents/lean/CWFlow/CWFlow/Hairclip/SAD1/PW2Num.lean'
src = open(H).read()
MARK = '/-! ### GENERATED below (tools/m_gen_num.py) -/'
head = src.split(MARK)[0] if MARK in src else src
comp = 'S2C S3C SUC S3R SUR S2S S3S S2O S3O SUO Qm S2M L2M CAa CBa CCa CAb'.split()
eqs = ['%s_eq' % n for n in 'YC0C YC1C YC2C YC3C UC YC0S YC1S YC2S YC3S US YC0O YC1O YC2O YC3O UO'.split()]
eqs += ['C1_%s_eq' % n for n in 'LY2C LY3C LY2S LY3S LY2O LY3O LY3a LY3b K21 K22 Bq1 Bq2 fw of'.split()]
eqs += ['C2_%s_eq' % n for n in 'KG1 KQ1 KR1 KU1 KG2 KQ2 KR2 KU2 fw'.split()] + ['D3_%s_eq' % n for n in 'k0 k1 k2 dl'.split()] + ['rExp2']
num = ('PW0.Ghat cp2 bcR bcC bc4050 bc5060 bcS bc175 bcM bcO P1a P2a P1b P2b YaL Y1L Y2L e28 Asm2.Gh22 G20 G21 kap20 kap21 kap22 '
       'ac PW0.aS PW0.aO Asm0.aminR Asm2.deltaTop Asm2.delta24 supRho Asm2.footw2 Z1 cHs2 cHs3 muHs2 muHs3 WsC WsS WsO '
       'PW0.FaC PW0.FbC PW0.FaS PW0.FbS PW0.FaO PW0.FbO W2S PW1.HFl C2.HSl dlF muS33g rExp2').split()
tac = ['  simp only [%s]' % ', '.join(comp), '  simp only [%s]' % ', '.join(eqs), '  norm_num [%s]' % ', '.join(num),
       '  nlinarith [PW1.etap_pos, etap_le, etap_sq_le]']
tac_try = ['  simp only [%s] <;> simp only [%s] <;> norm_num [%s] <;> nlinarith [PW1.etap_pos, etap_le, etap_sq_le]' % (', '.join(comp), ', '.join(eqs), ', '.join(num))]
def thm(name, stmt):
    return ['theorem %s : %s := by' % (name, stmt), '  try simp only [%s]' % ', '.join(comp), '  try simp only [%s]' % ', '.join(eqs),
            '  norm_num [%s] <;> nlinarith [PW1.etap_pos, etap_le, etap_sq_le]' % ', '.join(num), '']
YC = 'B.YC0C B.YC1C B.YC2C B.UC B.YC0S B.YC1S B.YC2S B.US B.YC0O B.YC1O B.YC2O B.UO'
A = '(C1.LY2C + S2C) (C1.LY2C + S2C) (C1.LY2S + S2S) (L2M + S2M) (C1.LY2O + S2O) SUC SUR SUR SUR SUO'
F = 'C1.fw C2.fw C1.of C2.of D3.k0 D3.k1 D3.k2 D3.dl'
fields = dict(
 nn1='0 ≤ B.YC0C ∧ 0 ≤ B.YC1C ∧ 0 ≤ B.YC0S ∧ 0 ≤ B.YC1S ∧ 0 ≤ B.YC0O ∧ 0 ≤ B.YC1O',
 nn2='0 ≤ B.YC2C + (C1.LY2C + S2C) ∧ 0 ≤ B.YC2C + (C1.LY2C + S2C) ∧ 0 ≤ B.YC2S + (C1.LY2S + S2S) ∧ 0 ≤ B.YC2S + (L2M + S2M) ∧ 0 ≤ B.YC2O + (C1.LY2O + S2O)',
 kn='0 ≤ D3.k0 ∧ 0 ≤ D3.k1 ∧ 0 ≤ D3.k2',
 r0='PW0.Ghat (B.YC2C + (C1.LY2C + S2C)) YaL (cp2 0) 0 0 ≤ 9.5088494864409e4',
 q0='B.YC0C ≤ 3.0154376213665e0', q1='B.YC1C ≤ 1.1855212858759e2',
 r1='((28 : ℝ) ^ 4)⁻¹ * PW0.Ghat (B.YC2C + (C1.LY2C + S2C)) YaL (cp2 1) 0 0 ≤ e28 * Asm2.Gh22',
 r2='((40 : ℝ) ^ 4)⁻¹ * PW0.Ghat (B.YC2C + (C1.LY2C + S2C)) Y1L (cp2 2) P1a P2a ≤ e28 * Asm2.Gh22',
 r3='((50 : ℝ) ^ 4)⁻¹ * PW0.Ghat (B.YC2C + (C1.LY2C + S2C)) Y1L (cp2 3) 0 0 ≤ e28 * Asm2.Gh22',
 r4='((60 : ℝ) ^ 4)⁻¹ * PW0.Ghat (B.YC2S + (C1.LY2S + S2S)) Y1L (cp2 4) 0 0 ≤ e28 * Asm2.Gh22',
 r5='((175 : ℝ) ^ 4)⁻¹ * PW0.Ghat (B.YC2S + (C1.LY2S + S2S)) Y2L (cp2 5) P1b P2b ≤ e28 * Asm2.Gh22',
 r6='((250 : ℝ) ^ 4)⁻¹ * PW0.Ghat (B.YC2S + (L2M + S2M)) Y2L (cp2 6) 0 0 ≤ e28 * Asm2.Gh22',
 r7='((350 : ℝ) ^ 4)⁻¹ * PW0.Ghat (B.YC2O + (C1.LY2O + S2O)) Y2L (cp2 7) 0 0 ≤ e28 * Asm2.Gh22',
 c0C='((28 : ℝ) ^ 4)⁻¹ * B.YC0C ≤ e28 * G20', c0S='((60 : ℝ) ^ 4)⁻¹ * B.YC0S ≤ e28 * G20', c0O='((350 : ℝ) ^ 4)⁻¹ * B.YC0O ≤ e28 * G20',
 c1C='((28 : ℝ) ^ 4)⁻¹ * B.YC1C ≤ e28 * G21', c1S='((60 : ℝ) ^ 4)⁻¹ * B.YC1S ≤ e28 * G21', c1O='((350 : ℝ) ^ 4)⁻¹ * B.YC1O ≤ e28 * G21',
 d0='(bcR + Asm2.deltaTop + Asm2.delta24) * Asm0.aminR + B.UC + SUC ≤ 2 * Asm0.aminR',
 dC='rExp 2 * ac ≤ 2 * ac - B.UC - SUC - cp2 1', d2='rExp 2 * ac ≤ 2 * ac - B.UC - SUC - cp2 2',
 dR='rExp 2 * ac ≤ 2 * ac - B.UC - SUR - cp2 3', dS='rExp 2 * ac ≤ 2 * PW0.aS - B.US - SUR - cp2 4',
 d5='rExp 2 * ac ≤ 2 * PW0.aS - B.US - SUR - cp2 5', dM='rExp 2 * ac ≤ 2 * PW0.aS - B.US - SUR - cp2 6',
 dO='0 ≤ 2 * PW0.aO - B.UO - SUO - cp2 7 - D3.dl * PW0.aO',
 k0='D3.k0 ≤ kap20', k1='D3.k1 ≤ kap21',
 k2r='D3.k2 + C1.of + (Z1 / 4 * PW1.HFl / muS33g + (Z1 / 2) ^ 2 * PW1.HFl / (4 * dlF) + cHs3 / 2 * C2.HSl / muHs3 + cHs2 / 2 * C2.HSl / muHs2 + WsO / 6 * Z1 * 3.6150e-10) + Y2L * supRho ≤ kap22',
 fw='C1.fw + C2.fw ≤ Asm2.footw2',
 hYc='B.YC3C + (C1.LY3C + S3C) ≤ YaL', hYr='B.YC3C + (C1.LY3C + S3R) ≤ Y1L', hYs='B.YC3S + (C1.LY3S + S3S) ≤ Y1L',
 hYo='B.YC3O + (C1.LY3O + S3O) ≤ Y2L',
 hU='C2.KU2 * WsO ^ 2 ≤ C2.KU1 * WsS ^ 2', hF='(5.6631530503167e3 : ℝ) ≤ Y2L')
out = [MARK, '', 'set_option linter.unusedSimpArgs false', 'set_option linter.unusedTactic false', 'set_option linter.unreachableTactic false', 'set_option linter.unnecessarySeqFocus false', '', 'theorem rExp2 : rExp 2 = 1 / 1000 := by simp [rExp]', '']
for k, v in fields.items():
    parts = v.split(' ∧ ')
    if len(parts) == 1: out += thm('n_' + k, v)
    else:
        for i, pv in enumerate(parts): out += thm('n_%s_%d' % (k, i), pv)
        out += ['theorem n_%s : %s := ⟨%s⟩' % (k, v, ', '.join('n_%s_%d' % (k, i) for i in range(len(parts)))), '']
link = dict(ha='CAa B.YC3S ≤ 8.4096366057958e2 + 1.1901112992203e1 / Real.log 2',
            hb='CBa ≤ 2.2013882107988e1 + 1.031900729494e0 / Real.log 2',
            hc='CCa ≤ 2.2013882106975e0 + 1.0319007237768e-1 / Real.log 2',
            hd='CAb B.YC3S ≤ 1.8059374786437e3 + 0 / Real.log 2')
for k, v in link.items():
    out += ['theorem n_%s : %s := by' % (k, v), '  simp only [div_log2]'] + thm('x', 'x')[1:]
out += ['/-- **The numeric facts of `pw2_of_specs`.** -/',
        'theorem nums2 : Nums2 %s %s %s where' % (YC, A, F),
        '  nn := n_nn1', '  nn2 := n_nn2', '  kn := n_kn', '  r0 := n_r0', '  q0 := n_q0', '  q1 := n_q1'] + \
       ['  %s := n_%s' % (k, k) for k in 'r1 r2 r3 r4 r5 r6 r7 c0C c0S c0O c1C c1S c1O d0 dC d2 dR dS d5 dM dO k0 k1'.split()] + \
       ['  k2 := le_trans (by have := C2_of_le; linarith) n_k2r', '  fw := n_fw', '',
        '/-- info: \'CWFlow.Hairclip.Step3.SA.D1.PW2.M.nums2\' depends on axioms: [propext, Classical.choice, Quot.sound] -/',
        '#guard_msgs (whitespace := lax) in #print axioms nums2', '', 'end CWFlow.Hairclip.Step3.SA.D1.PW2.M', '']
open(H, 'w').write(head.rstrip() + '\n\n' + '\n'.join(out)); print('ok')
