"""UNITM_S1: the (a, b) part of `ModM/Final.lean` (imported by gen_final.py)."""
SV = ['m.S0', 'm.S1', 'm.S2', 'm.S3']
NR = {'U': 4, 'R': 3}


def JT(i):
    return (f'Jq{i} C m.A m.W1 m.B + C.n1_{i} * (C.tauA0 + C.tauA1 * 0.0005) * C.fac * (m.A * m.W1) '
            f'+ C.n2_{i} * 0.0005 * (C.tauA0 + C.tauA1 * 0.0005) * C.fac * m.A ^ 2 + C.gam{i} * (C.tauQ * m.Q)')


def stg(f, i, upto=None):
    nr = NR[f] if upto is None else upto
    return ' + '.join(f'(C.cst{f}{i}_{r} + C.gam{i} * C.tauS{f}{r}) * {SV[r]}' for r in range(nr))


def gen_ab(f):
    Sstr = 'MStripU' if f == 'U' else 'MStripR'
    nr = NR[f]
    if f == 'U':
        stripAB = ('(CE.SF_ab_0 + CE.SF_ab_al * m.al) * m.S0 + CE.SF_ab_1 * m.S1 + CE.SF_ab_2 * m.S2 '
                   '+ CE.SF_ab_3 * m.S3')
    else:
        stripAB = 'C.stripABR2'
    out = []
    for fine in (False, True):
        nm = f'abFine_{f}' if fine else f'ab_{f}'
        if fine:
            hyp = ('{y1 y2 : ℝ} (hy1 : y1 * v.m00 + y2 * v.m01 = m.l0) (hy2 : y1 * v.m01 + y2 * v.m11 = m.l1) :\n'
                   '    Real.sqrt ((m.a - y1) ^ 2 + (m.b - y2) ^ 2) ≤ (C2.DAB + CE.CAB0_dlead + CE.MAB * m.al) * m.A')
        else:
            hyp = ':\n    Real.sqrt (m.a ^ 2 + m.b ^ 2) ≤ (CE.CAB0 + CE.CAB0_dlead + CE.MAB * m.al) * m.A'
        L = [f'''/-- **`{nm}`** ({f}-form). -/
theorem {nm} (h : ModArith C CE C2) (g : GramMem C v) (bx : MBox m) (P : MPieces C C2 v m) (Sp : {Sstr} C m)
    (NL : NlPairV C v m) {hyp}
      + CE.QAB * m.Q + ({stripAB}) + CE.PHIAB * m.Fn := by
  have o := g.out h
  have NL' := NL
  obtain ⟨la0, la1, la2, ⟨t, ht, hl⟩, hl2, hn0, hn1, hn2⟩ := NL'
  have r0 := rest_{f}_0 h g bx P Sp NL hn0
  have r1 := rest_{f}_1 h g bx P Sp NL hn1
  have lv := la_vec h bx ht hl''']
        if fine:
            L.append('''  have hD : detM v ≠ 0 := (lt_of_lt_of_le h.kIdet_p o.o_det.1).ne'
  have ey1 : y1 = Mi00 v * m.l0 + Mi01 v * m.l1 := by
    linear_combination Mi00 v * hy1 + Mi01 v * hy2 - y1 * MMi00 hD - y2 * MMi10 hD
  have ey2 : y2 = Mi01 v * m.l0 + Mi11 v * m.l1 := by
    linear_combination Mi01 v * hy1 + Mi11 v * hy2 - y1 * MMi01 hD - y2 * MMi11 hD
  have l0b : |m.l0| ≤ C.cj0 * m.A := by
    have e := P.lin 1 0
    have g1 := mul_le_mul_of_nonneg_right (g.gp00.2.trans h.cj0_sq) (sq_nonneg m.A)
    refine abs_le_of_sq_le (mul_nonneg h.cj0_n bx.A0) (le_refl _) ?_
    linarith
  have l1b : |m.l1| ≤ C.cj1 * m.A := by
    have e := P.lin 0 1
    have g1 := mul_le_mul_of_nonneg_right (g.gp11.2.trans h.cj1_sq) (sq_nonneg m.A)
    refine abs_le_of_sq_le (mul_nonneg h.cj1_n bx.A0) (le_refl _) ?_
    linarith
  have D0 : |Lin0 v m - y1| ≤ (C.dHMm00 * C.cj0 + C.dHMm01 * C.cj1 + C.Hm02 * C2.EPS1) * m.A := by
    have e : Lin0 v m - y1 = dHM00 v * m.l0 + dHM01 v * m.l1 + H02 v * m.l2 := by
      rw [ey1]; unfold Lin0 H00 H01; ring
    rw [e]
    have := abs_dot3_le o.o_dHMm00 o.o_dHMm01 o.o_Hm02 l0b l1b P.lin3
    linarith
  have D1 : |Lin1 v m - y2| ≤ (C.dHMm10 * C.cj0 + C.dHMm11 * C.cj1 + C.Hm12 * C2.EPS1) * m.A := by
    have e : Lin1 v m - y2 = dHM10 v * m.l0 + dHM11 v * m.l1 + H12 v * m.l2 := by
      rw [ey2]; unfold Lin1 H10 H11; ring
    rw [e]
    have := abs_dot3_le o.o_dHMm10 o.o_dHMm11 o.o_Hm12 l0b l1b P.lin3
    linarith
  have lead := (vec_abs D0 D1).trans (vec_scale bx.A0 h.dabV_n h.dabV_sq)
  have ldab := mul_le_mul_of_nonneg_right h.DAB_ub bx.A0
  obtain ⟨X0, hX0⟩ : ∃ X0 : ℝ, X0 = Lin0 v m - y1 := ⟨_, rfl⟩
  obtain ⟨X1, hX1⟩ : ∃ X1 : ℝ, X1 = Lin1 v m - y2 := ⟨_, rfl⟩
  rw [← hX0, ← hX1] at lead
  have ea : m.a - y1 = X0 + la0 + (m.a - Lin0 v m - la0) := by rw [hX0]; ring
  have eb : m.b - y2 = X1 + la1 + (m.b - Lin1 v m - la1) := by rw [hX1]; ring''')
        else:
            L.append('''  have lead := lin_vec h g bx P
  have ldab := mul_le_mul_of_nonneg_right h.CAB0_ub bx.A0
  obtain ⟨X0, hX0⟩ : ∃ X0 : ℝ, X0 = Lin0 v m := ⟨_, rfl⟩
  obtain ⟨X1, hX1⟩ : ∃ X1 : ℝ, X1 = Lin1 v m := ⟨_, rfl⟩
  rw [← hX0, ← hX1] at lead
  have ea : m.a = X0 + la0 + (m.a - Lin0 v m - la0) := by rw [hX0]; ring
  have eb : m.b = X1 + la1 + (m.b - Lin1 v m - la1) := by rw [hX1]; ring''')
        U0a = f'C.dlead0 * m.A + C.dm0 * (m.al * m.A) + ({JT(0)}) + C.cPhi0 * m.Fn + ({stg(f, 0)})'
        U1a = f'C.dlead1 * m.A + C.dm1 * (m.al * m.A) + ({JT(1)}) + C.cPhi1 * m.Fn + ({stg(f, 1)})'
        L.append(f'''  rw [ea, eb]
  have s1 := sqrt_add_le (X0 + la0) (X1 + la1) (m.a - Lin0 v m - la0) (m.b - Lin1 v m - la1)
  have s2 := sqrt_add_le X0 X1 la0 la1
  have sr := vec_abs r0 r1
  have m1 := sqrt_add_le ({U0a}) ({U1a})
    ((C.sl0 + C.gam0 * C.tauL{f}) * (m.al * m.S0)) ((C.sl1 + C.gam1 * C.tauL{f}) * (m.al * m.S0))
  have m2 := sqrt_add_le (C.dlead0 * m.A + C.dm0 * (m.al * m.A) + ({JT(0)}) + C.cPhi0 * m.Fn)
    (C.dlead1 * m.A + C.dm1 * (m.al * m.A) + ({JT(1)}) + C.cPhi1 * m.Fn) ({stg(f, 0)}) ({stg(f, 1)})
  have m3 := sqrt_add_le (C.dlead0 * m.A + C.dm0 * (m.al * m.A) + ({JT(0)})) (C.dlead1 * m.A + C.dm1 * (m.al * m.A) + ({JT(1)}))
    (C.cPhi0 * m.Fn) (C.cPhi1 * m.Fn)
  have m4 := sqrt_add_le (C.dlead0 * m.A + C.dm0 * (m.al * m.A)) (C.dlead1 * m.A + C.dm1 * (m.al * m.A)) ({JT(0)}) ({JT(1)})
  have m5 := sqrt_add_le (C.dlead0 * m.A) (C.dlead1 * m.A) (C.dm0 * (m.al * m.A)) (C.dm1 * (m.al * m.A))
  have aA := mul_nonneg bx.al0 bx.A0
  have aS := mul_nonneg bx.al0 bx.S00
  have g1 := vec_scale bx.A0 h.dleadV_n h.dleadV_sq
  have g2 := vec_scale aA h.dmV_n h.dmV_sq
  have Q0 : 0 ≤ m.Q := sq_nonneg _
  have j0 := JT0_le h bx
  have j1 := JT1_le h bx
  have jn0 : 0 ≤ {JT(0)} := by
    have := JT_nonneg 0 h.gq0_00_nn h.gq0_01_nn h.gq0_11_nn h.gq0_02_nn h.gq0_12_nn h.gq0_22_nn h.Mc0_1_nn h.Mc0_2_nn
      h.Mc0_3_nn h.n1_0_nn h.n2_0_nn h.tauA0_nn h.tauA1_nn h.fac_nn h.gam0_nn h.tauQ_nn bx.A0 bx.W0 bx.B0
    unfold Jq0 MS.Q; linarith
  have jn1 : 0 ≤ {JT(1)} := by
    have := JT_nonneg 1 h.gq1_00_nn h.gq1_01_nn h.gq1_11_nn h.gq1_02_nn h.gq1_12_nn h.gq1_22_nn h.Mc1_1_nn h.Mc1_2_nn
      h.Mc1_3_nn h.n1_1_nn h.n2_1_nn h.tauA0_nn h.tauA1_nn h.fac_nn h.gam1_nn h.tauQ_nn bx.A0 bx.W0 bx.B0
    unfold Jq1 MS.Q; linarith
  have g3 := (vec_abs (abs_le.2 ⟨by linarith, j0⟩) (abs_le.2 ⟨by linarith, j1⟩)).trans (vec_scale Q0 h.qTV_n h.qTV_sq)
  have g4 := vec_scale bx.F0 h.cPhiV_n h.cPhiV_sq
  have g6 := vec_scale aS h.abl{f}_n h.abl{f}_sq''')
        for r in range(nr - 1, 0, -1):
            L.append(f'  have ms{r} := sqrt_add_le ({stg(f, 0, r)}) ({stg(f, 1, r)}) '
                     f'((C.cst{f}0_{r} + C.gam0 * C.tauS{f}{r}) * {SV[r]}) ((C.cst{f}1_{r} + C.gam1 * C.tauS{f}{r}) * {SV[r]})')
        for r in range(nr):
            L.append(f'  have gs{r} := vec_scale bx.S{r}0 h.ab{f}{r}_n h.ab{f}{r}_sq')
        if f == 'U':
            for r in range(4):
                L.append(f'  have sf{r} := mul_le_mul_of_nonneg_right h.SFab{r}_ub bx.S{r}0')
            L.append('  have sfl := mul_le_mul_of_nonneg_right h.SFabal_ub aS')
        else:
            for r in range(3):
                L.append(f'  have sb{r} := mul_le_mul_of_nonneg_left bx.S{r}M h.abR{r}_n')
            L.append('''  have aS' : m.al * m.S0 ≤ 0.00001 := by
    have := mul_le_mul bx.alM bx.S0M bx.S00 (by norm_num); norm_num at this ⊢; linarith
  have sbl := mul_le_mul_of_nonneg_left aS' h.ablR_n
  have sb := h.stripABR2_ub''')
        L.append('''  have f1 := mul_le_mul_of_nonneg_right h.CAB0d_ub bx.A0
  have f2 := mul_le_mul_of_nonneg_right h.MAB_ub aA
  have f3 := mul_le_mul_of_nonneg_right h.QAB_ub Q0
  have f4 := mul_le_mul_of_nonneg_right h.PHIAB_ub bx.F0
  linarith
''')
        out.append('\n'.join(L))
    return '\n'.join(out)
