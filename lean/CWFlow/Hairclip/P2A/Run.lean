import CWFlow.Hairclip.P2A.Start

/-!
# P2A 5: all bounds along every solution of the scale–clock system

`Good i τ …`: the conclusions at one time. `run`: they hold as long as the solution exists (`P2.p2_bounds` on the grid cut at the end `s` of the
solution). `clock_le`: `t(s) - t_s ≤ 8.075e-6`.
-/

open Set Function Real MeasureTheory intervalIntegral Filter
open scoped ContDiff Topology

noncomputable section

namespace CWFlow.Hairclip.P2A

open CWFlow.Curve CWFlow.Hairclip CWFlow.Hairclip.K6 CWFlow.Hairclip.Toolkit Step3 Cert4Split P2K

/-! ### Restriction to a part of a slab -/

theorem baseSlab_mono {a b a' b' X : ℝ} {th thT : ℝ → ℕ → ℝ → ℝ} {l lT c lam lamT the theT : ℝ → ℝ} (ha : a ≤ a') (hb : b' ≤ b)
    (B : P2.BaseSlab a b X th thT l lT c lam lamT the theT) : P2.BaseSlab a' b' X th thT l lT c lam lamT the theT := by
  have s : Icc a' b' ⊆ Icc a b := Icc_subset_Icc ha hb
  have o : Ioo a' b' ⊆ Ioo a b := Ioo_subset_Ioo ha hb
  exact
    { jet := fun τ h => B.jet τ (s h), jet6 := fun τ h => B.jet6 τ (s h), meas6 := fun τ h => B.meas6 τ (s h), bdd6 := fun τ h => B.bdd6 τ (s h)
      jetT := fun τ h => B.jetT τ (s h), cont := fun j hj => (B.cont j hj).mono (prod_mono s le_rfl), contT := fun j hj => (B.contT j hj).mono (prod_mono s le_rfl)
      der := fun j hj τ h => B.der j hj τ (o h), lc := B.lc.mono s, lTc := B.lTc.mono s, ld := fun τ h => B.ld τ (o h), cc := B.cc.mono s
      lamc := B.lamc.mono s, lamd := fun τ h => B.lamd τ (o h), thec := B.thec.mono s, thed := fun τ h => B.thed τ (o h)
      par0 := fun τ h => B.par0 τ (s h), par2 := fun τ h => B.par2 τ (s h), par4 := fun τ h => B.par4 τ (s h), parT0 := fun τ h => B.parT0 τ (s h)
      parT2 := fun τ h => B.parT2 τ (s h), lpos := fun τ h => B.lpos τ (s h), lampos := fun τ h => B.lampos τ (s h), lX := fun τ h => B.lX τ (s h)
      Xl := fun τ h => B.Xl τ (s h), refl := fun τ h => B.refl τ (s h) }

theorem slabCert_mono {C : P2.C0} {Q : P2.C4} {J : P2.Maj} {A0 A4 W de α β Φ Cc Φ4 K' a b a' b' : ℝ} {r ph ph1 : ℝ → ℝ} {th thT : ℝ → ℕ → ℝ → ℝ}
    {l lT c : ℝ → ℝ} (ha : a ≤ a') (hb : b' ≤ b) (S : P2.SlabCert C Q J A0 A4 W de α β Φ Cc Φ4 K' r ph ph1 a b th thT l lT c) :
    P2.SlabCert C Q J A0 A4 W de α β Φ Cc Φ4 K' r ph ph1 a' b' th thT l lT c :=
  { S with time := fun τ h => S.time τ (Icc_subset_Icc ha hb h) }

/-! ### The cut grid -/

theorem grid_cut {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ tg 179) :
    ∃ n ≤ 179, 0 < n ∧ (∀ i < n, tg i ≤ s) ∧ (∀ i < 179, tg i ≤ s → i < n) ∧ s ≤ tg n := by
  classical
  have key : ∀ m, (∃ n ≤ m, 0 < n ∧ (∀ i < n, tg i ≤ s) ∧ (∀ i < m, tg i ≤ s → i < n)) ∨ m = 0 := by
    intro m
    induction m with
    | zero => exact Or.inr rfl
    | succ m ih =>
      left
      by_cases hm : tg m ≤ s
      · exact ⟨m + 1, le_rfl, Nat.succ_pos m, fun i hi => (tg_mono (Nat.lt_succ_iff.1 hi)).trans hm, fun i hi _ => hi⟩
      · rcases ih with ⟨n, h1, h2, h3, h4⟩ | h
        · refine ⟨n, by omega, h2, h3, fun i hi h => ?_⟩
          rcases (Nat.lt_succ_iff.1 hi).lt_or_eq with h' | h'
          · exact h4 i h' h
          · rw [h'] at h; exact absurd h hm
        · subst h; rw [tg_zero] at hm; exact absurd h0 hm
  rcases key 179 with ⟨n, a, b, c, d⟩ | h
  · refine ⟨n, a, b, c, d, ?_⟩
    rcases a.lt_or_eq with h | h
    · by_contra h2
      exact lt_irrefl _ (d n h (not_le.1 h2).le)
    · rw [h]; exact h1
  · omega

/-! ### The run -/

section
variable {D : ℕ → SlabData} {X : ℕ → ℝ} (H : CertFor D X)

/-- The rate of the scale, slab `i`. -/
def GG (D : ℕ → SlabData) (γ : ℝ × ℝ → ℂ) (i : ℕ) : ℝ → ℝ → ℝ → ℝ := feed 10 rW (bl D i) (bc D i) (bth D i) γ

/-- Conclusions at the time `τ` of slab `i`, for the clock value `t` and the scale `lam`. -/
structure Good (D : ℕ → SlabData) (γ : ℝ × ℝ → ℂ) (i : ℕ) (τ t lam : ℝ) : Prop where
  n0 : P2.EN rW 0 (bl D i τ) (P2.uOf (fth γ t lam) (bth D i τ)) ≤ nY0
  n4 : P2.E4 rW (bl D i τ) (P2.uOf (fth γ t lam) (bth D i τ)) ≤ (1.35e-6) ^ 2
  len : |P2.Len γ π t / (2 * lam) - bl D i τ| < nW / 2 * bl D i τ
  u1 : ∀ x ∈ Icc 0 (19 / 10 * bl D i τ), |P2.uOf (fth γ t lam) (bth D i τ) 1 x| ≤ 1
  log : |Real.log (lam / blam D i τ)| ≤ 6e-10

variable {T ts : ℝ} {γ : ℝ × ℝ → ℂ} (h : IsCDF (Ioo 0 T) γ) (hs : U1.SymAbout (Ioo 0 T) γ π) (hts : ts ∈ Ioo 0 T) (hE : P1End fun θ => γ (ts, θ))
include H h hs hts hE

theorem run {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ tg 179) {tc lam : ℝ → ℝ} (M : P2.MSol 179 tg (GG D γ) T ts (blam D 0 0) s tc lam) :
    ∀ i < 179, ∀ τ ∈ Icc (tg i) (tg (i + 1)), τ ≤ s → Good D γ i τ (tc τ) (lam τ) := by
  obtain ⟨n, n179, npos, n1, n2, n3⟩ := grid_cut hs0 hs1
  have hSB := fun i (hi : i < 179) => slabB H hi
  obtain ⟨L, thP, aP, GP, EP⟩ := hE
  set t : ℕ → ℝ := fun i => min (tg i) s with htd
  have t_lt : ∀ i < n, t i = tg i := fun i hi => min_eq_left (n1 i hi)
  have t_le : ∀ i, t i ≤ tg i := fun i => min_le_left _ _
  have t_mono : ∀ i < n, t i ≤ t (i + 1) := fun i _ => min_le_min_right s (tg_lt i).le
  have t0 : t 0 = 0 := by rw [t_lt 0 npos, tg_zero]
  have sub : ∀ i < n, Icc (t i) (t (i + 1)) ⊆ Icc (tg i) (tg (i + 1)) := fun i hi => Icc_subset_Icc (t_lt i hi).ge (t_le _)
  have subs : ∀ i < n, Icc (t i) (t (i + 1)) ⊆ Icc (tg 0) s := fun i hi τ hτ =>
    ⟨by rw [tg_zero]; exact (tg_nonneg i).trans (sub i hi hτ).1, hτ.2.trans (min_le_right _ _)⟩
  have mem : ∀ τ ∈ Icc (tg 0) s, tc τ ∈ Ioo 0 T := fun τ hτ => ⟨hts.1.trans_le (M.ge τ hτ), M.lt τ hτ⟩
  have B : ∀ i < n, P2.BaseSlab (t i) (t (i + 1)) (X i) (bth D i) (bthT D i) (bl D i) (blT D i) (bc D i) (blam D i) (blamT D i) (bthe D i) (btheT D i) :=
    fun i hi => baseSlab_mono (t_lt i hi).ge (t_le _) (hSB i (hi.trans_le n179))
  haveI : Nonempty P2.C0 := ⟨(H.slab 0 (by norm_num)).choose⟩
  haveI : Nonempty P2.C4 := ⟨(H.slab 0 (by norm_num)).choose_spec.choose⟩
  haveI : Nonempty P2.Maj := ⟨(H.slab 0 (by norm_num)).choose_spec.choose_spec.choose⟩
  choose! C Q J hS using H.slab
  choose! ε d0 d4 K0 K4 Ke hJ using H.joint
  have SC : ∀ i < n, P2.SlabCert (C i) (Q i) (J i) nA0 nA4 nW nde nα nβ nΦ nCc nΦ4 10 rW phW ph1W (t i) (t (i + 1)) (bth D i) (bthT D i) (bl D i) (blT D i) (bc D i) :=
    fun i hi => slabCert_mono (t_lt i hi).ge (t_le _) (slabCert_of H.coer (hi.trans_le n179) (hS i (hi.trans_le n179)))
  set cf : ℕ → ℝ → ℝ := fun i τ => GG D γ i τ (tc τ) (lam τ) with hcf
  have cfc : ∀ i < n, ContinuousOn (cf i) (Icc (t i) (t (i + 1))) := fun i hi => by
    have hX : 0 ≤ X i := by
      have := (B i hi).lX (t i) (left_mem_Icc.2 (t_mono i hi)); have := (B i hi).lpos (t i) (left_mem_Icc.2 (t_mono i hi)); linarith
    exact feed_cont h wgtOK (B i hi) hX le_rfl (M.ct.mono (subs i hi)) (M.cl.mono (subs i hi)) fun τ hτ => mem τ (subs i hi hτ)
  have der : ∀ i < n, ∀ τ ∈ Ioo (t i) (t (i + 1)), τ ∈ Ioo (tg i) (tg (i + 1)) ∧ τ < s := fun i hi τ hτ =>
    ⟨⟨(t_lt i hi).symm.trans_lt hτ.1, hτ.2.trans_le (t_le _)⟩, hτ.2.trans_le (min_le_right _ _)⟩
  have mz : (0 : ℝ) ∈ Icc (tg 0) s := by rw [tg_zero]; exact ⟨le_rfl, hs0⟩
  have tc0 : tc 0 = ts := by have := M.st; rwa [tg_zero] at this
  have lam0 : lam 0 = blam D 0 0 := by have := M.sl; rwa [tg_zero] at this
  have z0 : (0 : ℝ) ∈ Icc (tg 0) (tg (0 + 1)) := ⟨tg_zero.le, tg_nonneg _⟩
  have B0 := hSB 0 (by norm_num)
  obtain ⟨i0, i4, il, iT⟩ := start_norms h hts GP EP (B0.lampos 0 z0) (B0.lpos 0 z0) (B0.lX 0 z0) (B0.jet 0 z0) H.start
  have F : ∀ i < n, P2.FlowSlab (t i) (t (i + 1)) (fun τ => fth γ (tc τ) (lam τ)) (fun τ j x => -P2.scT γ π (tc τ) (lam τ) (cf i τ) j x) (cf i)
      (fun τ => P2.Len γ π (tc τ) / (2 * lam τ)) (-π) := fun i hi =>
    flowSlab_neg (P2.flowSlab h hs isPreconnected_Ioo (M.ct.mono (subs i hi)) (M.cl.mono (subs i hi)) (cfc i hi) (fun τ hτ => M.pos τ (subs i hi hτ))
      (fun τ hτ => mem τ (subs i hi hτ)) (fun τ hτ => M.dt i (hi.trans_le n179) τ (der i hi τ hτ).1 (der i hi τ hτ).2)
      (fun τ hτ => M.dl i (hi.trans_le n179) τ (der i hi τ hτ).1 (der i hi τ hτ).2) hts iT.symm)
  have nn : (n : ℝ) ≤ 179 := by exact_mod_cast n179
  have P := P2.p2_bounds (n := n) (t := t) (A0 := nA0) (A4 := nA4) (W := nW) (de := nde) (α := nα) (β := nβ) (Φ := nΦ) (Cc := nCc) (Φ4 := nΦ4) (K' := 10)
    (E := -π) (Y0 := nY0) (by norm_num [nα]) (by norm_num [nβ]) (by norm_num [nCc]) (by norm_num [nΦ]) (by norm_num [nΦ4]) (by norm_num) t_mono wgtOK B SC
    (D0 := fun _ => nD0) (D4 := fun _ => nD4) (fun _ => by norm_num [nD0]) (fun _ => by norm_num [nD4])
    (ε := ε) (d0 := d0) (d4 := d4) (K0j := K0) (K4j := K4) (Kej := Ke)
    (fun i hi => by rw [t_lt (i + 1) hi]; exact hJ i (hi.trans_le n179)) (fun i hi => by rw [t_lt (i + 1) hi]; exact H.jointX i (hi.trans_le n179))
    F (fun i hi τ hτ => rfl) (fun i hi τ hτ => H.the i (hi.trans_le n179) τ (sub i hi hτ))
    (by simp only [t0, tc0, lam0]; exact il) (by norm_num [nA0]) (by norm_num [nA4])
    (by
      simp only [t0, tc0, lam0, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have : (n : ℝ) * (2 * nA0 * nD0 + nD0 ^ 2) ≤ 179 * (2 * nA0 * nD0 + nD0 ^ 2) := mul_le_mul_of_nonneg_right nn (by norm_num [nA0, nD0])
      refine (add_le_add (add_le_add i0 this) le_rfl).trans ?_
      norm_num [nA0, nD0, nΦ, nα, nY0])
    (by norm_num [nY0, nA0])
    (by
      simp only [t0, tc0, lam0, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have : (n : ℝ) * (2 * nA4 * nD4 + nD4 ^ 2) ≤ 179 * (2 * nA4 * nD4 + nD4 ^ 2) := mul_le_mul_of_nonneg_right nn (by norm_num [nA4, nD4])
      refine (add_le_add (add_le_add (add_le_add i4 this) le_rfl) le_rfl).trans_lt ?_
      norm_num [nA4, nD4, nΦ4, nα, nβ, nCc, nY0])
  have Z : P2.E4 rW (bl D 0 (t 0)) (P2.uOf (fth γ (tc (t 0)) (lam (t 0))) (bth D 0 (t 0))) + (∑ j ∈ Finset.range n, (2 * nA4 * nD4 + nD4 ^ 2))
      + nCc * (nY0 / nβ) + (nCc * nY0 + 2 * nΦ4) / nα ≤ (1.35e-6) ^ 2 := by
    simp only [t0, tc0, lam0, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have : (n : ℝ) * (2 * nA4 * nD4 + nD4 ^ 2) ≤ 179 * (2 * nA4 * nD4 + nD4 ^ 2) := mul_le_mul_of_nonneg_right nn (by norm_num [nA4, nD4])
    refine (add_le_add (add_le_add (add_le_add i4 this) le_rfl) le_rfl).trans ?_
    norm_num [nA4, nD4, nΦ4, nα, nβ, nCc, nY0]
  -- the drift of `ln (λ/λ̃)`
  have lb : ∀ i < n, ∀ τ ∈ Icc (t i) (t (i + 1)), 0 < blam D i τ := fun i hi => (B i hi).lampos
  have lp : ∀ i < n, ∀ τ ∈ Icc (t i) (t (i + 1)), 0 < lam τ := fun i hi τ hτ => M.pos τ (subs i hi hτ)
  have hg : ∀ i < n, ∀ τ ∈ Icc (t i) (t (i + 1)), |P2.gOf rW (bl D i τ) (P2.kOf (bth D i τ)) (P2.uOf (fth γ (tc τ) (lam τ)) (bth D i τ))| ≤ 1.94e-12 := by
    intro i hi τ hτ
    have b := B i hi
    have hl := b.lpos τ hτ
    have Y0 : 0 ≤ 19 / 10 * bl D i τ := by positivity
    have hsX : Icc 0 (19 / 10 * bl D i τ) ⊆ Icc 0 (X i) := Icc_subset_Icc_right (b.lX τ hτ)
    obtain ⟨ks, U, tt, p, -, c0, -⟩ := (SC i hi).time τ hτ
    have zc : Continuous (P2.cz (bl D i τ)) := continuous_iff_continuousAt.2 fun x => (P2.cz_der _ x).continuousAt
    have g := P2.gf_le (z := P2.cz (bl D i τ)) (w := P2.wA rW) Y0 (wgtOK.log _).wgt.cont (fun x _ => sq_nonneg _) zc.continuousOn (fun x _ => P2.cz_nonneg _ x)
      (fun x _ => P2.cz_le_one _ x) (k := P2.kOf (bth D i τ)) (u := P2.uOf (fth γ (tc τ) (lam τ)) (bth D i τ)) (((b.jet τ hτ).cont (j := 1) (by norm_num)).mono hsX)
      ((((F i hi).jet τ hτ).cont (j := 0) (by norm_num)).continuousOn.sub (((b.jet τ hτ).cont (j := 0) (by norm_num)).mono hsX)) c0.zone.gk
    have e0 := (P i hi τ hτ).1
    have e1 : wl2 (P2.wA rW) 0 (19 / 10 * bl D i τ) (fun x => P2.cz (bl D i τ) x * P2.uOf (fth γ (tc τ) (lam τ)) (bth D i τ) 0 x) ≤ 1.02e-12 :=
      (abs_le_of_sq_le_sq' (e0.trans (by norm_num [nY0])) (by norm_num)).2
    have gk := (hS i (hi.trans_le n179)).gk
    refine g.trans ((mul_le_mul gk e1 (wl2_nonneg _ _ _ _) (by norm_num)).trans (by norm_num))
  have dr := P2.slab_drift (n := n) (t := t) (M := 2e-11) (δ := 1e-29) t_mono (g := fun i τ => Real.log (lam τ) - Real.log (blam D i τ))
    (g' := fun i τ => -lam τ * cf i τ / lam τ - blamT D i τ / blam D i τ)
    (fun i hi => (((M.cl.mono (subs i hi)).log fun τ hτ => (lp i hi τ hτ).ne').sub ((B i hi).lamc.log fun τ hτ => (lb i hi τ hτ).ne')))
    (fun i hi τ hτ => ((M.dl i (hi.trans_le n179) τ (der i hi τ hτ).1 (der i hi τ hτ).2).log (lp i hi τ (Ioo_subset_Icc_self hτ)).ne').sub
      (((B i hi).lamd τ hτ).log (lb i hi τ (Ioo_subset_Icc_self hτ)).ne'))
    (fun i hi τ hτ => by
      have hτ' := Ioo_subset_Icc_self hτ
      have q1 := abs_le.1 (hg i hi τ hτ')
      have q2 := abs_le.1 (H.rate i (hi.trans_le n179) τ (sub i hi hτ'))
      have q3 : cf i τ = bc D i τ + 10 * P2.gOf rW (bl D i τ) (P2.kOf (bth D i τ)) (P2.uOf (fth γ (tc τ) (lam τ)) (bth D i τ)) := rfl
      rw [neg_mul, neg_div, mul_div_cancel_left₀ _ (lp i hi τ hτ').ne', q3]
      rw [abs_le]; constructor <;> linarith [q1.1, q1.2, q2.1, q2.2])
    (fun i hi => by
      have q := H.jointLam i (hi.trans_le n179)
      rw [t_lt (i + 1) hi]
      have e1 : Real.log (blam D i (tg (i + 1))) = SlabData.pol (D (i + 2)).gc 1 := by unfold blam SlabData.lam; rw [sOf_end, Real.log_exp]
      have e2 : Real.log (blam D (i + 1) (tg (i + 1))) = SlabData.pol (D (i + 3)).gc (-1) := by unfold blam SlabData.lam; rw [sOf_start, Real.log_exp]
      rw [e1, e2, sub_sub_sub_cancel_left, abs_sub_comm]; exact q)
  intro i hi τ hτ hτs
  have hin : i < n := n2 i hi (hτ.1.trans hτs)
  have hτ' : τ ∈ Icc (t i) (t (i + 1)) := ⟨(t_le i).trans hτ.1, le_min hτ.2 hτs⟩
  obtain ⟨p1, p2, p3, p4, -⟩ := P i hin τ hτ'
  refine ⟨p1, p2.trans Z, p3, fun x hx => (p4 x hx).trans (hS i hi).m1, ?_⟩
  have q := dr i hin τ hτ'
  simp only [t0, lam0, sub_self, sub_zero] at q
  rw [Real.log_div (lp i hin τ hτ').ne' (lb i hin τ hτ').ne']
  have q1 : τ ≤ 27 := (hτ.2.trans (tg_mono (by omega : i + 1 ≤ 179))).trans tg_last
  have q2 : (i : ℝ) ≤ 179 := by exact_mod_cast hi.le
  refine q.trans ?_
  have := mul_le_mul_of_nonneg_left q1 (by norm_num : (0 : ℝ) ≤ 2e-11)
  have := mul_le_mul_of_nonneg_right q2 (by norm_num : (0 : ℝ) ≤ 1e-29)
  linarith

/-- Scale against the scale of the base. -/
theorem scale_le {i : ℕ} (hi : i < 179) {τ t lam : ℝ} (hτ : τ ∈ Icc (tg i) (tg (i + 1))) (hl : 0 < lam) (hG : Good D γ i τ t lam) :
    lam ≤ blam D i τ * (1 + 7e-10) ∧ 6e-5 ≤ lam := by
  have hb := (slabB H hi).lampos τ hτ
  have q := abs_le.1 hG.log
  have e : lam = blam D i τ * exp (Real.log (lam / blam D i τ)) := by rw [exp_log (div_pos hl hb)]; field_simp
  have h1 : exp (Real.log (lam / blam D i τ)) ≤ 1 + 7e-10 := by
    refine (exp_le_exp.2 q.2).trans ?_
    have := Real.exp_bound_div_one_sub_of_interval (x := 6e-10) (by norm_num) (by norm_num)
    exact this.trans (by norm_num)
  have h2 : 1 - 6e-10 ≤ exp (Real.log (lam / blam D i τ)) := by have := Real.add_one_le_exp (Real.log (lam / blam D i τ)); linarith [q.1]
  have h3 := H.lamLow i hi τ hτ
  constructor
  · conv_lhs => rw [e]
    exact mul_le_mul_of_nonneg_left h1 hb.le
  · rw [e]
    have := mul_le_mul h3 h2 (by norm_num) hb.le
    refine le_trans (by norm_num) this

theorem clock_le {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ tg 179) {tc lam : ℝ → ℝ} (M : P2.MSol 179 tg (GG D γ) T ts (blam D 0 0) s tc lam) :
    tc s - ts ≤ (dtP2_q : ℝ) := by
  have R := run H h hs hts hE hs0 hs1 M
  have I0 : ∀ i < 179, 0 ≤ ∫ τ in tg i..tg (i + 1), blam D i τ ^ 4 := fun i hi =>
    intervalIntegral.integral_nonneg (tg_lt i).le fun τ hτ => by have := (slabB H hi).lampos τ hτ; positivity
  have key : ∀ m ≤ 179, tc (min (tg m) s) - ts ≤ (1 + 3e-9) * ∑ i ∈ Finset.range m, ∫ τ in tg i..tg (i + 1), blam D i τ ^ 4 := by
    intro m
    induction m with
    | zero =>
      intro _
      have e : min (tg 0) s = tg 0 := min_eq_left (by rw [tg_zero]; exact hs0)
      rw [e, M.st]; simp
    | succ m ih =>
      intro hm
      have hm' : m < 179 := by omega
      have h1 := ih hm'.le
      rw [Finset.sum_range_succ, mul_add]
      have hab : min (tg m) s ≤ min (tg (m + 1)) s := min_le_min_right s (tg_lt m).le
      have hB := slabB H hm'
      have key2 : tc (min (tg (m + 1)) s) - tc (min (tg m) s) ≤ (1 + 3e-9) * ∫ τ in tg m..tg (m + 1), blam D m τ ^ 4 := by
        by_cases hc : tg m ≤ s
        · have e : min (tg m) s = tg m := min_eq_left hc
          rw [e] at hab ⊢
          have sb : Icc (tg m) (min (tg (m + 1)) s) ⊆ Icc (tg 0) s := Icc_subset_Icc (tg_mono (Nat.zero_le m)) (min_le_right _ _)
          have sb2 : Icc (tg m) (min (tg (m + 1)) s) ⊆ Icc (tg m) (tg (m + 1)) := Icc_subset_Icc_right (min_le_left _ _)
          have cl := (M.cl.mono sb).pow 4
          have bc4 := hB.lamc.pow 4
          have e1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab (M.ct.mono sb) (f' := fun τ => lam τ ^ 4)
            (fun τ hτ => M.dt m hm' τ ⟨hτ.1, hτ.2.trans_le (min_le_left _ _)⟩ (hτ.2.trans_le (min_le_right _ _))) (cl.intervalIntegrable_of_Icc hab)
          rw [← e1, ← intervalIntegral.integral_const_mul]
          refine (intervalIntegral.integral_mono_on (g := fun τ => (1 + 3e-9) * blam D m τ ^ 4) hab (cl.intervalIntegrable_of_Icc hab)
            (((bc4.mono sb2).const_mul _).intervalIntegrable_of_Icc hab) fun τ hτ => ?_).trans ?_
          · have hl := M.pos τ (sb hτ)
            have hb := hB.lampos τ (sb2 hτ)
            have q := (scale_le H h hs hts hE hm' (sb2 hτ) hl (R m hm' τ (sb2 hτ) (hτ.2.trans (min_le_right _ _)))).1
            refine (pow_le_pow_left₀ hl.le q 4).trans ?_
            rw [mul_pow, mul_comm]
            exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
          · refine intervalIntegral.integral_mono_interval le_rfl hab (min_le_left _ _) ?_ ((bc4.const_mul _).intervalIntegrable_of_Icc (tg_lt m).le)
            exact (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun τ hτ => by
              have := hB.lampos τ (Ioc_subset_Icc_self hτ)
              show (0 : ℝ) ≤ (1 + 3e-9) * blam D m τ ^ 4
              positivity)
        · have hc' := (not_le.1 hc).le
          rw [min_eq_right hc', min_eq_right (hc'.trans (tg_lt m).le), sub_self]
          exact mul_nonneg (by norm_num) (I0 m hm')
      linarith
  have k := key 179 le_rfl
  rw [min_eq_right hs1] at k
  refine k.trans ((mul_le_mul_of_nonneg_left H.clock (by norm_num)).trans ?_)
  unfold dtP2_q; norm_num

end

/-- info: 'CWFlow.Hairclip.P2A.clock_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms clock_le

end CWFlow.Hairclip.P2A
