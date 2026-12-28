import CWFlow.Hairclip.P2A.Run
import CWFlow.Hairclip.P2.Feedback

/-!
# P2A 6: `BaseCert → Cert4P2`

`energyOut`: the dichotomy of `P2T.EnergyOut` for the base of the certificate. Either the solution of the scale–clock system exists on the whole grid:
hand-off at `τ = tg 179` with the norms `n₀, …, n₄`; or it reaches every time `T' < T`: `T ≤ t_s + 8.075e-6` and the bending energy stays bounded.
`cert4P2_of_base`: the premise P2 of the main theorem from the single premise `BaseCert`.
-/

open Set Function Real MeasureTheory intervalIntegral Filter
open scoped ContDiff Topology

noncomputable section

namespace CWFlow.Hairclip.P2A

open CWFlow.Curve CWFlow.Hairclip CWFlow.Hairclip.K6 CWFlow.Hairclip.Toolkit Step3 Cert4Split P2K

section
variable {D : ℕ → SlabData} {X : ℕ → ℝ} (H : CertFor D X)
  {T ts : ℝ} {γ : ℝ × ℝ → ℂ} (h : IsCDF (Ioo 0 T) γ) (hs : U1.SymAbout (Ioo 0 T) γ π) (hts : ts ∈ Ioo 0 T) (hE : P1End fun θ => γ (ts, θ))

theorem slab_of {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ tg 179) : ∃ i < 179, s ∈ Icc (tg i) (tg (i + 1)) := by
  obtain ⟨n, n1, n2, n3, -, n5⟩ := grid_cut h0 h1
  refine ⟨n - 1, by omega, n3 _ (by omega), ?_⟩
  rw [Nat.sub_add_cancel n2]; exact n5

include H h hs in
/-- Bending energy at one good time. -/
theorem energy_good {i : ℕ} (hi : i < 179) {τ t lam : ℝ} (hτ : τ ∈ Icc (tg i) (tg (i + 1))) (ht : t ∈ Ioo 0 T) (hl : 6e-5 ≤ lam) (G : Good D γ i τ t lam) :
    bendingEnergy (fun θ => γ (t, θ)) ≤ 100 * 1409800 / 6e-5 := by
  have l0 : 0 < lam := lt_of_lt_of_le (by norm_num) hl
  have bp := (slabB H hi).lpos τ hτ
  obtain ⟨s1, s2⟩ := H.size i hi τ hτ
  have q := abs_lt.1 G.len
  have half : P2.Len γ π t / (2 * lam) ≤ 19 / 10 * bl D i τ := by
    have : nW / 2 * bl D i τ ≤ 9 / 10 * bl D i τ := mul_le_mul_of_nonneg_right (by norm_num [nW]) bp.le
    linarith [q.2]
  have e := P2.energy_le h hs ht l0 (K := 10) fun x hx => by
    have hx' : x ∈ Icc 0 (19 / 10 * bl D i τ) := ⟨hx.1, hx.2.trans half⟩
    have a := abs_le.1 (G.u1 x hx')
    have b := abs_le.1 (s2 x hx')
    have c : P2.uOf (fth γ t lam) (bth D i τ) 1 x = -P2.scJ γ π t lam 1 x - bth D i τ 1 x := rfl
    rw [c] at a
    rw [abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2]
  have L1 : P2.Len γ π t ≤ 1409800 * lam := by
    have := (div_le_iff₀ (by positivity : 0 < 2 * lam)).1 (half.trans (mul_le_mul_of_nonneg_left s1 (by norm_num)))
    linarith
  refine e.trans ((mul_le_mul_of_nonneg_left L1 (sq_nonneg _)).trans ?_)
  have : (10 / lam) ^ 2 * (1409800 * lam) = 100 * 1409800 / lam := by field_simp; ring
  rw [this]
  exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hl

include H h hs in
/-- The norms of the hand-off. -/
theorem final_norms {t lam : ℝ} (ht : t ∈ Ioo 0 T) (G : Good D γ 178 (tg 179) t lam) (U : ℕ → ℝ → ℝ) (dg : ℝ → ℝ) :
    ∀ a ≤ 4, ∫ x in (0 : ℝ)..(bFin D U dg).XB, P2T.Wg rW a x * (P2T.armJ γ t lam a x - (bFin D U dg).ft a x) ^ 2 ≤ nF a ^ 2 := by
  have i178 : (178 : ℕ) < 179 := by norm_num
  have mem : tg 179 ∈ Icc (tg 178) (tg (178 + 1)) := ⟨(tg_lt 178).le, le_rfl⟩
  have e1 : sOf 178 (tg 179) = 1 := sOf_end 178
  have el : bl D 178 (tg 179) = (D 180).l 1 := by unfold bl; rw [e1]
  have et : bth D 178 (tg 179) = (D 180).th 1 := by funext j x; unfold bth; rw [e1]
  have hM : SlabData.Mesh (D 180) 1 := SlabData.mesh_of (H.tk0 178 i178) (H.mesh 178 i178 1 ⟨by norm_num, le_rfl⟩).1
  have F := SlabData.fixed hM
  have n0 := G.n0
  have n4 := G.n4
  rw [el, et] at n0 n4
  have hj : P2.Jet 4 (19 / 10 * (D 180).l 1) (P2.uOf (fth γ t lam) ((D 180).th 1)) :=
    ⟨fun j hj x _ => (P2.scJ_der h t lam ht j x).neg.sub (F.jet.der j (by omega) x),
      ((fth_cont h ht lam 4).sub (F.jet.cont (by norm_num))).continuousOn⟩
  have z : ∀ k : ℕ, P2.scJ γ π t lam (2 * k) 0 = 0 := fun k => by unfold P2.scJ; rw [mul_zero, P2.angJ_even_zero h hs ht k, mul_zero]
  obtain ⟨κ1, κ2, κ3, k1, k2, k3, hw⟩ := H.finWt
  have sb := P2.sup_bounds wgtOK F.lpos hw (by norm_num) (by norm_num) (by norm_num) k1 k2 k3 hj
    (by show -P2.scJ γ π t lam (2 * 0) 0 - (D 180).th 1 0 0 = 0; rw [z 0, F.par0]; ring)
    (by show -P2.scJ γ π t lam (2 * 1) 0 - (D 180).th 1 2 0 = 0; rw [z 1, F.par2]; ring)
    (A0 := 1.1e-12) (A1 := nF 1) (A2 := nF 2) (A3 := nF 3) (A4 := 1.35e-6) (by norm_num) (by norm_num [nF]) (by norm_num [nF]) (by norm_num [nF]) (by norm_num)
    (by norm_num [nF]) (by norm_num [nF]) (by norm_num [nF]) (n0.trans (by norm_num [nY0])) n4 (x := 0) ⟨le_rfl, by have := F.lpos; positivity⟩
  have rc : Continuous rW := continuous_iff_continuousAt.2 fun x => (rW_der x).continuousAt
  exact P2T.energy_norms hM rc (by norm_num) H.finL.1 h ht (n := nF) (fun a ha => by interval_cases a <;> norm_num [nF])
    (n0.trans (by norm_num [nY0, nF])) (n4.trans (by norm_num [nF])) sb.2.2.2

end

/-- **The dichotomy of the late phase for the base of the certificate.** -/
theorem energyOut {D : ℕ → SlabData} {X : ℕ → ℝ} (H : CertFor D X) (U : ℕ → ℝ → ℝ) (dg : ℝ → ℝ) {X1 : ℝ} (hX1 : X1 ≤ (1 - nW) * (D 180).l 1) :
    P2T.EnergyOut (bFin D U dg) (P2T.Wg rW) nF lmaxF X1 XmF := by
  intro T γ h h0 ts hts hE
  have hs := P2.symAbout_pi h h0
  have R := fun {s : ℝ} (a : 0 ≤ s) (b : s ≤ tg 179) {tc lam : ℝ → ℝ} (M : P2.MSol 179 tg (GG D γ) T ts (blam D 0 0) s tc lam) => run H h hs hts hE a b M
  have z0 : (0 : ℝ) ∈ Icc (tg 0) (tg (0 + 1)) := ⟨tg_zero.le, tg_nonneg _⟩
  have CR : ∀ i < 179, P2.ClockRHS (GG D γ i) T ts (tg i) (tg (i + 1)) := fun i hi =>
    have B := slabB H hi
    have m := left_mem_Icc.2 (tg_lt i).le
    clockRHS_feed h wgtOK B (by have := B.lX _ m; have := B.lpos _ m; linarith) fun t ht => ⟨hts.1.trans_le ht.1, ht.2⟩
  have key := P2.clock_slabs (n := 179) (tg := tg) (fun i _ => tg_lt i) hts.2 ((slabB H (by norm_num : 0 < 179)).lampos 0 z0) CR (lt := blam D)
    (fun i hi => (slabB H hi).lamc) (fun i hi => (slabB H hi).lampos) fun s hs1 tc lam M i hi τ hτ hτs =>
      ((R (tg_zero ▸ hs1.1) hs1.2 M i hi τ hτ hτs).log).trans (by norm_num)
  rcases key with ⟨tc, lam, M⟩ | key
  · left
    have i178 : (178 : ℕ) < 179 := by norm_num
    have mem : tg 179 ∈ Icc (tg 178) (tg (178 + 1)) := ⟨(tg_lt 178).le, le_rfl⟩
    have mem0 : tg 179 ∈ Icc (tg 0) (tg 179) := ⟨tg_mono (by norm_num), le_rfl⟩
    have G := R (tg_nonneg _) le_rfl M 178 i178 _ mem le_rfl
    have ht : tc (tg 179) ∈ Ioo 0 T := ⟨hts.1.trans_le (M.ge _ mem0), M.lt _ mem0⟩
    have l0 := M.pos _ mem0
    have e1 : sOf 178 (tg 179) = 1 := sOf_end 178
    have el : bl D 178 (tg 179) = (D 180).l 1 := by unfold bl; rw [e1]
    have elam : blam D 178 (tg 179) = (D 180).lam 1 := by unfold blam; rw [e1]
    have sc := (scale_le H h hs hts hE i178 mem l0 G).1
    have bp := (slabB H i178).lampos _ mem
    rw [elam] at sc bp
    have q := abs_lt.1 G.len
    have lp := (slabB H i178).lpos _ mem
    rw [el] at q lp
    have ea : -P2.aLen γ π (tc (tg 179), 0) / lam (tg 179) = P2.Len γ π (tc (tg 179)) / (2 * lam (tg 179)) := by
      have := (P2.half_len h hs ht).2
      rw [sub_self] at this
      rw [this]; field_simp
    refine ⟨tc (tg 179), ht, lam (tg 179), l0, sc.trans (le_trans ?_ H.finLam), ?_, final_norms H h hs ht G U dg⟩
    · exact mul_le_mul_of_nonneg_left (by norm_num) bp.le
    · rw [ea]
      have w : 0 ≤ nW * (D 180).l 1 := mul_nonneg (by norm_num [nW]) lp.le
      have := H.finL.2
      constructor <;> linarith [q.1, q.2]
  · right
    constructor
    · by_contra hc
      have hc := not_le.1 hc
      have d0 : (0 : ℝ) < (dtP2_q : ℝ) := by unfold dtP2_q; norm_num
      obtain ⟨s, hs1, tc, lam, M, e⟩ := key ((ts + (dtP2_q : ℝ) + T) / 2) (by linarith) (by linarith)
      have := clock_le H h hs hts hE (tg_zero ▸ hs1.1) hs1.2 M
      linarith
    · refine ⟨max (bendingEnergy fun θ => γ (ts, θ)) (100 * 1409800 / 6e-5), fun t ht => ?_⟩
      rcases ht.1.eq_or_lt with rfl | h1
      · exact le_max_left _ _
      · obtain ⟨s, hs1, tc, lam, M, e⟩ := key t h1 ht.2
        have s0 : 0 ≤ s := tg_zero ▸ hs1.1
        obtain ⟨i, hi, mem⟩ := slab_of s0 hs1.2
        have G := R s0 hs1.2 M i hi s mem le_rfl
        rw [e] at G
        have l0 := M.pos s ⟨hs1.1, le_rfl⟩
        exact (energy_good H h hs hi mem ⟨hts.1.trans h1, ht.2⟩ (scale_le H h hs hts hE hi mem l0 G).2 G).trans (le_max_right _ _)

/-- **Premise P2 of the main theorem from the single premise `BaseCert`.** -/
theorem cert4P2_of_base (HB : BaseCert) : Cert4P2 S1Ex.S1 Main.DF3 := by
  obtain ⟨D, X, H⟩ := HB
  obtain ⟨U, dg, X1, q₀, Rr, Am, r, δ, η, d0, d1, e, wc, we, M, MR, β, X0, XL, cK, cC, cF, h1, h2, h3, h4, h5, h6, h7⟩ := H.fin
  have hM : SlabData.Mesh (D 180) 1 := SlabData.mesh_of (H.tk0 178 (by norm_num)) (H.mesh 178 (by norm_num) 1 ⟨by norm_num, le_rfl⟩).1
  have rc : Continuous rW := continuous_iff_continuousAt.2 fun x => (rW_der x).continuousAt
  exact P2T.cert4P2_of_energy ⟨q₀, Rr, Am, r, δ, η, d0, d1, e, wc, we, M, MR, β, X0, XL, cK, cC, cF, h1, h2, h3, P2T.normCert_of hM rc rW_pos h4, h5, h6⟩
    (energyOut H U dg h7)

/-- info: 'CWFlow.Hairclip.P2A.cert4P2_of_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cert4P2_of_base

end CWFlow.Hairclip.P2A
