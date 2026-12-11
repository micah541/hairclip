import CWFlow.Hairclip.Zone3V2.Z6Member
import CWFlow.Hairclip.Zone3V2.Z4Closure
import CWFlow.Hairclip.Zone3V2.ConeThm

/-!
# Z6: B4 is open to the right (`b4Open_v2c_statement`, proved given the far part of Z5)

Unit Z6P (`TAKEOVER/Z6P/Z6P_REPORT.md`; review `R_LNZ/REVIEW_LNZ.md` Z4-1 and §4 item 3, `R_ZS/REVIEW_ZS.md` Q4).

**Supersedes** `Zone3V2.b4Open_v2_statement` (v2b, `Statements.lean:239`), and with it the v2b Z4 chain
`ufineStrip2_statement` / `memB4_closure_v2` for this use: the strict B4 bounds at `σ` now come only from the v2c
closure `memB4_closure_v2c_Z4`, which needs the ray-chart continuity premise `hϑc` (Z4P round 1: v2b Z4 is not
derivable). Do not wire the v2b statements. `Statements.lean` is not edited.

* `b4Open_v2c_statement` = `b4Open_v2_statement` plus
  `hϑc : ContinuousOn B.ϑ (regionV B.τ₁ σ yG0 B.Ymax)` after `PathData` (discharged for `bsCanon` by
  `Zone3V2.hϑc_bsCanon` from `BS σ`).
* `oApriori_open` (one family, uniform in the member): strict `OBounds` at `T` with room `ε` (slope, curvature) and
  `3ε` (`L²`, `2X ≤ 9`) plus graph arcs on `[t₁, t′]` (from `MemReg`) give `OApriori` at every `t′ ∈ [T, T + δ]`,
  with one `δ > 0` for all centres. Route: `Z6Member.member_jets_close` with constants from `Z6Unif.unif_periodic`
  (minimum speed, moduli of `Re a₁`, the clipped jets and `γ` on `{|e| = 1} × [t₁, T₁] × ℝ`); the `L²` bound by
  Minkowski (`Z4L2.l2_mink`).
* `b4Open_v2c_of_far : h6GeomFar_v2_statement → b4Open_v2c_statement` (the cone part is `Cone.h6GeomCone_v2_holds`,
  Z4 is `Z4.ufineStrip2c_holds`; the far part is unit Z5c, in progress).
-/

open Set Real Filter Topology
open scoped ComplexConjugate ContDiff

noncomputable section

namespace CWFlow.Hairclip.Zone3V2

open CWFlow.Curve CWFlow.Hairclip CWFlow.Hairclip.Chart Step3 H6
open CWFlow.Hairclip.Gauge (Cyl GraphArc graphFn xiOf)
open CWFlow.Hairclip.LemmaO (dx HypA)

/-- **Z6, v2c: B4 is open to the right.** The v2b text plus the joint continuity of the ray-chart parametrisation
`B.ϑ` on `{(τ, y) : τ ∈ [τ₁, σ], 14 ≤ y ≤ Ymax(τ)}` (review R_LNZ Z4-1). -/
def b4Open_v2c_statement : Prop :=
  ∀ (S : Shrinker) (I : Set ℝ) (γ : ℝ × ℝ → ℂ) (θ₀ : ℝ) (B : BSData) (σ ρ : ℝ),
    σ < ρ → IsCDF I γ → U1.SymAbout I γ θ₀ → Icc B.t1 ((B.P ρ).t) ⊆ I →
    PathData S γ θ₀ B σ →
    ContinuousOn (fun p : ℝ × ℝ => B.ϑ p) (U1P.regionV B.τ₁ σ yG0 B.Ymax) →
    (∀ τ ∈ Icc σ ρ, 0 < B.lam τ ∧ FrameLaw B τ ∧ MemReg S γ θ₀ B τ) →
    |B.alpha B.τ₁| ≤ alpha1 →
    H5 γ B.t1 B.lam1 B.ϑ₁ B.θend → (B.θend = θ₀ + π ∨ B.θend = θ₀ - π) →
    (hfar : B.ϑ₁ 700 ∈ farCentres B.ϑ₁ B.θend) →
    MemB4 γ B σ → AxisAngles (B.f B.τ₁) → StripReg B σ → UFine B Bf σ →
    ∀ᶠ τ in 𝓝[≥] σ, MemB4 γ B τ

namespace Z6

/-! ### Identification of the arcs on a common interval -/

theorem dx_eq_of_arcs {γ : ℝ × ℝ → ℂ} {C : Cyl} {t₁ T t' θc : ℝ} {um up um0 up0 : ℝ → ℝ}
    (hJ : GraphArc γ C t₁ t' um up) (hJ0 : GraphArc γ C t₁ T um0 up0) (hTt : T ≤ t')
    (hθ : θc ∈ Icc (um t₁) (up t₁)) (hθ0 : θc ∈ Icc (um0 t₁) (up0 t₁)) {s : ℝ} (hs0 : 0 ≤ s)
    (hsT : s ≤ (T - t₁) / C.L ^ 4) :
    ∀ k x, dx C.X (graphFn γ C t₁ um up) k s x = dx C.X (graphFn γ C t₁ um0 up0) k s x := by
  have hL : 0 < C.L ^ 4 := pow_pos C.L_pos 4
  have hAB : -(C.X * C.L) < C.X * C.L := by have := mul_pos C.X_pos C.L_pos; linarith
  have ht1 : t₁ ≤ t₁ + C.L ^ 4 * s := le_add_of_nonneg_right (mul_nonneg hL.le hs0)
  have hσ' : t₁ + C.L ^ 4 * s ≤ T := by have := (le_div_iff₀ hL).1 hsT; linarith
  have heq := Glue.monoArc_eq hAB (Glue.MonoArc.mono' hJ (hσ'.trans hTt)) (Glue.MonoArc.mono' hJ0 hσ') hθ hθ0
    ht1 _ ⟨ht1, le_rfl⟩
  have hsl : (fun y => graphFn γ C t₁ um up (s, y)) = fun y => graphFn γ C t₁ um0 up0 (s, y) := by
    funext y
    have hp : Gauge.stdParam γ C t₁ um up (s, y) = Gauge.stdParam γ C t₁ um0 up0 (s, y) :=
      Glue.invCoord_congr (F := Gauge.stdXi γ C t₁) heq.1 heq.2
    show (Gauge.stdCurve γ C t₁ (s, Gauge.stdParam γ C t₁ um up (s, y))).im =
      (Gauge.stdCurve γ C t₁ (s, Gauge.stdParam γ C t₁ um0 up0 (s, y))).im
    rw [hp]
  intro k x
  unfold dx
  rw [hsl]

/-! ### One family: openness, uniformly in the member -/

theorem oApriori_open {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {Fm : OFamily} {t₁ lam1 T T₁ σ0 κ2 κ3 ε : ℝ}
    {Θ : Set ℝ} (hγ : IsCDF I γ) (hsub : Icc t₁ T₁ ⊆ I) (hT1 : t₁ ≤ T) (hTT : T ≤ T₁)
    (hX : 2 * Fm.X ≤ 9) (hε : 0 < ε) (hσ0 : σ0 + ε ≤ 1 / 4) (hκ2 : κ2 + ε ≤ Fm.K) (hκ30 : 0 ≤ κ3)
    (hκ3 : κ3 + 3 * ε ≤ Fm.K) (hO : OBounds Fm γ t₁ lam1 Θ T σ0 κ2 κ3) :
    ∃ δ > 0, ∀ t' : ℝ, T ≤ t' → t' ≤ T₁ → t' ≤ T + δ → OGraph Fm γ t₁ lam1 Θ t' →
      OApriori Fm γ t₁ lam1 Θ t' := by
  have ht1T1 : t₁ ≤ T₁ := hT1.trans hTT
  obtain ⟨m, hm0, hm⟩ := Gauge.exists_min_speed hγ hsub ht1T1
  have hm' : ∀ s ∈ Icc t₁ T₁, ∀ u, m ≤ ‖A1 γ (s, u)‖ := hm
  have hm4 : 0 < m / 4 := by positivity
  -- moduli
  obtain ⟨ρR, hρR, -, hR⟩ := unif_periodic (f := fun p : ℂ × (ℝ × ℝ) => (A1 γ p.2 * conj p.1).re)
    (Complex.continuous_re.comp_continuousOn (cont_aE (A1_cd hγ).continuousOn))
    (fun e t u => by simp only [A1_per hγ]) hsub hm4
  have hGk : ∀ k : ℕ, ∃ ρ > 0, ρ ≤ 1 ∧ ∀ e : ℂ, ‖e‖ = 1 → ∀ s ∈ Icc t₁ T₁, ∀ s' ∈ Icc t₁ T₁, ∀ u u' : ℝ,
      |s - s'| ≤ ρ → |u - u'| ≤ ρ →
        dist (Gk γ e (Fm.Lrel * lam1) (m / 4) k (s, u)) (Gk γ e (Fm.Lrel * lam1) (m / 4) k (s', u')) < ε :=
    fun k => unif_periodic (f := fun p : ℂ × (ℝ × ℝ) => Gk γ p.1 (Fm.Lrel * lam1) (m / 4) k p.2)
      (cont_Gk hγ _ hm4 k) (fun e t u => Gk_per hγ _ _ k e t u) hsub hε
  obtain ⟨ρ1, hρ1, -, hG1⟩ := hGk 1
  obtain ⟨ρ2, hρ2, -, hG2⟩ := hGk 2
  obtain ⟨ρ3, hρ3, -, hG3⟩ := hGk 3
  set ρ := min (min ρR ρ1) (min ρ2 ρ3) with hρdef
  have hρ : 0 < ρ := lt_min (lt_min hρR hρ1) (lt_min hρ2 hρ3)
  have hρR' : ρ ≤ ρR := (min_le_left _ _).trans (min_le_left _ _)
  have hρ1' : ρ ≤ ρ1 := (min_le_left _ _).trans (min_le_right _ _)
  have hρ2' : ρ ≤ ρ2 := (min_le_right _ _).trans (min_le_left _ _)
  have hρ3' : ρ ≤ ρ3 := (min_le_right _ _).trans (min_le_right _ _)
  have hγ8 : 0 < m * ρ / 8 := by positivity
  obtain ⟨ργ, hργ, -, hγc⟩ := unif_periodic (f := fun p : ℂ × (ℝ × ℝ) => γ p.2)
    (hγ.smooth.continuousOn.comp continuous_snd.continuousOn fun p hp => hp.2)
    (fun e t u => hγ.periodic t u) hsub hγ8
  refine ⟨min ρ ργ, lt_min hρ hργ, ?_⟩
  intro t' hTt' ht'T1 ht'δ hG θc hθ C hC
  obtain ⟨um, up, hJ, hθJ⟩ := hG θc hθ C hC
  obtain ⟨um0, up0, hJ0, hθ0, hb0⟩ := hO θc hθ C hC
  refine ⟨um, up, hJ, hθJ, ?_⟩
  have hL4 : 0 < C.L ^ 4 := pow_pos C.L_pos 4
  have hCL : C.L = Fm.Lrel * lam1 := hC.2.2.1
  have hCX : C.X = Fm.X := hC.2.2.2
  have hXp := C.X_pos
  set sT := (T - t₁) / C.L ^ 4 with hsT
  have hsT0 : 0 ≤ sT := div_nonneg (by linarith) hL4.le
  -- bounds at cylinder times `≤ sT`
  have early : ∀ s, 0 ≤ s → s ≤ sT →
      (∀ x ∈ Icc (-C.X) C.X, |dx C.X (graphFn γ C t₁ um up) 1 s x| ≤ σ0 ∧
        |dx C.X (graphFn γ C t₁ um up) 2 s x| ≤ κ2) ∧
      ∫ x in (-C.X)..C.X, dx C.X (graphFn γ C t₁ um up) 3 s x ^ 2 ≤ κ3 ^ 2 := by
    intro s hs0 hs
    have he := dx_eq_of_arcs hJ hJ0 hTt' hθJ hθ0 hs0 hs
    simp only [he]
    exact hb0 s ⟨hs0, hs⟩
  -- the late times
  have late : ∀ s, sT ≤ s → s ≤ (t' - t₁) / C.L ^ 4 → ∀ k : ℕ, 1 ≤ k → k ≤ 3 → ∀ x ∈ Icc (-C.X) C.X,
      |dx C.X (graphFn γ C t₁ um up) k s x - dx C.X (graphFn γ C t₁ um up) k sT x| ≤ ε := by
    intro s hs1 hs2 k hk1 hk3 x hx
    rcases (hT1.trans hTt').lt_or_eq with hlt | heq
    · set sp := t₁ + C.L ^ 4 * s with hsp
      have hsps : (sp - t₁) / C.L ^ 4 = s := by
        rw [hsp, add_sub_cancel_left, mul_div_cancel_left₀ _ hL4.ne']
      have hspT : T ≤ sp := by
        have h2 : (T - t₁) / C.L ^ 4 ≤ s := hs1
        rw [div_le_iff₀ hL4] at h2
        linarith
      have hspt : sp ≤ t' := by have := (le_div_iff₀ hL4).1 hs2; linarith
      have hne : ‖C.e‖ = 1 := C.norm_e
      have hmc := member_jets_close (C := C) (T₁ := T₁) (δ := min ρ ργ) (ε := ε) hγ hsub hJ hlt ht'T1 hT1 hTt'
        hm0 hm' hρ
        (fun s hs s' hs' u u' h1 h2 => by
          have := hR C.e hne s hs s' hs' u u' (h1.trans hρR') (h2.trans hρR')
          rwa [Real.dist_eq] at this)
        (fun k hk1 hk3 s hs s' hs' u u' h1 h2 => by
          rw [hCL]
          interval_cases k
          · have := hG1 C.e hne s hs s' hs' u u' (h1.trans hρ1') (h2.trans hρ1'); rwa [Real.dist_eq] at this
          · have := hG2 C.e hne s hs s' hs' u u' (h1.trans hρ2') (h2.trans hρ2'); rwa [Real.dist_eq] at this
          · have := hG3 C.e hne s hs s' hs' u u' (h1.trans hρ3') (h2.trans hρ3'); rwa [Real.dist_eq] at this)
        (min_le_left _ _)
        (fun s hs hsδ u => by
          have hs1 : s ∈ Icc t₁ T₁ := ⟨hT1.trans hs.1, hs.2.trans ht'T1⟩
          have := hγc 1 (by simp) s hs1 T ⟨hT1, hTT⟩ u u
            (by rw [abs_of_nonneg (by linarith [hs.1])]; exact hsδ.trans (min_le_right _ _)) (by simp [hργ.le])
          rwa [dist_eq_norm] at this)
        (fun x hx => ((early sT hsT0 le_rfl).1 x hx).1.trans (by linarith))
      have := hmc sp ⟨hspT, hspt⟩ (by linarith) x hx k hk1 hk3
      rwa [hsps] at this
    · have h0 : t' - t₁ = 0 := by linarith
      rw [h0, zero_div] at hs2
      have : s = sT := le_antisymm (hs2.trans hsT0) hs1
      rw [this, sub_self, abs_zero]; exact hε.le
  -- HypA
  have hsplit : ∀ s ∈ Icc 0 ((t' - t₁) / C.L ^ 4), s ≤ sT ∨ sT ≤ s := fun s _ => le_total s sT
  refine ⟨fun s hs x hx => ?_, fun s hs x hx => ?_, fun s hs => ?_⟩
  · rcases hsplit s hs with h | h
    · exact ((early s hs.1 h).1 x hx).1.trans (by linarith)
    · have h1 := late s h hs.2 1 le_rfl (by norm_num) x hx
      have h2 := ((early sT hsT0 le_rfl).1 x hx).1
      calc _ ≤ |dx C.X (graphFn γ C t₁ um up) 1 s x - dx C.X (graphFn γ C t₁ um up) 1 sT x| +
            |dx C.X (graphFn γ C t₁ um up) 1 sT x| := by
              have := abs_add_le (dx C.X (graphFn γ C t₁ um up) 1 s x - dx C.X (graphFn γ C t₁ um up) 1 sT x)
                (dx C.X (graphFn γ C t₁ um up) 1 sT x)
              simpa using this
        _ ≤ 1 / 4 := by linarith
  · rcases hsplit s hs with h | h
    · exact ((early s hs.1 h).1 x hx).2.trans (by linarith)
    · have h1 := late s h hs.2 2 (by norm_num) (by norm_num) x hx
      have h2 := ((early sT hsT0 le_rfl).1 x hx).2
      calc _ ≤ |dx C.X (graphFn γ C t₁ um up) 2 s x - dx C.X (graphFn γ C t₁ um up) 2 sT x| +
            |dx C.X (graphFn γ C t₁ um up) 2 sT x| := by
              have := abs_add_le (dx C.X (graphFn γ C t₁ um up) 2 s x - dx C.X (graphFn γ C t₁ um up) 2 sT x)
                (dx C.X (graphFn γ C t₁ um up) 2 sT x)
              simpa using this
        _ ≤ Fm.K := by linarith
  · have hK0 : 0 ≤ Fm.K := by linarith
    rcases hsplit s hs with h | h
    · exact (early s hs.1 h).2.trans (pow_le_pow_left₀ hκ30 (by linarith) 2)
    · -- Minkowski
      rcases (hT1.trans hTt').lt_or_eq with hlt | heq
      · have hsubt : Icc t₁ t' ⊆ I := (Icc_subset_Icc_right ht'T1).trans hsub
        have hU : UniqueDiffOn ℝ (Icc (-C.X) C.X) := uniqueDiffOn_Icc (by linarith)
        have hcont : ∀ r ∈ Icc 0 ((t' - t₁) / C.L ^ 4),
            ContinuousOn (dx C.X (graphFn γ C t₁ um up) 3 r) (Icc (-C.X) C.X) := fun r hr =>
          (Cone.slice_smooth hγ hsubt hlt hJ hr).continuousOn_iteratedDerivWithin (WithTop.coe_le_coe.2 le_top) hU
        have hsTm : sT ∈ Icc 0 ((t' - t₁) / C.L ^ 4) := ⟨hsT0, h.trans hs.2⟩
        have hX0 : -C.X ≤ C.X := by linarith
        have hmk := Z4.l2_mink hX0 (hcont s hs) (hcont sT hsTm).abs continuousOn_const
          (b := fun _ => ε)
          (fun x hx => by
            have := late s h hs.2 3 (by norm_num) le_rfl x hx
            have e := abs_sub_abs_le_abs_sub (dx C.X (graphFn γ C t₁ um up) 3 s x)
              (dx C.X (graphFn γ C t₁ um up) 3 sT x)
            show _ ≤ |dx C.X (graphFn γ C t₁ um up) 3 sT x| + ε
            linarith)
          (fun x _ => abs_nonneg _) (fun _ _ => hε.le)
        have hA : √(∫ x in (-C.X)..C.X, |dx C.X (graphFn γ C t₁ um up) 3 sT x| ^ 2) ≤ κ3 := by
          simp only [sq_abs]
          exact Real.sqrt_le_sqrt ((early sT hsT0 le_rfl).2) |>.trans (Real.sqrt_sq hκ30).le
        have hB : √(∫ x in (-C.X)..C.X, (fun _ => ε) x ^ 2) ≤ 3 * ε := by
          simp only [intervalIntegral.integral_const, smul_eq_mul]
          rw [Real.sqrt_le_left (by positivity)]
          have : C.X - -C.X ≤ 9 := by rw [hCX]; linarith
          nlinarith
        have hI0 : 0 ≤ ∫ x in (-C.X)..C.X, dx C.X (graphFn γ C t₁ um up) 3 s x ^ 2 :=
          intervalIntegral.integral_nonneg hX0 fun _ _ => sq_nonneg _
        have htot : √(∫ x in (-C.X)..C.X, dx C.X (graphFn γ C t₁ um up) 3 s x ^ 2) ≤ Fm.K := by linarith
        calc _ = √(∫ x in (-C.X)..C.X, dx C.X (graphFn γ C t₁ um up) 3 s x ^ 2) ^ 2 := (Real.sq_sqrt hI0).symm
          _ ≤ Fm.K ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) htot 2
      · have : s ≤ sT := by
          have h2 := hs.2
          have h0 : t' - t₁ = 0 := by linarith
          rw [h0, zero_div] at h2
          exact h2.trans hsT0
        exact (early s hs.1 this).2.trans (pow_le_pow_left₀ hκ30 (by linarith) 2)

/-! ### The time map -/

theorem t_mono {B : BSData} {a b : ℝ} (h : ∀ τ ∈ Icc a b, FrameLaw B τ) :
    MonotoneOn (fun τ => (B.P τ).t) (Icc a b) :=
  M1.monotoneOn_of_hasDerivWithinAt ordConnected_Icc (fun τ hτ => (h τ hτ).t_deriv.hasDerivWithinAt)
    (fun τ _ => by positivity)

end Z6

open Z6 in
/-- **Z6 (v2c), conditional on the far part of Z5** (unit Z5c, `h6GeomFar_v2_statement`). -/
theorem b4Open_v2c_of_far (hZ5f : h6GeomFar_v2_statement) : b4Open_v2c_statement := by
  intro S I γ θ₀ B σ ρ hσρ hγ hsym hI hP hϑc hpath hα h5 hend hfar hB4 hax hreg hU
  have hσmem : σ ∈ Icc σ ρ := ⟨le_rfl, hσρ.le⟩
  have hρmem : ρ ∈ Icc σ ρ := ⟨hσρ.le, le_rfl⟩
  have hmono := t_mono (B := B) fun τ hτ => (hpath τ hτ).2.1
  have hmono1 := t_mono (B := B) hP.frame
  set T := (B.P σ).t with hTdef
  set T₁ := (B.P ρ).t with hT1def
  have hTT : T ≤ T₁ := hmono hσmem hρmem hσρ.le
  have hT1 : B.t1 ≤ T := hmono1 ⟨le_rfl, hP.le⟩ ⟨hP.le, le_rfl⟩ hP.le
  have hIσ : Icc B.t1 T ⊆ I := (Icc_subset_Icc_right hTT).trans hI
  obtain ⟨hOc, hOf, -, -⟩ := memB4_closure_v2c_Z4 Cone.h6GeomCone_v2_holds hZ5f hγ hsym hIσ hP hϑc hα h5 hend
    hfar hB4 hax hreg hU
  obtain ⟨δc, hδc, hc⟩ := oApriori_open (ε := 1 / 50) hγ hI hT1 hTT (by norm_num [coneFam]) (by norm_num)
    (by norm_num [coneSlopeLit]) (by norm_num [coneK2Lit, coneFam]) (by norm_num [coneK3Lit])
    (by norm_num [coneK3Lit, coneFam]) hOc
  obtain ⟨δf, hδf, hf⟩ := oApriori_open (ε := 1 / 50) hγ hI hT1 hTT (by norm_num [farFam]) (by norm_num)
    (by norm_num [farSlopeLit]) (by norm_num [farK2Lit, farFam]) (by norm_num [farK3Lit])
    (by norm_num [farK3Lit, farFam]) hOf
  have hct : ContinuousAt (fun τ => (B.P τ).t) σ := (hpath σ hσmem).2.1.t_deriv.continuousAt
  have hev : ∀ᶠ τ in 𝓝 σ, (B.P τ).t < T + min δc δf :=
    hct.eventually (Iio_mem_nhds (by have := lt_min hδc hδf; linarith))
  filter_upwards [Icc_mem_nhdsGE hσρ, nhdsWithin_le_nhds hev] with τ hτ hτt
  have hTτ : T ≤ (B.P τ).t := hmono hσmem hτ hτ.1
  have hτT1 : (B.P τ).t ≤ T₁ := hmono hτ hρmem hτ.2
  have hR := (hpath τ hτ).2.2
  exact ⟨hc _ hTτ hτT1 (by linarith [min_le_left δc δf]) hR.2.2.2.1,
    hf _ hTτ hτT1 (by linarith [min_le_right δc δf]) hR.2.2.2.2⟩

/-- info: 'CWFlow.Hairclip.Zone3V2.Z6.oApriori_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Z6.oApriori_open
/-- info: 'CWFlow.Hairclip.Zone3V2.b4Open_v2c_of_far' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms b4Open_v2c_of_far

end CWFlow.Hairclip.Zone3V2
