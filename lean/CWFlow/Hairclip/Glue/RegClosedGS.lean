import CWFlow.Hairclip.Glue.LateClosedInst
import CWFlow.Hairclip.Gauge.Persist
import CWFlow.Hairclip.U1P.GS4D

/-!
# The bootstrap field `reg_closed`: the (GS) part and the Lemma O part (layers A1, A3)

**STATUS: COMPILED** (`lake build CWFlow.Hairclip.Glue.RegClosedGS` succeeds; all axiom guards pass;
PROGRESS_LOG §33).

`SCOPE_REG_CONT_SLOPE.md` §1 (Block A, rows A1, A3; module A-M1); `PROGRESS_LOG.md` §26–§32 (techniques reused).

`reg_closed_statement` (`Glue/BootstrapInst.lean`) asks for `MemReg σ = MemGS σ ∧ MemG σ` from all members on
`[τ₁, σ)`. For `B = bsCanon …` (`Glue/ChartReg.lean`, `memReg_bsCanon_of_wit`) and `σ ≠ τ₁` this is equivalent to
three chart-free facts about the curve `Γ_{P(σ)}`:

1. **(GS)** at `P(σ)`: a tip chart with `|ku| ≤ ½`, `|u′| ≤ 1` (`GS`);
2. **(G), ray part**: a ray chart on `[14, Ymax(σ)]` with `|f| ≤ ½`, linked to that tip chart (`IsCharts`);
3. **(G), Lemma O clause**: `OMembersAt` at `t(σ)` (every cone/far member's arc persists up to `t(σ)`).

This module proves (1) and (3) for `B = bsOfMod …` (hence `bsCanon`) from the same global premises as
`contLeft_field_bsOfMod` / `lateClosed_field_bsOfMod` plus the members on `[τ₁, σ)`:

* `gs_closed` (generic, A1): GS-4 along a left-continuous frame path, from `U1P.gs_limit_frame` (no GS-2 needed).
* `oGraph_closed` (generic, A3): the Lemma O clause at the limit time from B4 on `[τ₁, σ)`, via Lemma O2
  persistence `Gauge.arcPersist`; the slope hypothesis of persistence comes from B4 at earlier times (arc
  identification `monoArc_eq`) and, on the end slice, from left-continuity of `∂ₓh` (`arcEndCont_of_flow`,
  Lemma O1).
* `regClosed_gs_oMembers_bsOfMod` / `_bsCanon`: (1) ∧ (3) in the exact shape of `reg_closed_statement`'s
  premises.

**Not proved here: (2)**, the ray-chart limit with the moving top `Ymax(τ) = 700λ₁/λ(τ)` (row A2). See
PROGRESS_LOG §33 for what it needs. Consequently `reg_closed_statement` itself is **not** concluded in this module.

## Standing premises (all global; none asserts `MemReg`/`MemGS`/`MemG` or a chart at `σ`)
* `hγ : IsCDF I γ`, `hsym : SymAbout I γ θtip` — flow facts (G6a; `flowIend_of_maxCDF` / `flowIend_of_gamma0`);
* `hτm : ↑τ₁ < τm`, `hsol` — the solution clause of `U1P.modulation_bc` on `[τ₁, τm)` (G4/G5), as in
  `contLeft_field_bsOfMod`;
* the member premises `∀ τ ∈ Ico τ₁ σ, Step3.Mem …` of `reg_closed_statement` (only `MemGS` and `MemB4` are used).
No shrinker numerics (`Num.TipS`, `SigmaTipBox`) are needed for (1) and (3).
-/

open Set Filter Topology

noncomputable section

namespace CWFlow.Hairclip.Glue

/-! ### A1: (GS) at the limit frame -/

section gs

open CWFlow.Curve CWFlow.Hairclip Step3 U1 U1P

/-- **GS-4 along a frame path (A1).** If `τ ↦ (t, λ, ξ)(Q τ)` is left-continuous at `σ` (within `[τ₁, σ)`),
`t(Q σ) ∈ I`, `λ(Q σ) ≠ 0`, and (GS) holds for `Γ_{Q τ}` for every `τ ∈ [τ₁, σ)`, then (GS) holds for `Γ_{Q σ}`.
Premises: `hγ`, `hsym` — flow facts (G6a); `hQ`, `hI`, `hl` — for modulation paths from the solution clause of
`modulation_bc` (`P τ ∈ OMod`, `HasDerivWithinAt`); `hGS` — member `MemGS` on `[τ₁, σ)` (`GSOf.gsWith`). -/
theorem gs_closed (S : Shrinker) {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θtip : ℝ} (hγ : IsCDF I γ)
    (hsym : SymAbout I γ θtip) {Q : ℝ → FramePt} {τ₁ σ : ℝ} (hσ : τ₁ < σ)
    (hQ : ContinuousWithinAt (fun τ => ((Q τ).t, (Q τ).lam, (Q τ).xi)) (Ico τ₁ σ) σ)
    (hI : (Q σ).t ∈ I) (hl : (Q σ).lam ≠ 0)
    (hGS : ∀ τ ∈ Ico τ₁ σ, GS S ((Q τ).curve γ) θtip) :
    GS S ((Q σ).curve γ) θtip := by
  have hxmem : ∀ n : ℕ, σ - (σ - τ₁) * (1 / ((n : ℝ) + 1)) ∈ Ico τ₁ σ := by
    intro n
    have h1 : 0 < 1 / ((n : ℝ) + 1) := by positivity
    have h2 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    have h3 : 0 < σ - τ₁ := by linarith
    refine ⟨?_, ?_⟩
    · nlinarith
    · nlinarith
  have hlim : Tendsto (fun n : ℕ => σ - (σ - τ₁) * (1 / ((n : ℝ) + 1))) atTop (𝓝 σ) := by
    have h := ((tendsto_one_div_add_atTop_nhds_zero_nat).const_mul (σ - τ₁)).const_sub σ
    rwa [mul_zero, sub_zero] at h
  have hxt : Tendsto (fun n : ℕ => σ - (σ - τ₁) * (1 / ((n : ℝ) + 1))) atTop (𝓝[Ico τ₁ σ] σ) :=
    tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall hxmem⟩
  have hq := hQ.tendsto.comp hxt
  exact gs_limit_frame S hγ hsym hq hI hl (fun n => hGS _ (hxmem n))

/-- `B.P τ = toFP (P τ)` for modulation-built data and `τ ≥ τ₁`. -/
theorem bsOfMod_P_of_le {S : Shrinker} {D : SlowData} {γ : ℝ × ℝ → ℂ} {θtip τ₁ : ℝ} {P : ℝ → P4}
    {u θ hy ϑ : ℝ × ℝ → ℝ} {ϑ₁ : ℝ → ℝ} {θend τ : ℝ} (hτ : τ₁ ≤ τ) :
    (bsOfMod S D γ θtip τ₁ P u θ hy ϑ ϑ₁ θend).P τ = toFP (P τ) := by
  show toFP (extPath τ₁ (modField S D γ θtip) P τ) = toFP (P τ)
  rw [extPath_of_le hτ]

/-- **(GS) at `P(σ)` for modulation-built data (A1, `bsOfMod`).** Premises: `hγ`, `hsym` — flow (G6a); `hsol` —
`modulation_bc` solution clause on `[τ₁, σ]` (G4/G5; from the global clause by `hsol_window`); `hGS` — member
`MemGS` on `[τ₁, σ)` (part of `Step3.Mem`). Nothing is assumed at `σ` except the solution clause. -/
theorem gs_closed_bsOfMod (S : Shrinker) (D : SlowData) (I : Set ℝ) (γ : ℝ × ℝ → ℂ) (θtip : ℝ)
    (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip) (τ₁ σ : ℝ) (P : ℝ → P4) {u θ hy ϑ : ℝ × ℝ → ℝ}
    {ϑ₁ : ℝ → ℝ} {θend : ℝ} (hσ : τ₁ < σ)
    (hsol : ∀ τ ∈ Icc τ₁ σ, P τ ∈ OMod S D I γ θtip ∧
      HasDerivWithinAt P (modField S D γ θtip (P τ)) (Ici τ₁) τ)
    (hGS : ∀ τ ∈ Ico τ₁ σ, MemGS S γ θtip (bsOfMod S D γ θtip τ₁ P u θ hy ϑ ϑ₁ θend) τ) :
    GS S (((bsOfMod S D γ θtip τ₁ P u θ hy ϑ ϑ₁ θend).P σ).curve γ) θtip := by
  set B := bsOfMod S D γ θtip τ₁ P u θ hy ϑ ϑ₁ θend with hB
  have hPc : ContinuousOn P (Icc τ₁ σ) := path_continuousOn_of_sol fun τ hτ => (hsol τ hτ).2
  have h3 : ContinuousOn (fun τ => ((P τ).1, (P τ).2.1, (P τ).2.2.1)) (Icc τ₁ σ) :=
    (continuous_fst.comp_continuousOn hPc).prodMk
      (((continuous_fst.comp continuous_snd).comp_continuousOn hPc).prodMk
        ((continuous_fst.comp (continuous_snd.comp continuous_snd)).comp_continuousOn hPc))
  have hg : ContinuousOn (fun τ => ((B.P τ).t, (B.P τ).lam, (B.P τ).xi)) (Icc τ₁ σ) := by
    refine h3.congr fun τ hτ => ?_
    simp only [hB, bsOfMod_P_of_le hτ.1, toFP]
  have hσI : σ ∈ Icc τ₁ σ := ⟨hσ.le, le_rfl⟩
  have hO := (hsol σ hσI).1
  refine gs_closed S hγ hsym hσ ((hg σ hσI).mono Ico_subset_Icc_self) ?_ ?_ fun τ hτ => (hGS τ hτ).gsWith
  · rw [hB, bsOfMod_P_of_le hσ.le]; exact hO.1.1
  · rw [hB, bsOfMod_P_of_le hσ.le]; exact hO.1.2.1.ne'

end gs

/-! ### A3: the Lemma O clause at the limit time -/

section omem

open CWFlow.Curve CWFlow.Hairclip.Step3 CWFlow.Hairclip.Chart CWFlow.Hairclip.Gauge CWFlow.Hairclip.LemmaO

/-- **The Lemma O clause of (G) is closed (A3), one family.** Given the a-priori bounds of B4 at the times
`ts τ`, `τ ∈ [τ₁, σ)`, with `ts τ₁ = t₁`, `ts` left-continuous at `σ`, `t₁ < ts σ` and `[t₁, ts σ] ⊆ I`, every
member's arc through its centre persists as a graph arc up to `ts σ`.
Proof: Lemma O2 persistence (`Gauge.arcPersist`) from the member's arc at `t₁` (taken from B4 at `τ₁`). Its slope
hypothesis `|∂ₓh| ≤ ¼`: at cylinder times `< (ts σ − t₁)/L⁴` by identification with a B4 arc at an earlier time
(`monoArc_eq`); at the end slice by left-continuity of `∂ₓh` (`arcEndCont_of_flow`, Lemma O1).
Premises: `hγ` — flow `IsCDF` (G6a); `h1`, `hts`, `hlt`, `hsub` — for modulation paths from `FrameLaw`
(`t′ = λ⁴`) and `tWindow_bsOfMod`; `hprev` — member B4 on `[τ₁, σ)`. -/
theorem oGraph_closed {Fm : OFamily} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {t₁ lam1 : ℝ} {Θ : Set ℝ}
    {ts : ℝ → ℝ} {τ₁ σ : ℝ} (hγ : IsCDF I γ) (hσ : τ₁ < σ) (h1 : ts τ₁ = t₁)
    (hts : ContinuousWithinAt ts (Iio σ) σ) (hlt : t₁ < ts σ) (hsub : Icc t₁ (ts σ) ⊆ I)
    (hprev : ∀ τ ∈ Ico τ₁ σ, OApriori Fm γ t₁ lam1 Θ (ts τ)) :
    OGraph Fm γ t₁ lam1 Θ (ts σ) := by
  intro θc hθ C hC
  have hL : 0 < C.L ^ 4 := pow_pos C.L_pos 4
  have hAB : -(C.X * C.L) < C.X * C.L := by have := mul_pos C.X_pos C.L_pos; linarith
  obtain ⟨um0, up0, hArc0, hθ0, -⟩ := hprev τ₁ ⟨le_rfl, hσ⟩ θc hθ C hC
  rw [h1] at hArc0
  have hA0 : GraphArc γ C t₁ t₁ (fun _ => um0 t₁) (fun _ => up0 t₁) := by
    have e : ∀ t ∈ Icc t₁ t₁, t = t₁ := fun t ht => le_antisymm ht.2 ht.1
    have h11 : t₁ ∈ Icc t₁ t₁ := ⟨le_rfl, le_rfl⟩
    unfold GraphArc at hArc0 ⊢
    exact ⟨continuousOn_const, continuousOn_const, fun t _ => hArc0.le t₁ h11,
      fun t ht u hu => by rw [e t ht]; exact hArc0.pos t₁ h11 u hu,
      fun t ht => by rw [e t ht]; exact hArc0.left t₁ h11,
      fun t ht => by rw [e t ht]; exact hArc0.right t₁ h11⟩
  -- slope bound at cylinder time `τ'` from B4 at an earlier time `τ` with `t₁ + L⁴τ' ≤ ts τ`
  have step : ∀ s : ℝ, ∀ um up : ℝ → ℝ, GraphArc γ C t₁ s um up → um t₁ = um0 t₁ → up t₁ = up0 t₁ →
      ∀ τ' : ℝ, 0 ≤ τ' → τ' ≤ (s - t₁) / C.L ^ 4 → ∀ τ ∈ Ico τ₁ σ, τ' ≤ (ts τ - t₁) / C.L ^ 4 →
      ∀ x ∈ Icc (-C.X) C.X, |dx C.X (graphFn γ C t₁ um up) 1 τ' x| ≤ 1 / 4 := by
    intro s um up hArc hm hp τ' h0 hs τ hτ hτ' x hx
    obtain ⟨um', up', hArc', hθ', hA'⟩ := hprev τ hτ θc hθ C hC
    have ht1 : t₁ ≤ t₁ + C.L ^ 4 * τ' := le_add_of_nonneg_right (mul_nonneg hL.le h0)
    have hs' : t₁ + C.L ^ 4 * τ' ≤ s := by have := (le_div_iff₀ hL).1 hs; linarith
    have hτ'' : t₁ + C.L ^ 4 * τ' ≤ ts τ := by have := (le_div_iff₀ hL).1 hτ'; linarith
    have hθa : θc ∈ Icc (um t₁) (up t₁) := by rw [hm, hp]; exact hθ0
    have heq := monoArc_eq hAB (MonoArc.mono' hArc hs') (MonoArc.mono' hArc' hτ'') hθa hθ' ht1
      _ ⟨ht1, le_rfl⟩
    have hsl : (fun y => graphFn γ C t₁ um up (τ', y)) = fun y => graphFn γ C t₁ um' up' (τ', y) := by
      funext y
      have hpar : stdParam γ C t₁ um up (τ', y) = stdParam γ C t₁ um' up' (τ', y) :=
        invCoord_congr (F := stdXi γ C t₁) heq.1 heq.2
      show (stdCurve γ C t₁ (τ', stdParam γ C t₁ um up (τ', y))).im =
        (stdCurve γ C t₁ (τ', stdParam γ C t₁ um' up' (τ', y))).im
      rw [hpar]
    have hdx : dx C.X (graphFn γ C t₁ um up) 1 τ' = dx C.X (graphFn γ C t₁ um' up') 1 τ' := by
      funext z; unfold dx; rw [hsl]
    rw [hdx]
    exact hA'.slope τ' ⟨h0, hτ'⟩ x hx
  have good_lt : ∀ s : ℝ, ∀ um up : ℝ → ℝ, GraphArc γ C t₁ s um up → um t₁ = um0 t₁ → up t₁ = up0 t₁ →
      ∀ τ' : ℝ, 0 ≤ τ' → τ' ≤ (s - t₁) / C.L ^ 4 → τ' < (ts σ - t₁) / C.L ^ 4 →
      ∀ x ∈ Icc (-C.X) C.X, |dx C.X (graphFn γ C t₁ um up) 1 τ' x| ≤ 1 / 4 := by
    intro s um up hArc hm hp τ' h0 hs hlt' x hx
    have hlt2 : t₁ + C.L ^ 4 * τ' < ts σ := by have := (lt_div_iff₀ hL).1 hlt'; linarith
    obtain ⟨τ, hτ1, hτ2⟩ := ((hts.tendsto.eventually (Ioi_mem_nhds hlt2)).and (Ioo_mem_nhdsLT hσ)).exists
    exact step s um up hArc hm hp τ' h0 hs τ ⟨hτ2.1.le, hτ2.2⟩
      (by rw [le_div_iff₀ hL]; have : t₁ + C.L ^ 4 * τ' < ts τ := hτ1; linarith) x hx
  obtain ⟨um, up, hArc, hm, hp⟩ := Gauge.arcPersist I γ C t₁ (ts σ) (um0 t₁) (up0 t₁) hγ hsub hlt.le hA0
    (by
      intro s hs um up hArc hm hp τ' hτ' x hx
      have hle : τ' ≤ (ts σ - t₁) / C.L ^ 4 :=
        hτ'.2.trans (div_le_div_of_nonneg_right (by linarith [hs.2]) hL.le)
      rcases hle.lt_or_eq with hlt' | hT
      · exact good_lt s um up hArc hm hp τ' hτ'.1 hτ'.2 hlt' x hx
      · have hsσ : s = ts σ := by
          refine le_antisymm hs.2 ?_
          have h2 := hτ'.2
          rw [hT] at h2
          have := (div_le_div_iff_of_pos_right hL).1 h2
          linarith
        subst hsσ
        subst hT
        have hT0 : 0 < (ts σ - t₁) / C.L ^ 4 := div_pos (by linarith) hL
        have hθa : θc ∈ Icc (um t₁) (up t₁) := by rw [hm, hp]; exact hθ0
        have hc := (arcEndCont_of_flow (Fm := Fm) (lam1 := lam1) (Θ := Θ) hγ hsub hlt θc hθ C hC um up hArc
          hθa).1 1 (Or.inl rfl) x hx
        exact le_of_tendsto hc.tendsto.abs (by
          filter_upwards [Ico_mem_nhdsLT hT0] with s' hs'
          exact good_lt (ts σ) um up hArc hm hp s' hs'.1 hs'.2.le hs'.2 x hx))
  exact ⟨um, up, hArc, by rw [hm, hp]; exact hθ0⟩

end omem

/-! ### Assembly for modulation-built data -/

section assembly

open CWFlow.Curve CWFlow.Hairclip Step3 U1 U1P

/-- **(GS) and the Lemma O clause at `σ` (layers A1 + A3 of `reg_closed`)** for `B = bsOfMod …`, in the exact
shape of `reg_closed_statement`'s premises (`Ds = D.toSlowData`, `θ₀ = θtip`, `τmod = toWithTop τm`, any `K`).
The conclusion is the GS conjunct of `MemReg σ` (as `GS`, i.e. `∃ u θ, GSOf …`) and the third conjunct of `MemG σ`;
the remaining conjunct (ray chart on `[14, Ymax(σ)]` with `|f| ≤ ½`, linked to the tip chart) is NOT proved here.
Premises: `hγ`, `hsym` — flow (G6a); `hτm`, `hsol` — `U1P.modulation_bc` solution clause (G4/G5); the member
premises on `[τ₁, σ)` (`MemGS`, `MemB4` used). -/
theorem regClosed_gs_oMembers_bsOfMod (S : Shrinker) (D : SlowData6) (I : Set ℝ) (γ : ℝ × ℝ → ℂ) (θtip : ℝ)
    (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip) (τ₁ : ℝ) (τm : EReal) (P : ℝ → P4) (u θ hy ϑ : ℝ × ℝ → ℝ)
    (ϑ₁ : ℝ → ℝ) (θend : ℝ) (K : BSConsts) (hτm : (τ₁ : EReal) < τm)
    (hsol : ∀ τ : ℝ, τ₁ ≤ τ → (τ : EReal) < τm →
      P τ ∈ OMod S D.toSlowData I γ θtip ∧
        HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Ici τ₁) τ) :
    ∀ σ : ℝ, (bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend).τ₁ < σ → (σ : WithTop ℝ) < toWithTop τm →
      (∀ τ ∈ Ico (bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend).τ₁ σ,
        Step3.Mem S D.toSlowData γ θtip (bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend) K τ) →
      GS S (((bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend).P σ).curve γ) θtip ∧
        OMembersAt γ (bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend).t1
          (bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend).lam1
          (bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend).ϑ₁
          (bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend).θend
          ((bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend).P σ).t := by
  intro σ hσ' hστ hM
  have hσ : τ₁ < σ := hσ'
  have hw := hsol_window hτm hsol hστ
  refine ⟨gs_closed_bsOfMod S D.toSlowData I γ θtip hγ hsym τ₁ σ P hσ hw fun τ hτ => (hM τ hτ).1.1, ?_⟩
  obtain ⟨hlt, hsub⟩ := tWindow_bsOfMod S D I γ θtip τ₁ σ P u θ hy ϑ ϑ₁ θend hσ hw
  have hts : ContinuousWithinAt (fun τ => ((bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend).P τ).t)
      (Iio σ) σ :=
    (frameLaw_bsOfMod_of (u := u) (θ := θ) (hy := hy) (ϑ := ϑ) (ϑ₁ := ϑ₁) (θend := θend) hσ.le
      (hw σ ⟨hσ.le, le_rfl⟩).2).t_deriv.continuousAt.continuousWithinAt
  exact ⟨oGraph_closed hγ hσ rfl hts hlt hsub fun τ hτ => (hM τ hτ).2.1.2.2.2.2.1,
    oGraph_closed hγ hσ rfl hts hlt hsub fun τ hτ => (hM τ hτ).2.1.2.2.2.2.2⟩

/-- **`bsCanon` corollary** of `regClosed_gs_oMembers_bsOfMod` (same premises; `bsCanon` is `bsOfMod` with specific
chart parameters). With `memReg_bsCanon_of_wit`, `reg_closed_statement` for `bsCanon` now reduces to the existence of
a ray chart of `Γ_{P(σ)}` on `[14, Ymax(σ)]` with `|f| ≤ ½`, linked to the (GS) tip chart (row A2). -/
theorem regClosed_gs_oMembers_bsCanon (S : Shrinker) (D : SlowData6) (I : Set ℝ) (γ : ℝ × ℝ → ℂ) (θtip : ℝ)
    (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip) (τ₁ : ℝ) (τm : EReal) (P : ℝ → P4) (u θ h ϑ : ℝ → ℝ)
    (θend : ℝ) (K : BSConsts) (hτm : (τ₁ : EReal) < τm)
    (hsol : ∀ τ : ℝ, τ₁ ≤ τ → (τ : EReal) < τm →
      P τ ∈ OMod S D.toSlowData I γ θtip ∧
        HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Ici τ₁) τ) :
    ∀ σ : ℝ, (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).τ₁ < σ → (σ : WithTop ℝ) < toWithTop τm →
      (∀ τ ∈ Ico (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).τ₁ σ,
        Step3.Mem S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) K τ) →
      GS S (((bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).P σ).curve γ) θtip ∧
        OMembersAt γ (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).t1
          (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).lam1
          (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).ϑ₁
          (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).θend
          ((bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).P σ).t :=
  regClosed_gs_oMembers_bsOfMod S D I γ θtip hγ hsym τ₁ τm P _ _ _ _ ϑ θend K hτm hsol

end assembly

/-! ### Axiom checks -/

/-- info: 'CWFlow.Hairclip.Glue.gs_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms gs_closed

/-- info: 'CWFlow.Hairclip.Glue.gs_closed_bsOfMod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms gs_closed_bsOfMod

/-- info: 'CWFlow.Hairclip.Glue.oGraph_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms oGraph_closed

/-- info: 'CWFlow.Hairclip.Glue.regClosed_gs_oMembers_bsOfMod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms regClosed_gs_oMembers_bsOfMod

/-- info: 'CWFlow.Hairclip.Glue.regClosed_gs_oMembers_bsCanon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms regClosed_gs_oMembers_bsCanon

end CWFlow.Hairclip.Glue
