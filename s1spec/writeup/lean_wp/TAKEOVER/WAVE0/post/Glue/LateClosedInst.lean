import CWFlow.Hairclip.Glue.ContField
import CWFlow.Hairclip.Glue.BootstrapLate
import CWFlow.Hairclip.Gauge.Gauge
import CWFlow.Hairclip.LemmaO.Partials

/-!
# The bootstrap field `late_closed` for modulation-built bootstrap data

**STATUS: COMPILED** (`lake build CWFlow.Hairclip.Glue.LateClosedInst` succeeds; all axiom guards pass;
PROGRESS_LOG §30, §31).

`PROGRESS_LOG.md` §9 (`Glue/BootstrapLate.lean`: `late_closed_of` with residual premises `hFL`, `hl1`, `hE`,
`hArc`), §22 (current form of `hE`), §26–§29 (techniques reused here), §30 (this module);
`SCOPE_REG_CONT_SLOPE.md` §2.3 (rows B5 `ArcEndCont`, B6 `energyCont`).

For `B = bsOfMod S D γ θtip τ₁ P u θ hy ϑ ϑ₁ θend` (any chart parameters, so also `bsCanon`), `τmod = toWithTop τm`,
`Ds = D.toSlowData`, `θ₀ = θtip`, any constants `K`, we discharge every residual premise of `late_closed_of` and
obtain `late_closed_statement` exactly as defined in `Glue/BootstrapInst.lean`:

* `hFL` (frame law at `σ`) — `frameLaw_bsOfMod_of` with the solution clause on `[τ₁, σ]` (`hsol_window`);
* `hl1` (`λ₁ > 0`) — `P τ₁ ∈ OMod` (`OGS` contains `λ > 0`), `lam_bsOfMod`;
* `hE` (joint left-continuity of the Lemma U energies) — new: `energyU_contOn_of_U1dV` (generic, from the U-1 (d)
  conclusion `U1dVConcl`) and `hE_bsOfMod`. On `[ln 28, ln(379.5λ₁/λ)] ⊂ (ln 14, ln Ymax)` the `s`-derivatives
  of `v ∘ exp` are `pxk j Ĝ − cU α₁ (λ/λ₁)^p p^j e^{ps}`, `Ĝ(τ, s) = ∂_y H(τ, eˢ)`; the moving upper end is handled
  by clamping `s` to `[ln 28, ln(379.5λ₁/λ(τ))]` and Mathlib's
  `continuous_parametric_intervalIntegral_of_continuous` (variable end point); `PsiU` is jointly continuous in
  `(λ, ρ, s)` for `λ, ρ > 0` (`continuousAt_PsiU`). `a ≤ ¼` at `σ` comes from continuity of `a`
  (`a_continuousOn_bsOfMod`), as in `contLeft_ray_bsOfMod`;
* `hArc` (`ArcEndCont` for both families) — new: `arcEndCont_of_flow` (generic: Lemma O1 `Gauge.graphGauge` gives
  `C^∞` of the graph function on the closed cylinder, `LemmaO.iteratedDerivWithin_eq_pdx_iterate` identifies
  `dx` with the iterated partials within the rectangle, `U1P.contOn_param` for `∫ (∂ₓ³h)²`), plus
  `tWindow_bsOfMod` (`t(τ₁) < t(σ)` since `t′ = λ⁴ > 0`, and `[t₁, t(σ)] ⊆ I` by the intermediate value theorem
  and `P τ ∈ OMod`).

## Standing premises (all global; none about continuity of any bootstrap quantity or energy)
Exactly those of `contLeft_field_bsOfMod` (`Glue/ContField.lean`):
* `hN : Num.TipS S`, `htip : SigmaTipBox S` — shrinker numerics (table facts);
* `hγ : IsCDF I γ`, `hsym : SymAbout I γ θtip` — flow facts (G6a; `flowIend_of_maxCDF` / `flowIend_of_gamma0`);
* `hτm : ↑τ₁ < τm`, `hsol` — the solution clause of `U1P.modulation_bc` on `[τ₁, τm)` (G4/G5).
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.Glue

open CWFlow.Curve CWFlow.Hairclip Step3 U1 U1P M1

/-! ### `ArcEndCont` from the flow -/

/-- **`ArcEndCont` from smoothness of the flow** (generic). If `γ` is a curve diffusion flow on an open `I ⊇ [t₁, t]`
and `t₁ < t`, then for every graph arc on `[t₁, t]` the end slice of the graph function is left-continuous.
Premises: `hγ` — `IsCDF` (flow, G6a); `hsub`, `hlt` — the time window (for `bsOfMod`: `tWindow_bsOfMod`). -/
theorem arcEndCont_of_flow {Fm : OFamily} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {t₁ lam1 : ℝ} {Θ : Set ℝ} {t : ℝ}
    (hγ : IsCDF I γ) (hsub : Icc t₁ t ⊆ I) (hlt : t₁ < t) : ArcEndCont Fm γ t₁ lam1 Θ t := by
  intro θc _ C _ um up hArc _
  have hcdf := Gauge.graphGauge I γ C t₁ t um up hγ hsub hlt hArc
  have hT : 0 < (t - t₁) / C.L ^ 4 := div_pos (by linarith) (pow_pos C.L_pos 4)
  have hX : -C.X < C.X := by linarith [C.X_pos]
  have hsm : ContDiffOn ℝ ∞ (Gauge.graphFn γ C t₁ um up) (LemmaO.rect ((t - t₁) / C.L ^ 4) (-C.X) C.X) :=
    hcdf.smooth
  have hcont : ∀ k, ContinuousOn
      ((LemmaO.pdx ((t - t₁) / C.L ^ 4) (-C.X) C.X)^[k] (Gauge.graphFn γ C t₁ um up))
      (LemmaO.rect ((t - t₁) / C.L ^ 4) (-C.X) C.X) := fun k =>
    (LemmaO.contDiffOn_pdx_iterate hsm hT hX k).continuousOn
  have hdx : ∀ k, ∀ s ∈ Icc (0 : ℝ) ((t - t₁) / C.L ^ 4), ∀ x ∈ Icc (-C.X) C.X,
      LemmaO.dx C.X (Gauge.graphFn γ C t₁ um up) k s x =
        (LemmaO.pdx ((t - t₁) / C.L ^ 4) (-C.X) C.X)^[k] (Gauge.graphFn γ C t₁ um up) (s, x) :=
    fun k s hs x hx => LemmaO.iteratedDerivWithin_eq_pdx_iterate hsm hT hX hs k x hx
  have hnhds : Icc 0 ((t - t₁) / C.L ^ 4) ∈ 𝓝[<] ((t - t₁) / C.L ^ 4) :=
    mem_of_superset (Ioo_mem_nhdsLT hT) Ioo_subset_Icc_self
  have hTmem : (t - t₁) / C.L ^ 4 ∈ Icc 0 ((t - t₁) / C.L ^ 4) := ⟨hT.le, le_rfl⟩
  refine ⟨fun k _ x hx => ?_, ?_⟩
  · have h1 : ContinuousOn (fun s =>
        (LemmaO.pdx ((t - t₁) / C.L ^ 4) (-C.X) C.X)^[k] (Gauge.graphFn γ C t₁ um up) (s, x))
        (Icc 0 ((t - t₁) / C.L ^ 4)) :=
      (hcont k).comp (continuous_id.prodMk continuous_const).continuousOn fun s hs => ⟨hs, hx⟩
    have h2 : ContinuousOn (fun s => LemmaO.dx C.X (Gauge.graphFn γ C t₁ um up) k s x)
        (Icc 0 ((t - t₁) / C.L ^ 4)) :=
      h1.congr fun s hs => hdx k s hs x hx
    exact (h2 _ hTmem).mono_of_mem_nhdsWithin hnhds
  · have hF : ContinuousOn (fun q : ℝ × ℝ =>
        (LemmaO.pdx ((t - t₁) / C.L ^ 4) (-C.X) C.X)^[3] (Gauge.graphFn γ C t₁ um up) q ^ 2)
        (Icc 0 ((t - t₁) / C.L ^ 4) ×ˢ Icc (-C.X) C.X) := (hcont 3).pow 2
    have h3 : ContinuousOn (fun s => ∫ x in (-C.X)..C.X, LemmaO.dx C.X (Gauge.graphFn γ C t₁ um up) 3 s x ^ 2)
        (Icc 0 ((t - t₁) / C.L ^ 4)) := by
      refine (contOn_param hT.le hX.le hF).congr fun s hs => ?_
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le hX.le] at hx
      rw [hdx 3 s hs x hx]
    exact (h3 _ hTmem).mono_of_mem_nhdsWithin hnhds

/-! ### Joint continuity of the Lemma U weight -/

/-- `Ψ_ρ(s)` is jointly continuous in `(λ, ρ, s)` at points with `λ > 0`, `ρ > 0` (needs `λ₁ > 0`). -/
theorem continuousAt_PsiU {lam1 : ℝ} (h1 : 0 < lam1) {q : ℝ × ℝ × ℝ} (hl : 0 < q.1) (hρ : 0 < q.2.1) :
    ContinuousAt (fun q : ℝ × ℝ × ℝ => PsiU lam1 q.1 q.2.1 q.2.2) q := by
  have hss : Continuous LemmaO.sstep := LemmaO.contDiff_sstep.continuous
  have hs : Continuous fun q : ℝ × ℝ × ℝ => q.2.2 := continuous_snd.comp continuous_snd
  have he : Continuous fun s : ℝ => etaU (Real.exp s) := by
    unfold etaU
    exact hss.comp (((Real.continuous_exp.div_const 28).log fun s => (by positivity)).div_const _)
  have hc : ContinuousAt (fun q : ℝ × ℝ × ℝ => chiU lam1 (q.1 * Real.exp q.2.2)) q := by
    unfold chiU
    have hin : ContinuousAt (fun q : ℝ × ℝ × ℝ => Real.log (q.1 * Real.exp q.2.2 / (rChi * lam1)) / ell1) q :=
      (ContinuousAt.log ((continuous_fst.mul (Real.continuous_exp.comp hs)).div_const _).continuousAt
        (div_pos (mul_pos hl (Real.exp_pos _)) (mul_pos (by norm_num [rChi]) h1)).ne').div_const _
    exact continuousAt_const.sub (hss.continuousAt.comp hin)
  have hW : Continuous WU := by
    unfold WU
    exact Continuous.inv₀ (by fun_prop) fun s => (by positivity)
  have hWq : ContinuousAt (fun q : ℝ × ℝ × ℝ => WU (q.2.2 - Real.log (q.2.1 / q.1))) q :=
    hW.continuousAt.comp (hs.continuousAt.sub (ContinuousAt.log
      (((continuous_fst.comp continuous_snd).continuousAt).div continuous_fst.continuousAt hl.ne')
      (div_pos hρ hl).ne'))
  have hD : Continuous DU := by unfold DU; fun_prop
  have hp : Continuous phiU := by unfold phiU; fun_prop
  unfold PsiU
  exact (((((he.comp hs).continuousAt.pow 2).mul (hc.pow 2)).mul hWq).mul (hD.comp hs).continuousAt).mul
    (hp.comp hs).continuousAt

/-! ### Joint continuity of the Lemma U energies from U-1 (d) -/

section energy

variable {S : Shrinker} {γ : ℝ × ℝ → ℂ} {θtip : ℝ} {t lam xi α : ℝ → ℝ} {τ₁ τ' : ℝ}
  {W : Set (ℝ × ℝ)} {Θr H : ℝ × ℝ → ℝ} {B : BSData}

/-- Helper of `energyU_contOn_of_U1dV` (split out so that every declaration elaborates under the default
heartbeat limit): on an open chart interval where `f(τ, eˢ) = G(τ, s)` with `G` smooth on an open set, the
`s`-derivatives of `v ∘ exp` are `pxk j G − cU α₁ (λ/λ₁)^p p^j e^{ps}`. -/
theorem sDer_v_eq_pxk_of_chart {B : BSData} {G : ℝ × ℝ → ℝ} {W' : Set (ℝ × ℝ)} (hW'o : IsOpen W')
    (hG : ContDiffOn ℝ ∞ G W') (h1 : 0 < B.lam1) {τ a b : ℝ} (hl : 0 < B.lam τ) (j : ℕ)
    (hfeq : ∀ s ∈ Ioo a b, B.f τ (Real.exp s) = G (τ, s))
    (hmem : ∀ s ∈ Ioo a b, (τ, s) ∈ W') :
    ∀ s ∈ Ioo a b, sDer j (B.v τ) s = pxk j G (τ, s) -
        cU * B.alpha B.τ₁ * (B.lam τ / B.lam1) ^ pExp * (pExp ^ j * Real.exp (pExp * s)) := by
  intro s hs
  have hev : (fun s' => B.v τ (Real.exp s')) =ᶠ[𝓝 s]
      fun s' => G (τ, s') - cU * B.alpha B.τ₁ * (B.lam τ / B.lam1) ^ pExp * Real.exp (pExp * s') := by
    refine Filter.eventuallyEq_of_mem (Ioo_mem_nhds hs.1 hs.2) fun s' hs' => ?_
    show B.f τ (Real.exp s') - U1At (B.alpha B.τ₁) B.lam1 (B.lam τ) (Real.exp s') =
      G (τ, s') - cU * B.alpha B.τ₁ * (B.lam τ / B.lam1) ^ pExp * Real.exp (pExp * s')
    rw [hfeq s' hs']
    unfold U1At U1
    rw [mul_div_right_comm, Real.mul_rpow (div_nonneg hl.le h1.le) (Real.exp_pos s').le,
      ← Real.exp_mul, mul_comm s' pExp]
    ring
  have hq : (τ, s) ∈ W' := hmem s hs
  have hc1 : ContDiffAt ℝ j (fun s' => G (τ, s')) s :=
    (contDiffAt_slice hW'o hG hq).of_le (by exact_mod_cast le_top)
  have hc2 : ContDiffAt ℝ j
      (fun s' => cU * B.alpha B.τ₁ * (B.lam τ / B.lam1) ^ pExp * Real.exp (pExp * s')) s :=
    (contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))).contDiffAt
  unfold sDer
  rw [hev.iteratedDeriv_eq j, iteratedDeriv_fun_sub hc1 hc2, iteratedDeriv_slice hW'o hG j τ s hq,
    iteratedDeriv_const_mul_field, iteratedDeriv_exp_const_mul]

/-- Helper of `energyU_contOn_of_U1dV`: joint continuity of the energy integrand on the moving region
`{(τ, ρ, s) : τ ∈ [τ₁, τ′], ρ ≥ c, s ∈ [ln 28, ln(379.5 λ₁/λ(τ))]}`. -/
theorem integrandU_continuousOn_of_chart {B : BSData} {G : ℝ × ℝ → ℝ} {W' : Set (ℝ × ℝ)} (hW'o : IsOpen W')
    (hG : ContDiffOn ℝ ∞ G W') (h1 : 0 < B.lam1) {τ₁ τ' c : ℝ} (hc : 0 < c)
    (hlc : ContinuousOn B.lam (Icc τ₁ τ')) (hlp : ∀ τ ∈ Icc τ₁ τ', 0 < B.lam τ) (j : ℕ)
    (hmemW : ∀ τ ∈ Icc τ₁ τ', ∀ s, Real.log 14 ≤ s → s ≤ Real.log (379.5 * B.lam1 / B.lam τ) → (τ, s) ∈ W') :
    ContinuousOn (fun q : ℝ × ℝ × ℝ => PsiU B.lam1 (B.lam q.1) q.2.1 q.2.2 *
      (pxk j G (q.1, q.2.2) -
        cU * B.alpha B.τ₁ * (B.lam q.1 / B.lam1) ^ pExp * (pExp ^ j * Real.exp (pExp * q.2.2))) ^ 2)
      {q : ℝ × ℝ × ℝ | q.1 ∈ Icc τ₁ τ' ∧ c ≤ q.2.1 ∧
        q.2.2 ∈ Icc (Real.log 28) (Real.log (379.5 * B.lam1 / B.lam q.1))} := by
  set R3 : Set (ℝ × ℝ × ℝ) := {q | q.1 ∈ Icc τ₁ τ' ∧ c ≤ q.2.1 ∧
    q.2.2 ∈ Icc (Real.log 28) (Real.log (379.5 * B.lam1 / B.lam q.1))} with hR3
  have hlam : ContinuousOn (fun q : ℝ × ℝ × ℝ => B.lam q.1) R3 := hlc.comp continuousOn_fst fun q hq => hq.1
  have hPsi : ContinuousOn (fun q : ℝ × ℝ × ℝ => PsiU B.lam1 (B.lam q.1) q.2.1 q.2.2) R3 := by
    intro q hq
    have hA : ContinuousAt (fun q : ℝ × ℝ × ℝ => PsiU B.lam1 q.1 q.2.1 q.2.2) (B.lam q.1, q.2.1, q.2.2) :=
      continuousAt_PsiU h1 (q := (B.lam q.1, q.2.1, q.2.2)) (hlp q.1 hq.1) (hc.trans_le hq.2.1)
    have hg : ContinuousWithinAt (fun q : ℝ × ℝ × ℝ => (B.lam q.1, q.2.1, q.2.2)) R3 q :=
      (hlam q hq).prodMk continuous_snd.continuousWithinAt
    have hcomp : ContinuousWithinAt ((fun q : ℝ × ℝ × ℝ => PsiU B.lam1 q.1 q.2.1 q.2.2) ∘
        (fun q : ℝ × ℝ × ℝ => (B.lam q.1, q.2.1, q.2.2))) R3 q :=
      ContinuousAt.comp_continuousWithinAt (f := fun q : ℝ × ℝ × ℝ => (B.lam q.1, q.2.1, q.2.2)) hA hg
    exact hcomp
  have hpx : ContinuousOn (fun q : ℝ × ℝ × ℝ => pxk j G (q.1, q.2.2)) R3 :=
    (continuousOn_pxk hW'o hG j).comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).continuousOn
      fun q hq => hmemW q.1 hq.1 q.2.2
        ((Real.log_le_log (by norm_num) (by norm_num)).trans hq.2.2.1) hq.2.2.2
  have hpow : ContinuousOn (fun q : ℝ × ℝ × ℝ => (B.lam q.1 / B.lam1) ^ pExp) R3 :=
    (Real.continuous_rpow_const pExp_nonneg).comp_continuousOn (hlam.div_const _)
  have hex : Continuous fun q : ℝ × ℝ × ℝ => pExp ^ j * Real.exp (pExp * q.2.2) :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul (continuous_snd.comp continuous_snd)))
  exact hPsi.mul ((hpx.sub ((continuousOn_const.mul hpow).mul hex.continuousOn)).pow 2)

/-- **Joint continuity of `(τ, ρ) ↦ 𝔈^ρ_j(τ)`** on `[τ₁, τ′] × [c, ∞)`, `c > 0` (generic `BSData`).
Premises and producers (same as `contOn_ray_of_U1dV`, plus `λ₁ > 0`):
* `hU` — `U1P.U1dV_holds` / `U1dV_of_tipS`; `hP` — path identification (`extPath_of_le`);
* `hmem` — members GS, G (`MemReg`); `hY : 700 ≤ Ymax` — `λ ≤ λ₁` (from `a ≤ ¼`, (F2), via `lam_le_of_path`);
* `hlc`, `hlp` — `λ` continuous and `> 0` (path, `P τ ∈ OMod`); `h1` — `λ₁ > 0` (hand-off / `P τ₁ ∈ OMod`). -/
theorem energyU_contOn_of_U1dV (hU : U1dVConcl S γ θtip t lam xi α τ₁ τ' B.Ymax W Θr H)
    (hP : ∀ τ ∈ Icc τ₁ τ', B.P τ = ⟨t τ, lam τ, xi τ, α τ⟩)
    (hmem : ∀ τ ∈ Icc τ₁ τ', MemGS S γ θtip B τ ∧ MemG S γ θtip B τ)
    (hY : ∀ τ ∈ Icc τ₁ τ', 700 ≤ B.Ymax τ)
    (hlc : ContinuousOn B.lam (Icc τ₁ τ')) (hlp : ∀ τ ∈ Icc τ₁ τ', 0 < B.lam τ) (h1 : 0 < B.lam1)
    {c : ℝ} (hc : 0 < c) (j : ℕ) :
    ContinuousOn (fun p : ℝ × ℝ => energyU B.lam1 (B.lam p.1) p.2 (B.v p.1) j) (Icc τ₁ τ' ×ˢ Ici c) := by
  by_cases hle : τ₁ ≤ τ'
  swap
  · rw [Icc_eq_empty hle, empty_prod]; exact continuousOn_empty _
  have hY0 : ∀ τ ∈ Icc τ₁ τ', yG0 < B.Ymax τ := fun τ hτ =>
    lt_of_lt_of_le (by norm_num [yG0]) (hY τ hτ)
  have hYp : ∀ τ ∈ Icc τ₁ τ', 0 < B.Ymax τ := fun τ hτ => by linarith [hY τ hτ]
  have hfeq : ∀ p ∈ regionV τ₁ τ' yG0 B.Ymax, B.f p.1 p.2 = pθ H p :=
    (f_smoothV_of_U1dV hU hP hY0 hmem).1
  have hpH : ContDiffOn ℝ ∞ (pθ H) W := contDiffOn_pθ hU.W_open hU.H_smooth
  set G : ℝ × ℝ → ℝ := fun q => pθ H (q.1, Real.exp q.2) with hGdef
  set W' : Set (ℝ × ℝ) := {q | (q.1, Real.exp q.2) ∈ W} with hW'def
  have hce : Continuous fun q : ℝ × ℝ => ((q.1, Real.exp q.2) : ℝ × ℝ) :=
    continuous_fst.prodMk (Real.continuous_exp.comp continuous_snd)
  have hW'o : IsOpen W' := hU.W_open.preimage hce
  have hG : ContDiffOn ℝ ∞ G W' :=
    hpH.comp (contDiff_fst.prodMk (Real.contDiff_exp.comp contDiff_snd)).contDiffOn fun q hq => hq
  have hYeq : ∀ τ, B.Ymax τ = 700 * B.lam1 / B.lam τ := fun τ => rfl
  have hu28 : ∀ τ ∈ Icc τ₁ τ', Real.log 28 ≤ Real.log (379.5 * B.lam1 / B.lam τ) := by
    intro τ hτ
    have hl := hlp τ hτ
    have hle1 : B.lam τ ≤ B.lam1 := by
      have := hY τ hτ; rw [hYeq, le_div_iff₀ hl] at this; linarith
    exact Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hl]; nlinarith)
  have huY : ∀ τ ∈ Icc τ₁ τ', Real.log (379.5 * B.lam1 / B.lam τ) < Real.log (B.Ymax τ) := by
    intro τ hτ
    have hl := hlp τ hτ
    rw [hYeq]
    exact Real.log_lt_log (div_pos (by nlinarith) hl) (div_lt_div_of_pos_right (by nlinarith) hl)
  have hmemW : ∀ τ ∈ Icc τ₁ τ', ∀ s, Real.log 14 ≤ s → s ≤ Real.log (B.Ymax τ) → (τ, s) ∈ W' := by
    intro τ hτ s hs1 hs2
    refine hU.region_sub ⟨hτ, ?_, ?_⟩
    · have := Real.exp_le_exp.2 hs1; rw [Real.exp_log (by norm_num)] at this
      show yG0 ≤ Real.exp s; unfold yG0; exact this
    · have := Real.exp_le_exp.2 hs2; rw [Real.exp_log (hYp τ hτ)] at this
      exact this
  -- the `s`-derivatives of `v ∘ exp` in the open chart interval
  have hsD : ∀ τ ∈ Icc τ₁ τ', ∀ s ∈ Ioo (Real.log 14) (Real.log (B.Ymax τ)),
      sDer j (B.v τ) s = pxk j G (τ, s) -
        cU * B.alpha B.τ₁ * (B.lam τ / B.lam1) ^ pExp * (pExp ^ j * Real.exp (pExp * s)) := by
    intro τ hτ
    refine sDer_v_eq_pxk_of_chart hW'o hG h1 (hlp τ hτ) j (fun s' hs' => ?_)
      (fun s' hs' => hmemW τ hτ s' hs'.1.le hs'.2.le)
    have hy : Real.exp s' ∈ Icc yG0 (B.Ymax τ) := by
      refine ⟨?_, ?_⟩
      · have := Real.exp_lt_exp.2 hs'.1; rw [Real.exp_log (by norm_num)] at this
        unfold yG0; exact this.le
      · have := Real.exp_lt_exp.2 hs'.2; rw [Real.exp_log (hYp τ hτ)] at this
        exact this.le
    exact hfeq (τ, Real.exp s') ⟨hτ, hy⟩
  -- the integrand on the moving region
  set Fc : ℝ × ℝ × ℝ → ℝ := fun q => PsiU B.lam1 (B.lam q.1) q.2.1 q.2.2 *
    (pxk j G (q.1, q.2.2) -
      cU * B.alpha B.τ₁ * (B.lam q.1 / B.lam1) ^ pExp * (pExp ^ j * Real.exp (pExp * q.2.2))) ^ 2 with hFc
  set R3 : Set (ℝ × ℝ × ℝ) := {q | q.1 ∈ Icc τ₁ τ' ∧ c ≤ q.2.1 ∧
    q.2.2 ∈ Icc (Real.log 28) (Real.log (379.5 * B.lam1 / B.lam q.1))} with hR3
  have hFcc : ContinuousOn Fc R3 :=
    integrandU_continuousOn_of_chart hW'o hG h1 hc hlc hlp j fun τ hτ s hs1 hs2 =>
      hmemW τ hτ s hs1 (hs2.trans (huY τ hτ).le)
  -- clamping to a globally continuous integrand with a continuous upper end
  have hτcc : Continuous fun x : ℝ × ℝ => clampU τ₁ τ' x.1 := (continuous_clampU τ₁ τ').comp continuous_fst
  have hτcm : ∀ x : ℝ × ℝ, clampU τ₁ τ' x.1 ∈ Icc τ₁ τ' := fun x => clampU_mem hle _
  have huc : Continuous fun x : ℝ × ℝ => Real.log (379.5 * B.lam1 / B.lam (clampU τ₁ τ' x.1)) := by
    have hl : Continuous fun x : ℝ × ℝ => B.lam (clampU τ₁ τ' x.1) := hlc.comp_continuous hτcc hτcm
    exact (continuous_const.div hl fun x => (hlp _ (hτcm x)).ne').log
      fun x => (div_pos (by nlinarith) (hlp _ (hτcm x))).ne'
  set Fh : ℝ × ℝ → ℝ → ℝ := fun x s => Fc (clampU τ₁ τ' x.1, max x.2 c,
    max (Real.log 28) (min s (Real.log (379.5 * B.lam1 / B.lam (clampU τ₁ τ' x.1))))) with hFh
  have hFhc : Continuous (Function.uncurry Fh) := by
    have hg : Continuous fun p : (ℝ × ℝ) × ℝ => ((clampU τ₁ τ' p.1.1, max p.1.2 c,
        max (Real.log 28) (min p.2 (Real.log (379.5 * B.lam1 / B.lam (clampU τ₁ τ' p.1.1))))) : ℝ × ℝ × ℝ) :=
      (hτcc.comp continuous_fst).prodMk (((continuous_snd.comp continuous_fst).max continuous_const).prodMk
        (continuous_const.max (continuous_snd.min (huc.comp continuous_fst))))
    have := hFcc.comp_continuous hg fun p =>
      ⟨hτcm _, le_max_right _ _, le_max_left _ _, max_le (hu28 _ (hτcm _)) (min_le_right _ _)⟩
    exact this
  have hint : Continuous fun x : ℝ × ℝ =>
      ∫ s in Real.log 28..Real.log (379.5 * B.lam1 / B.lam (clampU τ₁ τ' x.1)), Fh x s :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hFhc huc
  refine hint.continuousOn.congr fun x hx => ?_
  obtain ⟨τ, ρ⟩ := x
  obtain ⟨hτ, hρ⟩ := hx
  have hτc' : clampU τ₁ τ' τ = τ := clampU_eq hτ
  have hmx : max ρ c = ρ := max_eq_left hρ
  show energyU B.lam1 (B.lam τ) ρ (B.v τ) j =
    ∫ s in Real.log 28..Real.log (379.5 * B.lam1 / B.lam (clampU τ₁ τ' τ)), Fh (τ, ρ) s
  rw [hτc']
  unfold energyU
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le (hu28 τ hτ)] at hs
  have hcl : max (Real.log 28) (min s (Real.log (379.5 * B.lam1 / B.lam τ))) = s := by
    rw [min_eq_left hs.2, max_eq_right hs.1]
  simp only [hFh, hτc', hmx, hcl, hFc]
  rw [hsD τ hτ s ⟨lt_of_lt_of_le (Real.log_lt_log (by norm_num) (by norm_num)) hs.1,
    lt_of_le_of_lt hs.2 (huY τ hτ)⟩]

end energy

/-! ### Along the modulation path (`B = bsOfMod …`) -/

/-- **Joint continuity of the Lemma U energies on the closed window** for bootstrap data on the modulation path.
Premises exactly those of `contOn_ray_bsOfMod` (`hN`, `htip` numerics; `hγ`, `hsym` flow; `hsol` modulation
solution clause on `[τ₁, σ]`; `ha` (F2) `a ≤ ¼` on `[τ₁, σ]`; `hreg` `MemReg` on `[τ₁, σ]`), plus `τ₁ < σ`. -/
theorem energyU_contOn_bsOfMod (S : Shrinker) (hN : Hairclip.Num.TipS S) (D : SlowData6) (I : Set ℝ)
    (γ : ℝ × ℝ → ℂ) (θtip : ℝ) (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip) (htip : SigmaTipBox S)
    (τ₁ σ : ℝ) (P : ℝ → P4) {u θ hy ϑ : ℝ × ℝ → ℝ} {ϑ₁ : ℝ → ℝ} {θend : ℝ} (hlt : τ₁ < σ)
    (hsol : ∀ τ ∈ Icc τ₁ σ, P τ ∈ OMod S D.toSlowData I γ θtip ∧
      HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Ici τ₁) τ)
    (ha : ∀ τ ∈ Icc τ₁ σ, (bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend).a τ ≤ 1 / 4)
    (hreg : ∀ τ ∈ Icc τ₁ σ, MemReg S γ θtip (bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend) τ)
    {c : ℝ} (hc : 0 < c) (j : ℕ) :
    ContinuousOn (fun p : ℝ × ℝ =>
      energyU (bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend).lam1
        ((bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend).lam p.1) p.2
        ((bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend).v p.1) j) (Icc τ₁ σ ×ˢ Ici c) := by
  set B := bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend with hB
  have hP : ∀ τ ∈ Icc τ₁ σ, B.P τ = ⟨(P τ).1, (P τ).2.1, (P τ).2.2.1, (P τ).2.2.2⟩ := fun τ hτ => by
    show toFP (extPath τ₁ _ P τ) = _; rw [extPath_of_le hτ.1]; rfl
  have hf3 := D.f3_cont
  have hpath : ∀ τ ∈ Icc τ₁ σ, K5.framePt4 (fun τ => (P τ).1) (fun τ => (P τ).2.1) (fun τ => (P τ).2.2.1)
      (fun τ => (P τ).2.2.2) τ ∈ OMod S D.toSlowData I γ θtip ∧ (P τ).1 ∈ I ∧ 0 < (P τ).2.1 ∧
      HasDerivWithinAt (fun τ => (P τ).1) ((P τ).2.1 ^ 4) (Icc τ₁ σ) τ ∧
      HasDerivWithinAt (fun τ => (P τ).2.1)
        (-(1 / 4 - AMod S D.toSlowData γ θtip (P τ) 0) * (P τ).2.1) (Icc τ₁ σ) τ ∧
      HasDerivWithinAt (fun τ => (P τ).2.2.1) (-((P τ).2.1 * AMod S D.toSlowData γ θtip (P τ) 1))
        (Icc τ₁ σ) τ ∧
      HasDerivWithinAt (fun τ => (P τ).2.2.2)
        (D.toSlowData.lamt * (P τ).2.2.2 + AMod S D.toSlowData γ θtip (P τ) 2) (Icc τ₁ σ) τ := by
    intro τ hτ
    obtain ⟨hO, hd⟩ := hsol τ hτ
    have hd' : HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Icc τ₁ σ) τ :=
      hd.mono fun z hz => hz.1
    have e1 := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt τ hd'
    have hd2 := (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt τ hd'
    have e2 := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt τ hd2
    have hd3 := (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt τ hd2
    have e3 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt τ hd3
    have e4 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt τ hd3
    exact ⟨hO, hO.1.1, hO.1.2.1, e1, e2, e3, e4⟩
  have hτ1 : τ₁ ∈ Icc τ₁ σ := ⟨le_rfl, hlt.le⟩
  have hBlam : ∀ τ ∈ Icc τ₁ σ, B.lam τ = (P τ).2.1 := fun τ hτ => by
    show (B.P τ).lam = _; rw [hP τ hτ]
  have ha' : ∀ τ ∈ Icc τ₁ σ, AMod S D.toSlowData γ θtip (P τ) 0 ≤ 1 / 4 := fun τ hτ => by
    have := ha τ hτ
    simp only [hB, bsOfMod] at this
    rwa [extPath_of_le hτ.1] at this
  have hY : ∀ τ ∈ Icc τ₁ σ, 700 ≤ B.Ymax τ := by
    intro τ hτ
    have hl := lam_le_of_path (fun τ hτ => (hpath τ hτ).2.2.2.2.1) (fun τ hτ => (hpath τ hτ).2.2.1) ha' τ hτ
    refine ymax_ge_of_lam_le ?_ ?_
    · rw [hBlam τ hτ]; exact (hpath τ hτ).2.2.1
    · show B.lam τ ≤ B.lam τ₁
      rw [hBlam τ hτ, hBlam τ₁ hτ1]; exact hl
  have hlc0 : ContinuousOn (fun τ => (P τ).2.1) (Icc τ₁ σ) :=
    fun τ hτ => ((hpath τ hτ).2.2.2.2.1).continuousWithinAt
  have hYc : ContinuousOn B.Ymax (Icc τ₁ σ) :=
    ymax_continuousOn hlc0 (fun τ hτ => (hpath τ hτ).2.2.1) hBlam
  have hG : ∀ τ ∈ Icc τ₁ σ, ∃ u θ h ϑ : ℝ → ℝ,
      GRayAt S (FramePt.curve ⟨(P τ).1, (P τ).2.1, (P τ).2.2.1, (P τ).2.2.2⟩ γ) θtip (B.Ymax τ) u θ h ϑ := by
    intro τ hτ
    have hg : GRayAt S ((B.P τ).curve γ) θtip (B.Ymax τ) (B.uAt τ) (fun x => B.θ (τ, x)) (fun y => B.h (τ, y))
        (fun y => B.ϑ (τ, y)) :=
      ⟨(hreg τ hτ).2.1, fun x hx => ((hreg τ hτ).1.2.2.1 x hx).trans_lt (by norm_num),
        fun x hx => ((hreg τ hτ).1.2.2.2 x hx).trans_lt (by norm_num)⟩
    rw [hP τ hτ] at hg
    exact ⟨_, _, _, _, hg⟩
  obtain ⟨W, Θr, H, hU⟩ := U1dV_of_tipS S hN D.toSlowData I γ θtip hγ (OMod S D.toSlowData I γ θtip) _ _ _
    (OMod_open S D.toSlowData hγ hsym htip hf3) (AMod_smooth S D.toSlowData hγ hsym htip hf3 0)
    (AMod_smooth S D.toSlowData hγ hsym htip hf3 1) (AMod_smooth S D.toSlowData hγ hsym htip hf3 2)
    (fun τ => (P τ).1) (fun τ => (P τ).2.1) (fun τ => (P τ).2.2.1) (fun τ => (P τ).2.2.2) τ₁ σ B.Ymax hlt hYc
    (fun τ hτ => lt_of_lt_of_le (by norm_num) (hY τ hτ)) hpath hG
  have hlc : ContinuousOn B.lam (Icc τ₁ σ) := hlc0.congr hBlam
  have hlp : ∀ τ ∈ Icc τ₁ σ, 0 < B.lam τ := fun τ hτ => by rw [hBlam τ hτ]; exact (hpath τ hτ).2.2.1
  exact energyU_contOn_of_U1dV hU hP (fun τ hτ => hreg τ hτ) hY hlc hlp (hlp τ₁ hτ1) hc j

/-- **`hE` of `late_closed_of`, discharged** for `B = bsOfMod …`: the premise exactly as stated in
`Glue/BootstrapLate.lean` (with `Ds = D.toSlowData`, `θ₀ = θtip`, `τmod = toWithTop τm`). `a ≤ ¼` on `[τ₁, σ)`
comes from the member hypotheses (`Step3.Mem`, (F2), `a_le_quarter_of_F2`), at `σ` from continuity of `a`
(`a_continuousOn_bsOfMod`); `MemReg` on `[τ₁, σ]` is the statement's own premise. Standing premises: those of
`contLeft_field_bsOfMod`. -/
theorem hE_bsOfMod (S : Shrinker) (hN : Hairclip.Num.TipS S) (D : SlowData6) (I : Set ℝ)
    (γ : ℝ × ℝ → ℂ) (θtip : ℝ) (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip) (htip : SigmaTipBox S)
    (τ₁ : ℝ) (τm : EReal) (P : ℝ → P4) (u θ hy ϑ : ℝ × ℝ → ℝ) (ϑ₁ : ℝ → ℝ) (θend : ℝ) (K : BSConsts)
    (hτm : (τ₁ : EReal) < τm)
    (hsol : ∀ τ : ℝ, τ₁ ≤ τ → (τ : EReal) < τm →
      P τ ∈ OMod S D.toSlowData I γ θtip ∧
        HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Ici τ₁) τ) :
    ∀ σ : ℝ, (bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend).τ₁ < σ → (σ : WithTop ℝ) < toWithTop τm →
      (∀ τ ∈ Ico (bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend).τ₁ σ,
        Step3.Mem S D.toSlowData γ θtip (bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend) K τ) →
      (∀ τ ∈ Icc (bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend).τ₁ σ,
        MemReg S γ θtip (bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend) τ) →
      ∀ ρ, 0 < ρ → ∀ j < 3, ContinuousWithinAt
        (fun p : ℝ × ℝ => energyU (bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend).lam1
          ((bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend).lam p.1) p.2
          ((bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend).v p.1) j) (Iio σ ×ˢ univ) (σ, ρ) := by
  intro σ hlt hσ hM hR ρ hρ j _
  have hs := hsol_window hτm hsol hσ
  have hσm : σ ∈ Icc τ₁ σ := ⟨hlt.le, le_rfl⟩
  have hac := a_continuousOn_bsOfMod S D I γ θtip hγ hsym htip τ₁ σ P (u := u) (θ := θ) (hy := hy) (ϑ := ϑ)
    (ϑ₁ := ϑ₁) (θend := θend) hs
  have ha : ∀ τ ∈ Ico τ₁ σ, (bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend).a τ ≤ 1 / 4 :=
    fun τ hτ => a_le_quarter_of_F2 (hM τ hτ).2.1.2.1
  have haσ : (bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend).a σ ≤ 1 / 4 :=
    ContinuousWithinAt.closure_le (by rw [closure_Ico (show τ₁ < σ from hlt).ne]; exact hσm)
      ((hac σ hσm).mono Ico_subset_Icc_self) continuousWithinAt_const ha
  have ha' : ∀ τ ∈ Icc τ₁ σ, (bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend).a τ ≤ 1 / 4 := by
    intro τ hτ
    rcases hτ.2.lt_or_eq with h | h
    · exact ha τ ⟨hτ.1, h⟩
    · rw [h]; exact haσ
  have hC := energyU_contOn_bsOfMod S hN D I γ θtip hγ hsym htip τ₁ σ P hlt hs ha' hR
    (half_pos hρ) j
  have hn : Icc τ₁ σ ×ˢ Ici (ρ / 2) ∈ 𝓝[Iio σ ×ˢ univ] (σ, ρ) := by
    refine mem_nhdsWithin.2 ⟨Ioi τ₁ ×ˢ Ioi (ρ / 2), isOpen_Ioi.prod isOpen_Ioi,
      ⟨show τ₁ < σ from hlt, show ρ / 2 < ρ by linarith⟩, ?_⟩
    rintro p ⟨⟨hp1, hp2⟩, hp3, -⟩
    exact ⟨⟨le_of_lt hp1, le_of_lt hp3⟩, Set.mem_Ici.2 (le_of_lt hp2)⟩
  exact (hC (σ, ρ) ⟨hσm, show ρ / 2 ≤ ρ by linarith⟩).mono_of_mem_nhdsWithin hn

/-- The time window of the Lemma O arcs: `t(τ₁) < t(σ)` (`t′ = λ⁴ > 0`) and `[t(τ₁), t(σ)] ⊆ I` (intermediate
value theorem; `t(τ) ∈ I` from `P τ ∈ OMod`). Premise: the modulation solution clause on `[τ₁, σ]`. -/
theorem tWindow_bsOfMod (S : Shrinker) (D : SlowData6) (I : Set ℝ) (γ : ℝ × ℝ → ℂ) (θtip : ℝ)
    (τ₁ σ : ℝ) (P : ℝ → P4) (u θ hy ϑ : ℝ × ℝ → ℝ) (ϑ₁ : ℝ → ℝ) (θend : ℝ) (hlt : τ₁ < σ)
    (hsol : ∀ τ ∈ Icc τ₁ σ, P τ ∈ OMod S D.toSlowData I γ θtip ∧
      HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Ici τ₁) τ) :
    ((bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend).P τ₁).t <
        ((bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend).P σ).t ∧
      Icc ((bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend).P τ₁).t
        ((bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend).P σ).t ⊆ I := by
  have hd : ∀ τ ∈ Icc τ₁ σ, HasDerivAt (fun τ => ((bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend).P τ).t)
      ((bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend).lam τ ^ 4) τ := fun τ hτ =>
    (frameLaw_bsOfMod_of (u := u) (θ := θ) (hy := hy) (ϑ := ϑ) (ϑ₁ := ϑ₁) (θend := θend) hτ.1
      (hsol τ hτ).2).t_deriv
  have hpos : ∀ τ ∈ Icc τ₁ σ, 0 < (bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend).lam τ := by
    intro τ hτ
    rw [lam_bsOfMod hτ.1]
    exact (hsol τ hτ).1.1.2.1
  have hcont : ContinuousOn (fun τ => ((bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend).P τ).t)
      (Icc τ₁ σ) := fun τ hτ => (hd τ hτ).continuousAt.continuousWithinAt
  have hmono : StrictMonoOn (fun τ => ((bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend).P τ).t)
      (Icc τ₁ σ) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont fun τ hτ => ?_
    rw [interior_Icc] at hτ
    rw [(hd τ (Ioo_subset_Icc_self hτ)).deriv]
    exact pow_pos (hpos τ (Ioo_subset_Icc_self hτ)) 4
  refine ⟨hmono ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt, ?_⟩
  intro x hx
  obtain ⟨τ, hτ, rfl⟩ := intermediate_value_Icc hlt.le hcont hx
  show (toFP (extPath τ₁ (modField S D.toSlowData γ θtip) P τ)).t ∈ I
  rw [extPath_of_le hτ.1]
  exact (hsol τ hτ).1.1.1

/-- **`late_closed` field** for modulation-built bootstrap data, exactly `late_closed_statement` of
`Glue/BootstrapInst.lean` (with `Ds = D.toSlowData`, `θ₀ = θtip`, `τmod = toWithTop τm`, any `K`), via
`late_closed_of`. Its four residual premises are discharged here: `hFL` by `frameLaw_bsOfMod_of` (+ `hsol_window`),
`hl1` by `P τ₁ ∈ OMod`, `hE` by `hE_bsOfMod`, `hArc` by `arcEndCont_of_flow` + `tWindow_bsOfMod`.
Standing premises (global): `hN`, `htip` — shrinker numerics; `hγ`, `hsym` — flow facts (G6a); `hτm`, `hsol` —
`U1P.modulation_bc` (G4/G5). Identical to those of `contLeft_field_bsOfMod`. -/
theorem lateClosed_field_bsOfMod (S : Shrinker) (hN : Hairclip.Num.TipS S) (D : SlowData6) (I : Set ℝ)
    (γ : ℝ × ℝ → ℂ) (θtip : ℝ) (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip) (htip : SigmaTipBox S)
    (τ₁ : ℝ) (τm : EReal) (P : ℝ → P4) (u θ hy ϑ : ℝ × ℝ → ℝ) (ϑ₁ : ℝ → ℝ) (θend : ℝ) (K : BSConsts)
    (hτm : (τ₁ : EReal) < τm)
    (hsol : ∀ τ : ℝ, τ₁ ≤ τ → (τ : EReal) < τm →
      P τ ∈ OMod S D.toSlowData I γ θtip ∧
        HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Ici τ₁) τ) :
    late_closed_statement S D.toSlowData γ θtip (bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend) K
      (toWithTop τm) := by
  refine late_closed_of ?_ ?_ (hE_bsOfMod S hN D I γ θtip hγ hsym htip τ₁ τm P u θ hy ϑ ϑ₁ θend K hτm hsol) ?_
  · intro σ h1 h2
    exact frameLaw_bsOfMod_of h1.le (hsol_window hτm hsol h2 σ ⟨h1.le, le_rfl⟩).2
  · show 0 < (bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend).lam τ₁
    rw [lam_bsOfMod le_rfl]
    exact (hsol τ₁ le_rfl hτm).1.1.2.1
  · intro σ h1 h2
    obtain ⟨hlt, hsub⟩ := tWindow_bsOfMod S D I γ θtip τ₁ σ P u θ hy ϑ ϑ₁ θend h1
      (hsol_window hτm hsol h2)
    exact ⟨arcEndCont_of_flow hγ hsub hlt, arcEndCont_of_flow hγ hsub hlt⟩

/-- **`bsCanon` corollary (`late_closed`).** `bsCanon` is `bsOfMod` with specific chart parameters. -/
theorem lateClosed_field_bsCanon (S : Shrinker) (hN : Hairclip.Num.TipS S) (D : SlowData6) (I : Set ℝ)
    (γ : ℝ × ℝ → ℂ) (θtip : ℝ) (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip) (htip : SigmaTipBox S)
    (τ₁ : ℝ) (τm : EReal) (P : ℝ → P4) (u θ h ϑ : ℝ → ℝ) (θend : ℝ) (K : BSConsts)
    (hτm : (τ₁ : EReal) < τm)
    (hsol : ∀ τ : ℝ, τ₁ ≤ τ → (τ : EReal) < τm →
      P τ ∈ OMod S D.toSlowData I γ θtip ∧
        HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Ici τ₁) τ) :
    late_closed_statement S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) K
      (toWithTop τm) :=
  lateClosed_field_bsOfMod S hN D I γ θtip hγ hsym htip τ₁ τm P _ _ _ _ ϑ θend K hτm hsol

/-! ### Axiom checks -/

/-- info: 'CWFlow.Hairclip.Glue.arcEndCont_of_flow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms arcEndCont_of_flow

/-- info: 'CWFlow.Hairclip.Glue.sDer_v_eq_pxk_of_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sDer_v_eq_pxk_of_chart
/-- info: 'CWFlow.Hairclip.Glue.integrandU_continuousOn_of_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms integrandU_continuousOn_of_chart
/-- info: 'CWFlow.Hairclip.Glue.energyU_contOn_of_U1dV' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms energyU_contOn_of_U1dV

/-- info: 'CWFlow.Hairclip.Glue.energyU_contOn_bsOfMod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms energyU_contOn_bsOfMod

/-- info: 'CWFlow.Hairclip.Glue.hE_bsOfMod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hE_bsOfMod

/-- info: 'CWFlow.Hairclip.Glue.tWindow_bsOfMod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tWindow_bsOfMod

/-- info: 'CWFlow.Hairclip.Glue.lateClosed_field_bsOfMod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lateClosed_field_bsOfMod

/-- info: 'CWFlow.Hairclip.Glue.lateClosed_field_bsCanon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lateClosed_field_bsCanon

end CWFlow.Hairclip.Glue
