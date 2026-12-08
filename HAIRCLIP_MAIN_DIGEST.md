# HairclipMain interface digest (for `hairclip_blowup`)

Read-only digest. Nothing was built or elaborated. All paths are relative to `C:\agy\hairclip-main\lean\`.
"VERIFIED" = I read the source text. "INFERRED" = my reasoning, not checked by Lean.

Project options (VERIFIED, `lakefile.toml`): `autoImplicit = false`; lib globs `CWFlow.+` (new files are picked up).

---------------------------------------------------------------------------------------------------------------------
## 0. Name corrections vs. HANDOFF_OPUS_FABLE.md §4 Step 3

| Handoff name | Real fully-qualified name | Where |
|---|---|---|
| `C1Main.exists_maximal_from_gamma0` | `CWFlow.HairclipGlue.exists_maximal_from_gamma0` | HairclipGlue/C1Main.lean:64 |
| `H6_at_time_of_maximal` | `CWFlow.HairclipGlue.H6_at_time_of_maximal` | C1Main.lean:85 |
| `shifted_maximalCDF` | `CWFlow.HairclipGlue.shifted_maximalCDF` | C1Main.lean:101 |
| F0 lift | `CWFlow.HairclipGlue.F0`, `F0_exp`, `lift_F0`, `isLagImmersion_F0`, `F0_sym` | C1Main.lean:37–60 |
| `SymInst.symAbout_of_isFlow` | `CWFlow.HairclipGlue.symAbout_of_isFlow` | HairclipGlue/SymInst.lean:25 |
| `OfFlow.maxCDF_of_isMaximalCDF` | `CWFlow.HairclipGlue.maxCDF_of_isMaximalCDF` | HairclipGlue/OfFlow.lean:30 |
| `endgame_via_core` | `CWFlow.HairclipGlue.endgame_via_core` | OfFlow.lean:68 |
| `Tstar_gt_of_bendingEnergy_bdd` | `CWFlow.Hairclip.C1.Tstar_gt_of_bendingEnergy_bdd` | Hairclip/C1/Uniqueness.lean:703 |
| `p1_uniqueness` | `CWFlow.Hairclip.C1.p1_uniqueness` | Uniqueness.lean:667 |
| `exists_b2_closure_zero` | `CWFlow.Hairclip.C1.exists_b2_closure_zero` (takes a **disjunction** of signs) | Hairclip/C1/Gamma0.lean:180 |
| `U1P.modulation_bc` | `CWFlow.Hairclip.U1P.modulation_bc` (returns no `P2cEnd`; see §B) | Hairclip/U1P/ContSetMod.lean:95 |
| `ModM.ContSetComplete.contSet_BmodM_Iend` | `CWFlow.Hairclip.ModM.contSet_BmodM_Iend` | Hairclip/ModM/ContSetComplete.lean:851 |
| `Bootstrap.bootstrap_closure` | `CWFlow.Hairclip.bootstrap_closure` (abstract, `BootstrapData ι`) | Hairclip/Bootstrap.lean:121 |
| `Cells.firstTouch_of_cells` | `CWFlow.Hairclip.Cells.firstTouch_of_cells` | Hairclip/Cells/BSBridge.lean:71 |
| `Cells.B1_of_cells_A15` | `CWFlow.Hairclip.Cells.B1_of_cells_A15` (NOT the shape `firstTouch_of_cells` wants: it wants `cells_B1_statement T`, i.e. `Cells.cells_B1_A15` / `Cells.cells_B1 _`) | Cells/CellsB1.lean:143, :135, :20 |
| `TotS.jointScaling_totS` | **`CWFlow.Hairclip.Cells.totS_jointScaling`** (name in handoff is wrong) | Cells/TotS.lean:2221 |
| `TotSMono.pairings_le_totS` | `CWFlow.Hairclip.Cells.pairings_le_totS` | Cells/TotSMono.lean:973 |
| `totSOf_normsOf_le_totS` | `CWFlow.Hairclip.Cells.totSOf_normsOf_le_totS` | TotSMono.lean:888 |
| `tableCheck_A15` | `CWFlow.Hairclip.Cells.tableCheck_A15` | Cells/TableCheck.lean:17 |
| `Cells.A15.table` | `CWFlow.Hairclip.Cells.A15.table` | Cells/Table.lean:352 |
| Flux2 main theorems | `CWFlow.Hairclip.Flux2.flux2_I3p_holds`, `...trajHyp_flux_fields`, `...flux2Arith_hair` | Flux2/Flux2.lean:234, 274, 80 |
| `CoreChartProof.SA_theorem_holdsT` | `CWFlow.Hairclip.Step3.SA.D1.SA_theorem_holdsT` | SAD1/CoreChartProof.lean:158 |
| `SA_F1_holds` | `CWFlow.Hairclip.Step3.SA.D1.SA_F1_holds` | CoreChartProof.lean:163 |
| `SA_rampBoxT_holds` | `CWFlow.Hairclip.Step3.SA.D1.SA_rampBoxT_holds` | Sonnet/RampBoxProof.lean:150 |
| `LemmaU.lemmaU_closure` | `CWFlow.Hairclip.LemmaU.lemmaU_closure` | LemmaU/Closure.lean:241 |
| `ufineStrip_of_ufine` | `CWFlow.Hairclip.LemmaU.ufineStrip_of_ufine` | Closure.lean:332 |
| `E02_hair_block2` | `CWFlow.Hairclip.ModM.E02_hair_block2` | ModM/E02Block2.lean:37 |
| `Zone3.memB4_closure_of_bs` etc. | `CWFlow.Hairclip.Zone3.*` | Zone3/Assemble.lean |
| `M1.endgame_of_BS` | `CWFlow.Hairclip.M1.endgame_of_BS` | Hairclip/M1Assemble.lean:146 |
| `Num.TipS` | **`Hairclip.Num.TipS` at ROOT namespace (not under `CWFlow`)** | Hairclip/M1Tip.lean:26–46 |
| `bridgeM_holds`, `subM_holds` | `CWFlow.Hairclip.ModM.bridgeM_holds`, `...subM_holds` | ContSetComplete.lean:350, 638 |
| `bmodM_closed_zero(_Iend)` | `CWFlow.Hairclip.ModM.bmodM_closed_zero(_Iend)` | ModM/CoreBoxesClosed.lean:219, 228 |
| H6/EndFace headlines | `CWFlow.Hairclip.H6.endFaces_disjoint_of_common_pt`, `...meet_and_mem_of_handoff_overlap`, `...h6_strict_drift` | H6/EndFace.lean:273, 610, 786 |

---------------------------------------------------------------------------------------------------------------------
## A. Flow existence / glue

### A.0 Context in force
* `HairclipGlue/C1Main.lean`: `open Set Function Filter`; `open scoped Manifold Topology ContDiff ENNReal ComplexConjugate`;
  `noncomputable section`; `namespace CWFlow.HairclipGlue`; `open CWFlow CWFlow.Curve CWFlow.Hairclip CWFlow.Hairclip.C1`.
  Imports: `CWFlow.Curve.Periodic2Circle`, `CWFlow.Curve.MaxShift`, `CWFlow.HairclipGlue.OfFlow`, `CWFlow.HairclipGlue.SymInst`,
  `CWFlow.Hairclip.C1.Gamma0`, `CWFlow.Hairclip.C1.Uniqueness` (HEAVY).
* `HairclipGlue/OfFlow.lean`: `open Set Function Filter`; `open scoped Manifold Topology ContDiff ENNReal`; `namespace CWFlow.HairclipGlue`; `open CWFlow CWFlow.Curve`. Imports `CWFlow.Curve.Endgame`, `CWFlow.Hairclip.EndgameCore`.
* `HairclipGlue/SymInst.lean`: `open Set`; `open scoped ComplexConjugate`; `namespace CWFlow.HairclipGlue`; `open CWFlow CWFlow.Curve`. Imports `CWFlow.Curve.N1`, `CWFlow.Hairclip.U1P.Join`.

### A.1 C1Main (HairclipGlue/C1Main.lean)
```lean
-- :37
def F0 (b2 : ℝ) (hcl : closureInt b2 = 0) : Circle → ℂ :=
  circleOfPeriodic (X0Curve_periodic hcl)
-- :40
theorem F0_exp {b2 : ℝ} (hcl : closureInt b2 = 0) (α : ℝ) :
    F0 b2 hcl (Circle.exp α) = X0Curve b2 α
-- :44
theorem lift_F0 {b2 : ℝ} (hcl : closureInt b2 = 0) :
    lift (F0 b2 hcl) = X0Curve b2
-- :49
theorem isLagImmersion_F0 {b2 : ℝ} (hcl : closureInt b2 = 0) :
    IsLagImmersion E1 Jc (F0 b2 hcl)
-- :57
theorem F0_sym {b2 : ℝ} (hcl : closureInt b2 = 0) (p : Circle) :
    conj (F0 b2 hcl p⁻¹) = F0 b2 hcl p
-- :64
theorem exists_maximal_from_gamma0 {b2 : ℝ} (hcl : closureInt b2 = 0) :
    ∃ Tstar : ℝ≥0∞, 0 < Tstar ∧ ∃ Φ : ℝ → Circle → ℂ,
      Φ 0 = F0 b2 hcl ∧
      IsMaximalCDF Tstar Φ ∧
      (∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < Tstar → ∀ p : Circle, conj (Φ t p⁻¹) = Φ t p) ∧
      MaxCDF Tstar (fun q : ℝ × ℝ => Φ q.1 (Circle.exp q.2)) ∧
      (∀ T : ℝ, 0 < T → ENNReal.ofReal T < Tstar →
        U1.SymAbout (Ioo 0 T) (fun q : ℝ × ℝ => Φ q.1 (Circle.exp q.2)) 0)
-- :85
theorem H6_at_time_of_maximal {Tstar : ℝ≥0∞} {Φ : ℝ → Circle → ℂ} (hmax : IsMaximalCDF Tstar Φ)
    (hsym0 : ∀ p : Circle, conj (Φ 0 p⁻¹) = Φ 0 p)
    {t₁ : ℝ} (ht₁ : 0 < t₁) (ht₁T : ENNReal.ofReal t₁ < Tstar) :
    Step3.H6 (fun θ => Φ t₁ (Circle.exp θ)) 0
-- :101
theorem shifted_maximalCDF {Tstar : ℝ≥0∞} {Φ : ℝ → Circle → ℂ} (hmax : IsMaximalCDF Tstar Φ)
    {t₁ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁T : ENNReal.ofReal t₁ < Tstar) :
    0 < Tstar - ENNReal.ofReal t₁ ∧ IsMaximalCDF (Tstar - ENNReal.ofReal t₁) (fun t => Φ (t₁ + t))
```
Note: `MaxCDF`, `U1.SymAbout`, `Step3.H6` resolve to `CWFlow.Hairclip.MaxCDF`, `CWFlow.Hairclip.U1.SymAbout`,
`CWFlow.Hairclip.Step3.H6`; `IsMaximalCDF` is `CWFlow.Curve.IsMaximalCDF`. `hsym0` for `H6_at_time_of_maximal` is obtained
from `Φ 0 = F0 b2 hcl` + `F0_sym` (VERIFIED in the proof of `exists_maximal_from_gamma0`, :73–74), but
`exists_maximal_from_gamma0` does **not export** `hsym0` itself — you re-derive it as `fun p => by rw [h0]; exact F0_sym hcl p`
(or use the exported clause at `t = 0`: `(hsymt 0 le_rfl hpos.. p)` needs `ENNReal.ofReal 0 < Tstar`, which is `hpos` after `ofReal_zero`).

### A.2 OfFlow / SymInst
```lean
-- OfFlow.lean:30
theorem maxCDF_of_isMaximalCDF {Tmax : ℝ≥0∞} {Φ : ℝ → Circle → ℂ} (h : IsMaximalCDF Tmax Φ) :
    Hairclip.MaxCDF Tmax (fun q : ℝ × ℝ => Φ q.1 (Circle.exp q.2))
-- OfFlow.lean:44
def constsL (k : EndgameConsts) : Hairclip.EndgameConstsL :=
  ⟨k.abar, k.Cp, k.Θ, k.ℓ, k.ρtip, k.R, k.Cfar, k.Kfar⟩
-- OfFlow.lean:48
theorem trappedL_of_trapped {Tmax Tf : ℝ≥0∞} {Φ : ℝ → Circle → ℂ} {t₁ : ℝ} {lam : ℝ → ℝ} {p : ℝ → ℂ}
    {k : EndgameConsts} (h : Trapped Tmax Tf Φ t₁ lam p k) :
    Hairclip.TrappedL Tmax Tf (fun q : ℝ × ℝ => Φ q.1 (Circle.exp q.2)) t₁ lam p (constsL k)
-- OfFlow.lean:68
theorem endgame_via_core {Tmax Tf : ℝ≥0∞} {Φ : ℝ → Circle → ℂ} {t₁ : ℝ} {lam : ℝ → ℝ} {p : ℝ → ℂ}
    {k : EndgameConsts} (hΦ : IsMaximalCDF Tmax Φ) (h : Trapped Tmax Tf Φ t₁ lam p k) :
    ∃ (T : ℝ) (pstar : ℂ), EndgameConclusion Tmax Tf Φ t₁ lam p k T pstar
-- OfFlow.lean:101  example : type_of% @CWFlow.Curve.endgame := @endgame_via_core
-- SymInst.lean:25
theorem symAbout_of_isFlow {T : ℝ} {Φ : ℝ → Circle → ℂ} (h : IsFlow E1 Jc T Φ)
    (hsym : ∀ p : Circle, conj (Φ 0 p⁻¹) = Φ 0 p) :
    Hairclip.U1.SymAbout (Ioo 0 T) (fun q : ℝ × ℝ => Φ q.1 (Circle.exp q.2)) 0
```
There is **no converse** `TrappedL → Trapped` (VERIFIED by reading OfFlow.lean entirely).

### A.3 Gamma0 (Hairclip/C1/Gamma0.lean; `namespace CWFlow.Hairclip.C1`; `open Set Real MeasureTheory intervalIntegral Function`; `open scoped ContDiff ComplexConjugate Topology`)
```lean
-- :75
def th0 (b2 α : ℝ) : ℝ := b2 * Real.sin (2 * α) + sinSum gamma0Modes α
-- :78
def phi0 (b2 α : ℝ) : ℝ := α + th0 b2 α
-- :81
def theta0 (b2 α : ℝ) : ℝ := -Real.pi / 2 + phi0 b2 α
-- :84
def closureInt (b2 : ℝ) : ℝ := ∫ α in (0 : ℝ)..Real.pi, Real.cos (phi0 b2 α)
-- :87
def unitCis (b2 α : ℝ) : ℂ := Complex.exp ((theta0 b2 α : ℂ) * Complex.I)
-- :90
def X0Curve (b2 α : ℝ) : ℂ :=
  ((X0_re_q : ℝ) : ℂ) + (((L0_q : ℝ) / (2 * Real.pi) : ℝ) : ℂ) * ∫ u in (0 : ℝ)..α, unitCis b2 u
-- :93
theorem L0_pos : (0 : ℝ) < (L0_q : ℝ)
-- :97
theorem b2_lo_le_hi : (b2_lo_q : ℝ) ≤ (b2_hi_q : ℝ)
-- :171
theorem continuous_closureInt : Continuous closureInt
-- :180
theorem exists_b2_closure_zero
    (hsign : (closureInt b2_lo_q ≤ 0 ∧ 0 ≤ closureInt b2_hi_q) ∨
      (closureInt b2_hi_q ≤ 0 ∧ 0 ≤ closureInt b2_lo_q)) :
    ∃ b2 ∈ Icc (b2_lo_q : ℝ) (b2_hi_q : ℝ), closureInt b2 = 0
-- :202
theorem contDiff_X0Curve (b2 : ℝ) : ContDiff ℝ ∞ (X0Curve b2)
-- :210
theorem norm_deriv_X0Curve (b2 α : ℝ) : ‖deriv (X0Curve b2) α‖ = (L0_q : ℝ) / (2 * Real.pi)
-- :214
theorem deriv_X0Curve_ne_zero (b2 α : ℝ) : deriv (X0Curve b2) α ≠ 0
-- :221
theorem X0Curve_symm (b2 α : ℝ) : X0Curve b2 (-α) = conj (X0Curve b2 α)
-- :239
theorem X0Curve_periodic {b2 : ℝ} (hcl : closureInt b2 = 0) : Periodic (X0Curve b2) (2 * Real.pi)
-- :271
theorem X0Curve_H6 {b2 : ℝ} (hcl : closureInt b2 = 0) : Step3.H6 (X0Curve b2) 0
```
`b2_lo_q`, `b2_hi_q` (Hairclip/C1/Gamma0Data.lean:24, :28, `namespace CWFlow.Hairclip.C1` INFERRED from usage):
```lean
def b2_lo_q : ℚ := -1.00245655773267901818047079046973376427630764
def b2_hi_q : ℚ := -1.00245655773267901818045451624389224631924883
```
Handoff writes the bracket as `closureInt b2_lo_q ≥ 0 ≥ closureInt b2_hi_q`; that is the **second** disjunct of `hsign`.

### A.4 Uniqueness (Hairclip/C1/Uniqueness.lean; `namespace CWFlow.Hairclip.C1`; `open Set Real MeasureTheory intervalIntegral Function`; `open scoped ContDiff ENNReal`)
```lean
-- :667
theorem p1_uniqueness {u uTil : ℝ → ℝ → ℝ} {S M : ℝ} (hS : 0 ≤ S) (hM0 : 0 ≤ M)
    (hu_sm : ∀ σ ∈ Icc 0 S, ContDiff ℝ 4 (u σ))
    (huT_sm : ∀ σ ∈ Icc 0 S, ContDiff ℝ 4 (uTil σ))
    (hu_per : ∀ σ ∈ Icc 0 S, Periodic (u σ) (2 * Real.pi))
    (huT_per : ∀ σ ∈ Icc 0 S, Periodic (uTil σ) (2 * Real.pi))
    (hbnd : ∀ σ ∈ Icc 0 S, ∀ α, |deriv (u σ) α| ≤ M ∧ |deriv (uTil σ) α| ≤ M ∧
      |iteratedDeriv 2 (u σ) α| ≤ M ∧ |iteratedDeriv 2 (uTil σ) α| ≤ M)
    (hl2_cont : ContinuousOn (fun σ => ∫ α in (0 : ℝ)..(2 * Real.pi), (u σ α - uTil σ α) ^ 2) (Icc 0 S))
    (hl2_deriv : ∀ σ ∈ Ioo 0 S, HasDerivAt
      (fun s => ∫ α in (0 : ℝ)..(2 * Real.pi), (u s α - uTil s α) ^ 2)
      (2 * ∫ α in (0 : ℝ)..(2 * Real.pi), (P1RHS (u σ) α - P1RHS (uTil σ) α) * (u σ α - uTil σ α)) σ)
    (hinit : ∀ α, u 0 α = uTil 0 α) :
    ∀ σ ∈ Icc 0 S, ∀ α, u σ α = uTil σ α
-- :703
theorem Tstar_gt_of_bendingEnergy_bdd {Tstar : ℝ≥0∞} {γ : ℝ × ℝ → ℂ} (hγ : MaxCDF Tstar γ)
    {t₀ t_end Kmax : ℝ} (ht₀ : 0 ≤ t₀) (hle : t₀ ≤ t_end) (ht₀T : ENNReal.ofReal t₀ < Tstar)
    (hbdd : ∀ t : ℝ, t₀ ≤ t → t ≤ t_end → ENNReal.ofReal t < Tstar →
      CWFlow.Curve.bendingEnergy (fun θ => γ (t, θ)) ≤ Kmax) :
    ENNReal.ofReal t_end < Tstar
```
`p1_uniqueness` is about a scalar PDE `∂_σ u = P1RHS u`; nothing in the tree connects it to `IsMaximalCDF`/`Φ` (INFERRED from reading its statement; it is not needed for the wiring unless Cert4 is phrased via P1).

### A.5 Predicates
```lean
-- Curve/Endgame.lean:39  (namespace CWFlow.Curve; open CWFlow)
structure IsMaximalCDF (Tmax : ℝ≥0∞) (Φ : ℝ → Circle → ℂ) : Prop where
  flow : ∀ T : ℝ, 0 < T → ENNReal.ofReal T < Tmax → IsFlow E1 Jc T Φ
  maximal : ∀ (T : ℝ) (Ψ : ℝ → Circle → ℂ), 0 < T → IsFlow E1 Jc T Ψ → Ψ 0 = Φ 0 →
    ENNReal.ofReal T < Tmax ∧ ∀ t ∈ Icc (0 : ℝ) T, Ψ t = Φ t
-- Curve/Endgame.lean:45
theorem cdf_exists_maximalCDF {F₀ : Circle → ℂ} (hF₀ : IsLagImmersion E1 Jc F₀) :
    ∃ Tmax : ℝ≥0∞, 0 < Tmax ∧ ∃ Φ : ℝ → Circle → ℂ, Φ 0 = F₀ ∧ IsMaximalCDF Tmax Φ

-- Hairclip/MaxCDF.lean:31  (namespace CWFlow.Hairclip; open CWFlow.Curve)
structure MaxCDF (Tmax : ℝ≥0∞) (γ : ℝ × ℝ → ℂ) : Prop where
  cdf  : ∀ T : ℝ, 0 < T → ENNReal.ofReal T ≤ Tmax → IsCDF (Ioo 0 T) γ
  crit : ∀ t₀ : ℝ, 0 ≤ t₀ → ENNReal.ofReal t₀ < Tmax → Tmax ≠ ⊤ →
           ∀ K : ℝ, ∃ t ∈ Ico t₀ Tmax.toReal, K < bendingEnergy fun θ => γ (t, θ)
-- MaxCDF.lean:67,72,81
theorem MaxCDF.isCDF_of_lt (h : MaxCDF Tmax γ) {T : ℝ} (hT : 0 < T) (hlt : ENNReal.ofReal T < Tmax) :
    IsCDF (Ioo 0 T) γ
theorem MaxCDF.slice (h : MaxCDF Tmax γ) {t : ℝ} (ht : 0 < t) (hlt : ENNReal.ofReal t < Tmax) :
    ContDiff ℝ ∞ (fun θ => γ (t, θ)) ∧ (∀ θ, deriv (fun θ' => γ (t, θ')) θ ≠ 0) ∧
      Periodic (fun θ => γ (t, θ)) (2 * Real.pi)
theorem MaxCDF.curv_bdd (h : MaxCDF Tmax γ) {t₁ T : ℝ} (ht₁ : 0 < t₁) (hT : ENNReal.ofReal T < Tmax) :
    ∃ C : ℝ, ∀ t ∈ Icc t₁ T, ∀ θ : ℝ, |curv (fun θ' => γ (t, θ')) θ| ≤ C

-- Curve/Arclength.lean:428 (namespace CWFlow.Curve, INFERRED)
structure IsCDF (I : Set ℝ) (γ : ℝ × ℝ → ℂ) : Prop where
  isOpen : IsOpen I
  smooth : ContDiffOn ℝ ∞ γ (I ×ˢ univ)
  periodic : ∀ t θ, γ (t, θ + 2 * π) = γ (t, θ)
  reg : ∀ t ∈ I, ∀ θ, deriv (fun θ' => γ (t, θ')) θ ≠ 0
  vel : ∀ t ∈ I, ∀ θ, HasDerivAt (fun s => γ (s, θ))
    (-((dS (fun θ' => γ (t, θ')) (dS (fun θ' => γ (t, θ')) (curv (fun θ' => γ (t, θ')))) θ : ℝ) : ℂ) *
      (Complex.I * (deriv (fun θ' => γ (t, θ')) θ / (‖deriv (fun θ' => γ (t, θ')) θ‖ : ℂ)))) t
-- Curve/Lift.lean:27
theorem isCDF_of_forall_isFlow (hΦ : ∀ T' ∈ Ioo 0 T, IsFlow E1 Jc T' Φ) :
    IsCDF (Ioo 0 T) (fun q : ℝ × ℝ => Φ q.1 (Circle.exp q.2))
-- No IsCDF.mono / union lemma exists in the tree (VERIFIED by grep for `IsCDF\.`; only `IsCDF.curv_sq_le`).

-- Hairclip/U1/Defs.lean:66  (namespace CWFlow.Hairclip.U1; open CWFlow.Curve Step3; open scoped ComplexConjugate)
def SymAbout (I : Set ℝ) (γ : ℝ × ℝ → ℂ) (θtip : ℝ) : Prop :=
  ∀ s ∈ I, ∀ θ : ℝ, γ (s, θtip - θ) = conj (γ (s, θtip + θ))
-- U1/Defs.lean:71
def SigmaTipBox (S : Shrinker) : Prop := -2.25 ≤ S.sigmaTip ∧ S.sigmaTip ≤ -2.249
-- U1/Defs.lean:74,77
abbrev P4 : Type := ℝ × ℝ × ℝ × ℝ
def toFP (P : P4) : FramePt := ⟨P.1, P.2.1, P.2.2.1, P.2.2.2⟩
-- U1/Defs.lean:44
structure SlowData5 extends Step3.SlowData where
  psi3_piece : ∀ J ∈ slowPieces, ∃ (O : Set ℝ) (g : ℝ → ℝ), IsOpen O ∧ J ⊆ O ∧ ContDiffOn ℝ ∞ g O ∧ EqOn psi3 g J
  h2_piece : ∀ J ∈ slowPieces, ∃ (O : Set ℝ) (g : ℝ → ℝ), IsOpen O ∧ J ⊆ O ∧ ContDiffOn ℝ ∞ g O ∧ EqOn h2 g J

-- Hairclip/HandOff.lean:120  (namespace CWFlow.Hairclip.Step3; open Set Real; open scoped ContDiff ComplexConjugate)
structure H6 (c : ℝ → ℂ) (θ₀ : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ c
  periodic : ∀ θ, c (θ + 2 * π) = c θ
  immersed : ∀ θ, deriv c θ ≠ 0
  sym : ∀ θ, c (2 * θ₀ - θ) = conj (c θ)
```
`Step3.HandOffWith` / `Step3.HandOff` (HandOff.lean:163, :183) — the Cert4 hand-off object:
```lean
structure HandOffWith (S : Shrinker) (D : SlowData) (γ : ℝ × ℝ → ℂ) (θ₀ : ℝ) (P₁ : FramePt)
    (u θ h ϑ : ℝ → ℝ) (θend : ℝ) : Prop where
  lam_pos : 0 < P₁.lam
  charts : IsCharts S (P₁.curve γ) θ₀ 700 u θ h ϑ
  h1_constr : Constraints S D (wOf D P₁.alpha u)
  h1_alpha : |P₁.alpha| ≤ alpha1
  h1_Lam : LamOf S D P₁.alpha u ≤ sqrtLam1 ^ 2
  h2 : ∀ j < 3, shellE (fun y => slopeOf 700 h y - Uprof P₁.alpha y) j 14 60 ≤ H2thr j
  h2f : ∀ j < 3, shellE (fun y => slopeOf 700 h y - Uprof P₁.alpha y) j 60 700 ≤ H2fthr j
  h3 : ∀ yw ∈ Icc yWin0 yWin1, ∀ j < 4,
    shellE (fun y => slopeOf 700 h y - Uprof P₁.alpha y) j yw (3 / 2 * yw) ≤ H3thr j
  h3_K4 : K4At γ P₁.t P₁.lam (ϑ 200)
  h5 : H5 γ P₁.t P₁.lam ϑ θend
  h6 : H6 (fun θ' => γ (P₁.t, θ')) θ₀
  far_end : (θend = θ₀ + π ∨ θend = θ₀ - π) ∧ 0 ≤ (θend - θ₀) * (θ XS - θ 0)
  gs_ku : ∀ x ∈ Icc (-XS) XS, |S.k x * u x| ≤ 1 / 2
  gs_du : ∀ x ∈ Icc (-XS) XS, |derivWithin u (Icc (-XS) XS) x| ≤ 1
def HandOff (S : Shrinker) (D : SlowData) (γ : ℝ × ℝ → ℂ) (θ₀ : ℝ) (P₁ : FramePt) : Prop :=
  ∃ (u θ h ϑ : ℝ → ℝ) (θend : ℝ), HandOffWith S D γ θ₀ P₁ u θ h ϑ θend
```
`h6` here is exactly what `H6_at_time_of_maximal` produces when `γ = fun q => Φ q.1 (Circle.exp q.2)`, `P₁.t = t₁`, `θ₀ = 0`
(INFERRED: `fun θ' => γ (P₁.t, θ')` is defeq to `fun θ => Φ t₁ (Circle.exp θ)` after `P₁.t = t₁` rewriting). Nothing in the tree consumes `HandOff`
on the path to `endgame_of_BS` (VERIFIED: `endgame_of_BS`/`buildM1Inputs_of_BS`/`modulation_bc` don't mention it).

---------------------------------------------------------------------------------------------------------------------
## B. Modulation

Context: `U1P/ContSetMod.lean`: `open Set Filter Topology`; `noncomputable section`; `namespace CWFlow.Hairclip.U1P`;
`open CWFlow.Curve CWFlow.Hairclip Step3 U1`.
```lean
-- ContSetMod.lean:28
def Iend (t₀ : ℝ) (Tend : EReal) : Set ℝ := {t : ℝ | t₀ < t ∧ (t : EReal) < Tend}
-- :39
def slab (s₀ s ℓ₀ : ℝ) : Set P4 := {P : P4 | s₀ ≤ P.1 ∧ P.1 ≤ s ∧ ℓ₀ ≤ P.2.1}
-- :95
theorem modulation_bc (S : Shrinker) (D : SlowData6) (t₀ : ℝ) (Tend : EReal) (γ : ℝ × ℝ → ℂ) (θtip : ℝ)
    (hγ : IsCDF (Iend t₀ Tend) γ) (hsym : SymAbout (Iend t₀ Tend) γ θtip) (htip : SigmaTipBox S)
    (τ₁ : ℝ) (P₁ : P4) (hP₁ : P₁ ∈ OMod S D.toSlowData (Iend t₀ Tend) γ θtip)
    (hc : ∀ j : Fin 3, cMod S D.toSlowData γ θtip j P₁ = 0) :
    ∃ (τm : EReal) (P : ℝ → P4), (τ₁ : EReal) < τm ∧ P τ₁ = P₁ ∧
      (∀ τ : ℝ, τ₁ ≤ τ → (τ : EReal) < τm →
        P τ ∈ OMod S D.toSlowData (Iend t₀ Tend) γ θtip ∧
          HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Ici τ₁) τ ∧
          ∀ j : Fin 3, cMod S D.toSlowData γ θtip j (P τ) = 0) ∧
      ∀ (𝔅 : Set P4) (cbar αmax : ℝ),
        ContSet S D.toSlowData (Iend t₀ Tend) γ θtip t₀ Tend 𝔅 cbar αmax →
        ∀ τr : ℝ, τm = (τr : EReal) → (∀ τ ∈ Ico τ₁ τr, P τ ∈ 𝔅) →
          Tend ≠ ⊤ ∧ Tendsto (fun τ => ((P τ).1 : EReal)) (𝓝[<] τr) (𝓝 Tend)
```
It returns NO `P2cEnd`, NO `BSData`, NO `FrameLaw`; time is `EReal`. (`P2cEnd` lives in `M1FrameLaw.lean:260`, see §D.)
Note the uniqueness clause of (P2′)(b) is dropped by `modulation_bc` (it is in `modulation_b_of6`, U1P/Misc.lean:40).

```lean
-- U1P/Misc.lean:27 (namespace CWFlow.Hairclip.U1P)
structure SlowData6 extends SlowData5 where
  f3_cont : Continuous f3
-- U1P/ModC.lean:26,29
theorem modField_fst (S : Shrinker) (D : Step3.SlowData) (γ : ℝ × ℝ → ℂ) (θtip : ℝ) (P : P4) :
    (modField S D γ θtip P).1 = P.2.1 ^ 4 := rfl
theorem modField_lam (S : Shrinker) (D : Step3.SlowData) (γ : ℝ × ℝ → ℂ) (θtip : ℝ) (P : P4) :
    (modField S D γ θtip P).2.1 = -(1 / 4 - AMod S D γ θtip P 0) * P.2.1 := rfl
```
(No `modField_xi`/`modField_alpha` lemma found; by the docstring of `modField` the ξ-component is `−λb` with `b = AMod … 1` and
α-component `λ̃α + β` — INFERRED from U1/ModStatement.lean:81–85 docstring and `Lift.frameField`, not opened.)

`U1/ModStatement.lean` (namespace `CWFlow.Hairclip.U1`; `open CWFlow.Curve Step3`):
```lean
-- :46
def cMod (S : Shrinker) (D : Step3.SlowData) (γ : ℝ × ℝ → ℂ) (θtip : ℝ) (j : Fin 3) (P : P4) : ℝ :=
  ipRho S (wTilde S (wOf D P.2.2.2 (gsU S γ θtip (toFP P)))) (fMod S D j)
-- :74
def AMod (S : Shrinker) (D : Step3.SlowData) (γ : ℝ × ℝ → ℂ) (θtip : ℝ) (P : P4) : Fin 3 → ℝ :=
  -((mMod S D γ θtip P)ᵀ⁻¹ *ᵥ rMod S D γ θtip P)
-- :78
def OMod (S : Shrinker) (D : Step3.SlowData) (I : Set ℝ) (γ : ℝ × ℝ → ℂ) (θtip : ℝ) : Set P4 :=
  {P | tlx P ∈ OGS S I γ θtip ∧ (mMod S D γ θtip P).det ≠ 0}
-- :83
def modField (S : Shrinker) (D : Step3.SlowData) (γ : ℝ × ℝ → ℂ) (θtip : ℝ) : P4 → P4 :=
  Lift.frameField D.lamt (fun P => AMod S D γ θtip P 0) (fun P => AMod S D γ θtip P 1)
    (fun P => AMod S D γ θtip P 2)
-- :122
structure ContSet (S : Shrinker) (D : Step3.SlowData) (I : Set ℝ) (γ : ℝ × ℝ → ℂ) (θtip : ℝ) (t₀ : ℝ)
    (Tend : EReal) (𝔅 : Set P4) (cbar αmax : ℝ) : Prop where
  sub : 𝔅 ⊆ OMod S D I γ θtip
  modBound : ∀ P ∈ 𝔅, ∀ i : Fin 3, |AMod S D γ θtip P i| ≤ cbar
  alphaBound : ∀ P ∈ 𝔅, |P.2.2.2| ≤ αmax
  closed : ∀ s₀ s ℓ₀ : ℝ, t₀ < s₀ → (s : EReal) < Tend → 0 < ℓ₀ →
    IsClosed (𝔅 ∩ {P : P4 | s₀ ≤ P.1 ∧ P.1 ≤ s ∧ ℓ₀ ≤ P.2.1})
-- :157
def BmodSet (S : Shrinker) (D : Step3.SlowData) (γ : ℝ × ℝ → ℂ) (θtip Λbar : ℝ) : Set P4 :=
  {P | GSat S γ θtip (toFP P) ∧
    ValidityBox S P.2.2.2 (wOf D P.2.2.2 (gsU S γ θtip (toFP P))) ∧
    LamOf S D P.2.2.2 (gsU S γ θtip (toFP P)) ≤ Λbar}
```

`ModM/ContSetM.lean` (namespace `CWFlow.Hairclip.ModM`; `open CWFlow.Hairclip.Step3 CWFlow.Hairclip.EIS CWFlow.Hairclip.E02S CWFlow.Hairclip.U1 CWFlow.Curve`):
```lean
-- :37
def wAt (S : Shrinker) (D : SlowData) (γ : ℝ × ℝ → ℂ) (θtip : ℝ) (P : P4) : ℝ → ℝ :=
  wOf D P.2.2.2 (gsU S γ θtip (toFP P))
-- :41
structure ModNum (S : Shrinker) (D : SlowData) (B : Finset ℝ) : Prop where
  arith : ModArith modC eiC e02C
  num : NumMod S D modC e02C
  spec : NumSpectral S D e02C
  e0t : NumE0T S D e02C
  e0n : NumE0N S D e02C
  nl : NlPair S D modC B
  tip : SigmaTipBox S
  f3c : Continuous D.f3
  agmin : 0 < e02C.AG_MIN
  numT : NumEIT S D B eiC
-- :54
structure CoreBoxes (S : Shrinker) (α : ℝ) (w : ℝ → ℝ) : Prop where
  e0box : E0Box α w
  jet16 : JetBox16 w
  d1core : ∀ x ∈ Icc (16.25 : ℝ) S.xChi0, |deriv w x| ≤ 0.02
  ebox : EBox S α w
-- :61
def BmodM (S : Shrinker) (D : SlowData) (I : Set ℝ) (γ : ℝ × ℝ → ℂ) (θtip Λbar : ℝ) : Set P4 :=
  {P | P ∈ BmodSet S D γ θtip Λbar ∧ P.1 ∈ I ∧ 0 < P.2.1 ∧ (∀ j : Fin 3, cMod S D γ θtip j P = 0) ∧
    CoreBoxes S P.2.2.2 (wAt S D γ θtip P)}
-- :76
def cbarM (Bbar : ℝ) : ℝ := max (cbarBeta Bbar) (cbarAB Bbar)
-- :80
def bridgeM_statement : Prop :=
  ∀ (S : Shrinker) (D : SlowData) (I : Set ℝ) (γ : ℝ × ℝ → ℂ) (θtip : ℝ) (B : Finset ℝ) (P : P4),
    IsCDF I γ → SymAbout I γ θtip → SigmaTipBox S → Continuous D.f3 → P ∈ OMod S D I γ θtip →
    EIReg D B (wAt S D γ θtip P) →
      ModEq S D P.2.2.2 (AMod S D γ θtip P 0) (-(AMod S D γ θtip P 1)) (AMod S D γ θtip P 2) (wAt S D γ θtip P)
-- :87
def subM_statement : Prop :=
  ∀ (S : Shrinker) (D : SlowData) (I : Set ℝ) (γ : ℝ × ℝ → ℂ) (θtip Λbar : ℝ) (B : Finset ℝ),
    IsCDF I γ → SymAbout I γ θtip → ModNum S D B →
    (∀ P ∈ BmodM S D I γ θtip Λbar, EIReg D B (wAt S D γ θtip P) ∧ E02Tip (wAt S D γ θtip P)) →
      BmodM S D I γ θtip Λbar ⊆ OMod S D I γ θtip
-- :103
theorem alphaBound_M {S : Shrinker} {D : SlowData} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θtip Λbar : ℝ} :
    ∀ P ∈ BmodM S D I γ θtip Λbar, |P.2.2.2| ≤ 2.5e-4
-- DefsEnergy.lean:39   def epsE : ℝ := 1 / 100000
```
(The ContSetM module doc still says bridge/sub "Not proved"; they are proved in ContSetComplete.)

`ModM/ContSetComplete.lean` (namespace `CWFlow.Hairclip.ModM`; `open CWFlow.Curve CWFlow.Hairclip Step3 U1 U1P EIS E02S`; light, NOT yet built per handoff):
```lean
-- :69
theorem modSystem_eq_wtTau
    (S : Shrinker) (D : Step3.SlowData) {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θtip : ℝ}
    (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip) (htip : SigmaTipBox S) (hf3 : Continuous D.f3)
    {P : P4} (hP : tlx P ∈ OGS S I γ θtip) (a b β : ℝ) (j : Fin 3) :
    rMod S D γ θtip P j + a * mMod S D γ θtip P 0 j + b * mMod S D γ θtip P 1 j + β * mMod S D γ θtip P 2 j
      = ipRho S (wtTau S D P.2.2.2 a (-b) β (wAt S D γ θtip P)) (fMod S D j)
-- :350
theorem bridgeM_holds : bridgeM_statement
-- :638
theorem subM_holds : subM_statement
-- :646
theorem cMod_chain_eq_wtTau
    (S : Shrinker) (D : SlowData5) {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θtip : ℝ}
    (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip) (htip : SigmaTipBox S) (hf3 : Continuous D.f3)
    {P : ℝ → P4} {τ₁ τ' : ℝ} (hτ : τ₁ < τ')
    (hP : ∀ τ ∈ Icc τ₁ τ', P τ ∈ OMod S D.toSlowData I γ θtip ∧
      HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Icc τ₁ τ') τ) :
    ∀ j : Fin 3, ∀ τ ∈ Icc τ₁ τ',
      HasDerivWithinAt (fun σ => cMod S D.toSlowData γ θtip j (P σ)) 0 (Icc τ₁ τ') τ
-- :830
theorem contSet_BmodM
    (S : Shrinker) (D : SlowData5) {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θtip t₀ Tend Λbar Bbar : ℝ}
    (B : Finset ℝ) (N : ModNum S D.toSlowData B)
    (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip) (hIsub : Icc t₀ Tend ⊆ I)
    (hB0 : 0 ≤ Bbar) (hΛ : Λbar ≤ epsE * Bbar ^ 2)
    (hreg : ∀ P ∈ BmodM S D.toSlowData (Icc t₀ Tend) γ θtip Λbar,
      EIReg D.toSlowData B (wAt S D.toSlowData γ θtip P) ∧ E02Tip (wAt S D.toSlowData γ θtip P)) :
    U1.ContSet S D.toSlowData I γ θtip t₀ Tend
      (BmodM S D.toSlowData (Icc t₀ Tend) γ θtip Λbar) (cbarM Bbar) 2.5e-4
-- :851
theorem contSet_BmodM_Iend
    (S : Shrinker) (D : SlowData5) {γ : ℝ × ℝ → ℂ} {θtip t₀ Λbar Bbar : ℝ} {Tend : EReal}
    (B : Finset ℝ) (N : ModNum S D.toSlowData B)
    (hγ : IsCDF (Iend t₀ Tend) γ) (hsym : SymAbout (Iend t₀ Tend) γ θtip)
    (hB0 : 0 ≤ Bbar) (hΛ : Λbar ≤ epsE * Bbar ^ 2)
    (hreg : ∀ P ∈ BmodM S D.toSlowData (Iend t₀ Tend) γ θtip Λbar,
      EIReg D.toSlowData B (wAt S D.toSlowData γ θtip P) ∧ E02Tip (wAt S D.toSlowData γ θtip P)) :
    U1.ContSet S D.toSlowData (Iend t₀ Tend) γ θtip t₀ Tend
      (BmodM S D.toSlowData (Iend t₀ Tend) γ θtip Λbar) (cbarM Bbar) 2.5e-4
-- :871
theorem bmodM_cMod_const_of_sol
    (S : Shrinker) (D : SlowData5) {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θtip Λbar : ℝ}
    (B : Finset ℝ) (N : ModNum S D.toSlowData B)
    (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip)
    (hreg : ∀ P ∈ BmodM S D.toSlowData I γ θtip Λbar,
      EIReg D.toSlowData B (wAt S D.toSlowData γ θtip P) ∧ E02Tip (wAt S D.toSlowData γ θtip P))
    {P : ℝ → P4} {τ₁ τ' : ℝ} (hτ : τ₁ < τ')
    (hP : ∀ τ ∈ Icc τ₁ τ', P τ ∈ BmodM S D.toSlowData I γ θtip Λbar ∧
      HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Icc τ₁ τ') τ)
    (j : Fin 3) (τ : ℝ) (hτm : τ ∈ Icc τ₁ τ') :
    cMod S D.toSlowData γ θtip j (P τ) = cMod S D.toSlowData γ θtip j (P τ₁)
```
`ModM/CoreBoxesClosed.lean` (namespace `CWFlow.Hairclip.ModM`; `open CWFlow.Curve CWFlow.Hairclip Step3 U1 U1P`):
```lean
-- :219
theorem bmodM_closed_zero (S : Shrinker) (D : SlowData5) {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θtip : ℝ}
    (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip) (htip : SigmaTipBox S) (hf3 : Continuous D.f3)
    {t₀ Tend s₀ s ℓ₀ Λbar : ℝ} (hIsub : Icc t₀ Tend ⊆ I) (hℓ₀ : 0 < ℓ₀) :
    IsClosed (BmodM S D.toSlowData (Icc t₀ Tend) γ θtip Λbar ∩ slab s₀ s ℓ₀)
-- :228
theorem bmodM_closed_zero_Iend (S : Shrinker) (D : SlowData5) (t₀ : ℝ) (Tend : EReal)
    {γ : ℝ × ℝ → ℂ} {θtip : ℝ}
    (hγ : IsCDF (Iend t₀ Tend) γ) (hsym : SymAbout (Iend t₀ Tend) γ θtip) (htip : SigmaTipBox S)
    (hf3 : Continuous D.f3) {s₀ s ℓ₀ Λbar : ℝ}
    (hs₀ : t₀ < s₀) (hs : (s : EReal) < Tend) (hℓ₀ : 0 < ℓ₀) :
    IsClosed (BmodM S D.toSlowData (Iend t₀ Tend) γ θtip Λbar ∩ slab s₀ s ℓ₀)
```
Type match check (INFERRED): `modulation_bc` with `D : SlowData6` uses `D.toSlowData` (= `D.toSlowData5.toSlowData`);
`contSet_BmodM_Iend S D.toSlowData5 …` produces `ContSet S D.toSlowData5.toSlowData (Iend t₀ Tend) γ θtip t₀ Tend …` —
should unify with the `ContSet S D.toSlowData …` hypothesis of `modulation_bc` (parent-projection chain). `cbar := cbarM Bbar`, `αmax := 2.5e-4`.

Related ModM producers of `ModNum` sub-fields: `ModM.modArith_hair : ModArith modC eiC e02C` (ModM/Arith.lean:6714);
`ModM.nlPair_of_modC2 … (h0 : NumNl0 S D modC) (hf : F3Reg D Bf) (hT : NumE0T S D e02C) (hγ : NlIntGam S D) : NlPair S D modC B`
(ModM/NlPairFinal2.lean:76; also needs `-2.25 ≤ S.sigmaTip`, `S.sigmaTip ≤ -2.249`). `ModM.ebox_of` (E02Block.lean:58):
`(hlo : -2.25 ≤ S.sigmaTip) (hhi : S.sigmaTip ≤ -2.249) (h0 : E0Box α w) (h8 : H8Box α w) (hJ : JetBox16 w) : EBox S α w`.

---------------------------------------------------------------------------------------------------------------------
## C. Bootstrap

### C.1 `bootstrap_closure` is ABSTRACT (Hairclip/BootstrapStatement.lean, Bootstrap.lean; `namespace CWFlow.Hairclip`; `universe u`)
```lean
-- BootstrapStatement.lean:43
structure BootstrapData (ι : Type u) where
  τ₁ : ℝ
  τmod : WithTop ℝ
  Reg : ℝ → Prop
  Q : ι → ℝ → ℝ
  c : ι → ℝ
  c' : ι → ℝ
  Late : ℝ → Prop
  NoGap : ℝ → Prop
-- :66–75 (namespace BootstrapData; variable {ι : Type u} (D : BootstrapData ι))
def Others (τ : ℝ) : Prop := D.Reg τ ∧ (∀ i, D.Q i τ ≤ D.c i) ∧ D.Late τ
def Mem (τ : ℝ) : Prop := D.Others τ ∧ D.NoGap τ
def BS (σ : ℝ) : Prop := ∀ τ ∈ Icc D.τ₁ σ, D.Mem τ
-- :80
structure BootstrapHyp {ι : Type u} (D : BootstrapData ι) : Prop where
  start : (D.τ₁ : WithTop ℝ) < D.τmod
  gap : ∀ i, D.c' i < D.c i
  init_reg : D.Reg D.τ₁
  init_gap : ∀ i, D.Q i D.τ₁ ≤ D.c i
  init_late : D.Late D.τ₁
  improve : ∀ σ : ℝ, (σ : WithTop ℝ) < D.τmod → D.BS σ → ∀ i, ∀ τ ∈ Icc D.τ₁ σ, D.Q i τ ≤ D.c' i
  reg_closed : ∀ σ : ℝ, D.τ₁ < σ → (σ : WithTop ℝ) < D.τmod →
    (∀ τ ∈ Ico D.τ₁ σ, D.Mem τ) → D.Reg σ
  reg_open : ∀ σ : ℝ, (σ : WithTop ℝ) < D.τmod → D.BS σ →
    ∃ δ > 0, ∀ τ ∈ Icc σ (σ + δ), D.Reg τ
  cont : ∀ σ : ℝ, (σ : WithTop ℝ) < D.τmod → (∀ τ ∈ Icc D.τ₁ σ, D.Reg τ) →
    ∀ i, ContinuousOn (D.Q i) (Icc D.τ₁ σ)
  late_closed : ∀ σ : ℝ, D.τ₁ < σ → (σ : WithTop ℝ) < D.τmod →
    (∀ τ ∈ Ico D.τ₁ σ, D.Mem τ) → (∀ τ ∈ Icc D.τ₁ σ, D.Reg τ) → D.Late σ
  late_open : ∀ σ ρ : ℝ, σ < ρ → (ρ : WithTop ℝ) < D.τmod → D.BS σ →
    (∀ τ ∈ Icc D.τ₁ ρ, D.Reg τ) → ∀ᶠ τ in 𝓝[≥] σ, D.Late τ
  first_touch : ∀ σ : ℝ, (σ : WithTop ℝ) < D.τmod → (∀ τ ∈ Icc D.τ₁ σ, D.Others τ) →
    ∀ τ ∈ Icc D.τ₁ σ, D.NoGap τ
-- :123
def bootstrap_closure_statement : Prop :=
  ∀ (ι : Type u) [Finite ι] (D : BootstrapData ι), BootstrapHyp D →
    ∀ τ' : ℝ, D.τ₁ ≤ τ' → (τ' : WithTop ℝ) < D.τmod → D.BS τ'
-- Bootstrap.lean:31
theorem bootstrap_closure_upTo {ι : Type u} [Finite ι] (D : BootstrapData ι) (H : BootstrapHyp D)
    (b : ℝ) (hb1 : D.τ₁ ≤ b) (hb : (b : WithTop ℝ) < D.τmod) : D.BS b
-- Bootstrap.lean:121
theorem bootstrap_closure : bootstrap_closure_statement.{u}
```
There is **no** instantiation of `BootstrapData` with the Step3 members anywhere (VERIFIED: `BootstrapData|BootstrapHyp|bootstrap_closure`
occur only in Bootstrap.lean, BootstrapStatement.lean and in comments of BSMembers.lean:238,242 and Cells/BSBridge.lean:11,68).

### C.2 The concrete members (Hairclip/BSMembers.lean; `namespace CWFlow.Hairclip.Step3`; `open Set Real`)
```lean
-- :48
structure BSData where
  τ₁ : ℝ
  P : ℝ → FramePt
  a : ℝ → ℝ
  b : ℝ → ℝ
  u : ℝ × ℝ → ℝ
  θ : ℝ × ℝ → ℝ
  h : ℝ × ℝ → ℝ
  ϑ : ℝ × ℝ → ℝ
  ϑ₁ : ℝ → ℝ
  θend : ℝ
-- :67
structure BSConsts where
  alphaBar : ℝ → ℝ
  Lbar : ℝ → ℝ
  twoC : ℝ
  Eh : ℕ → ℝ
  Bh : ℕ → ℝ
  C0 : ℕ → ℝ
  C1 : ℕ → ℝ
-- :88–108 (namespace BSData; variable (B : BSData))
def lam (τ : ℝ) : ℝ := (B.P τ).lam
def alpha (τ : ℝ) : ℝ := (B.P τ).alpha
def lam1 : ℝ := (B.P B.τ₁).lam
def t1 : ℝ := (B.P B.τ₁).t
def Ymax (τ : ℝ) : ℝ := 700 * B.lam1 / B.lam τ
def uAt (τ : ℝ) : ℝ → ℝ := fun x => B.u (τ, x)
def w (D : SlowData) (τ : ℝ) : ℝ → ℝ := wOf D (B.alpha τ) (B.uAt τ)
def f (τ : ℝ) : ℝ → ℝ := slopeOf (B.Ymax τ) fun y => B.h (τ, y)
def fD (τ : ℝ) : ℝ → ℝ := slopeD (B.Ymax τ) fun y => B.h (τ, y)
def vA (τ : ℝ) : ℝ → ℝ := fun y => B.f τ y - Uprof (B.alpha τ) y
def v (τ : ℝ) : ℝ → ℝ := fun y => B.f τ y - U1At (B.alpha B.τ₁) B.lam1 (B.lam τ) y
-- :124
structure FrameLaw (B : BSData) (τ : ℝ) : Prop where
  t_deriv : HasDerivAt (fun σ => (B.P σ).t) (B.lam τ ^ 4) τ
  lam_deriv : HasDerivAt B.lam (-(1 / 4 - B.a τ) * B.lam τ) τ
  xi_deriv : HasDerivAt (fun σ => (B.P σ).xi) (-(B.lam τ * B.b τ)) τ
-- section members: variable (S : Shrinker) (D : SlowData) (γ : ℝ × ℝ → ℂ) (θ₀ : ℝ) (B : BSData) (K : BSConsts) (τ : ℝ)
def MemGS : Prop :=
  GSOf S ((B.P τ).curve γ) θ₀ (1 / 2) 1 (B.uAt τ) fun x => B.θ (τ, x)
def MemG : Prop :=
  IsCharts S ((B.P τ).curve γ) θ₀ (B.Ymax τ) (B.uAt τ) (fun x => B.θ (τ, x)) (fun y => B.h (τ, y))
      (fun y => B.ϑ (τ, y)) ∧
    (∀ y ∈ Icc yG0 (B.Ymax τ), |B.f τ y| ≤ 1 / 2) ∧
    OMembersAt γ B.t1 B.lam1 B.ϑ₁ B.θend (B.P τ).t
def MemB1a : Prop := |B.alpha τ| ≤ K.alphaBar τ
def MemB1b : Prop := LamOf S D (B.alpha τ) (B.uAt τ) ≤ K.Lbar τ + K.twoC
structure ValidityBox (α : ℝ) (w : ℝ → ℝ) : Prop where
  alpha : |α| ≤ 5e-4
  A : shapeRhoSq S w 0 ≤ (1e-3) ^ 2
  W1 : shapeRhoSq S w 1 ≤ (1e-3) ^ 2
  strip : ∀ x ∈ Icc S.xChi0 S.xChi1, |w x| ≤ 0.02 ∧ |wD1 w x| ≤ 0.02 ∧ |wD2 w x| ≤ 0.02
structure B1cBox (α : ℝ) (w : ℝ → ℝ) : Prop where
  alpha : |α| ≤ 2.5e-4
  ir : ∀ x ∈ Icc (10.25 : ℝ) 16.25, |w x| ≤ 1e-3 ∧ |wD1 w x| ≤ 1e-3
  d1 : ∀ x ∈ Icc (16.25 : ℝ) 60, |wD1 w x| ≤ 0.02
  w34 : ∀ x ∈ Icc (0 : ℝ) 34.25, |w x| ≤ 0.02
  w60 : ∀ x ∈ Icc (34.25 : ℝ) 60, |w x| ≤ 1 / 2
  tip : ∀ x ∈ Icc (0 : ℝ) 8, |w x| ≤ 1e-4 ∧ |wD1 w x| ≤ 1e-4
  d2a : (∀ x ∈ Icc (16.25 : ℝ) 31.25, |w x| ≤ 0.01 ∧ |wD1 w x| ≤ 0.01) ∧ |α| ≤ 1e-3
  valid : ValidityBox S α w
def MemB1c : Prop := B1cBox S (B.alpha τ) (B.w D τ)
def MemF1 : Prop :=
  ∀ k : ℕ, k = 1 ∨ k = 2 → ∀ τa T : ℝ, B.τ₁ ≤ τa → 0 ≤ T → τa + T ≤ τ →
    ∫ τ' in τa..(τa + T), ∫ s in Real.log 28..Real.log 350,
        Real.exp (-(4 * s)) * (28 / Real.exp s) * sDer (k + 2) (B.vA τ') s ^ 2
      ≤ 2 * (K.C0 k + K.C1 k * T)
def MemF2 : Prop := |B.a τ| ≤ 1e-6 ∧ |B.b τ| ≤ 1e-6
structure MemB2 : Prop where
  s0 : ∀ y ∈ Icc (28 : ℝ) 60, ∀ y' ∈ Icc (28 : ℝ) 60, |B.vA τ y| + |dProf D (B.alpha τ) y'| ≤ 0.0153
  s1 : ∀ x ∈ Icc (34.25 : ℝ) 60, yOf x * |wD2 (B.w D τ) x| ≤ 0.6
  f0 : ∀ y ∈ Icc (28 : ℝ) 60, |B.f τ y| ≤ 0.11
  f1 : ∀ y ∈ Icc (28 : ℝ) 60, |B.fD τ y| ≤ 0.52
  energy : ∀ j < 3, energyA (B.vA τ) j ≤ 2 * K.Eh j
def MemB3Ua : Prop :=
  ∀ ρ : ℝ, Launched B.lam1 B.lam B.τ₁ τ ρ → ∀ j < 3, energyU B.lam1 (B.lam τ) ρ (B.v τ) j ≤ 2 * K.Bh j
def MemB3Ubc : Prop :=
  ∀ y : ℝ, 56 ≤ y → B.lam τ * y < rChi * B.lam1 →
    |B.f τ y| ≤ 0.15 ∧ |B.fD τ y| ≤ 0.52 ∧ |B.v τ y| ≤ 0.16
def MemB4 : Prop := B4 γ B.t1 B.lam1 B.ϑ₁ B.θend (B.P τ).t
def MemReg : Prop := MemGS S γ θ₀ B τ ∧ MemG S γ θ₀ B τ
def MemScalar : Prop :=
  MemB1c S D B τ ∧ MemF2 B τ ∧ MemB2 D B K τ ∧ MemB3Ubc B τ ∧ MemB4 γ B τ
def MemLate : Prop := MemF1 B K τ ∧ MemB3Ua B K τ
def MemNoGap : Prop := MemB1a B K τ ∧ MemB1b S D B K τ
def Mem : Prop :=
  MemReg S γ θ₀ B τ ∧ MemScalar S D γ B K τ ∧ MemLate B K τ ∧ MemNoGap S D B K τ
def BS (τ' : ℝ) : Prop := ∀ τ ∈ Icc B.τ₁ τ', Mem S D γ θ₀ B K τ
def InBmod : Prop :=
  MemGS S γ θ₀ B τ ∧ ValidityBox S (B.alpha τ) (B.w D τ) ∧ MemB1b S D B K τ
def UFine (Bfine : ℕ → ℝ) (τ' : ℝ) : Prop :=
  ∀ τ ∈ Icc B.τ₁ τ', ∀ ρ ∈ Icc (150 * B.lam1) (168.67 * B.lam1), ∀ j < 3,
    energyU B.lam1 (B.lam τ) ρ (B.v τ) j ≤ Bfine j
```
Explicit arg orders (VERIFIED from usage): `MemReg S γ θ₀ B τ`, `MemScalar S D γ B K τ`, `MemLate B K τ`, `MemNoGap S D B K τ`,
`Mem S D γ θ₀ B K τ`, `MemG S γ θ₀ B τ`, `MemB4 γ B τ`, `MemB2 D B K τ`, `MemF2 B τ`, `UFine B Bfine τ'`.
`FramePt` (DefsChart.lean:36, `CWFlow.Hairclip.Step3.FramePt`): fields `t lam xi alpha : ℝ`; `FramePt.curve P γ θ = (γ (P.t, θ) - (P.xi : ℂ)) / (P.lam : ℂ)`.

### C.3 Cells (namespace `CWFlow.Hairclip.Cells`)
```lean
-- Cells/Defs.lean:37,48,52,64,69
structure VState where
  A : ℝ
  B : ℝ
  D4 : ℝ
  V0 : ℝ
  V2 : ℝ
  V4 : ℝ
def VState.Nonneg (x : VState) : Prop :=
  0 ≤ x.A ∧ 0 ≤ x.B ∧ 0 ≤ x.D4 ∧ 0 ≤ x.V0 ∧ 0 ≤ x.V2 ∧ 0 ≤ x.V4
def VState.smul (l : ℝ) (x : VState) : VState := ⟨l * x.A, l * x.B, l * x.D4, l * x.V0, l * x.V2, l * x.V4⟩
def lyap (x : VState) : ℝ :=
  x.A ^ 2 + (epsQ : ℝ) * x.B ^ 2 + (muQ : ℝ) * (x.V0 ^ 2 + (epsIQ : ℝ) * x.V2 ^ 2)
abbrev Rhs := ℝ → VState → ℝ
-- Defs.lean:153
structure Table where
  alpha1 : ℚ
  Ly1 : ℚ
  steps : List Step
  tail : Tail
  ac : AlphaEq
  twoC : ℚ
  F0 : ℚ
  nexp : ℕ
-- Table.lean:352 (namespace A15)
def table : Table where
  alpha1 := alpha1
  Ly1 := ly1sqrt ^ 2
  steps := steps
  tail := tail
  ac := AEq.ac
  twoC := AEq.twoC
  F0 := AEq.F0
  nexp := 12
-- Table.lean:101   def AEq.twoC : ℚ := 5.304e-26
-- Statement.lean:40,46,53,60
def MarchCellBound (totS : Rhs) (F0 : ℝ) (c : Cell) : Prop :=
  ∀ (a : ℝ) (x : VState), 0 ≤ a → a ≤ (c.aup : ℝ) → x.Nonneg → (c.lo : ℝ) ≤ lyap x → lyap x ≤ (c.hi : ℝ) →
    totS a x + F0 ≤ (c.U : ℝ) * lyap x
def AnchorBound (totS : Rhs) (t : Tail) : Prop :=
  ∀ (a : ℝ) (x : VState), 0 ≤ a → a ≤ (t.astar : ℝ) → x.Nonneg → (t.lo : ℝ) ≤ lyap x → lyap x ≤ (t.hi : ℝ) →
    totS a x ≤ (t.Us : ℝ) * lyap x
structure CellsCert (totS : Rhs) (T : Table) : Prop where
  march : ∀ s ∈ T.steps, MarchCellBound totS (T.F0 : ℝ) s.cell
  anchor : AnchorBound totS T.tail
def JointScaling (totS : Rhs) : Prop :=
  ∀ (l a : ℝ) (x : VState), 0 < l → l ≤ 1 → 0 ≤ a → x.Nonneg → totS (l * a) (x.smul l) ≤ l ^ 2 * totS a x
-- Statement.lean:100
structure Traj where
  Λ : ℝ → ℝ
  al : ℝ → ℝ
  x : ℝ → VState
  φ : ℝ → ℝ
-- Statement.lean:116
structure TrajHyp (T : Table) (totS : Rhs) (τ₁ σ s Cp Sp : ℝ) (tr : Traj) : Prop where
  le : τ₁ ≤ σ
  lyap_eq : ∀ τ ∈ Icc τ₁ σ, lyap (tr.x τ) = tr.Λ τ
  x_nonneg : ∀ τ ∈ Icc τ₁ σ, (tr.x τ).Nonneg
  Λ_cont : ContinuousOn tr.Λ (Icc τ₁ σ)
  al_cont : ContinuousOn tr.al (Icc τ₁ σ)
  G_int : IntervalIntegrable (fun τ => totS |tr.al τ| (tr.x τ)) volume τ₁ σ
  φ_nonneg : ∀ τ ∈ Icc τ₁ σ, 0 ≤ tr.φ τ
  φ_int : IntervalIntegrable tr.φ volume τ₁ σ
  flux_win : ∀ σ' τ : ℝ, τ₁ ≤ σ' → σ' ≤ τ → τ ≤ σ → (∫ u in σ'..τ, tr.φ u) ≤ Cp + Sp * (τ - σ')
  s_pos : 0 < s
  Sp_le : Sp ≤ s
  Cp_nonneg : 0 ≤ Cp
  Cp_le : 2 * Cp ≤ (T.twoC : ℝ)
  energy : ∀ t₀ t : ℝ, τ₁ ≤ t₀ → t₀ ≤ t → t ≤ σ →
    tr.Λ t - tr.Λ t₀ ≤ 2 * ∫ u in t₀..t, (totS |tr.al u| (tr.x u) + (T.F0 : ℝ) - s + tr.φ u)
  alpha_ode : ∀ τ ∈ Ico τ₁ σ, tr.al τ ≠ 0 → ∃ d : ℝ,
    HasDerivWithinAt (fun t => |tr.al t|) d (Ici τ) τ ∧
      d ≤ -(T.ac.lamtAbs : ℝ) * |tr.al τ| + T.ac.beta |tr.al τ| (tr.Λ τ)
  init_L : tr.Λ τ₁ ≤ (T.Ly1 : ℝ)
  init_al : |tr.al τ₁| ≤ (T.alpha1 : ℝ)
-- Statement.lean:199
def cells_B1_statement (T : Table) : Prop :=
  T.tableCheck = true → ∀ totS : Rhs, CellsCert totS T → JointScaling totS →
    ∀ (τ₁ σ s Cp Sp : ℝ) (tr : Traj), TrajHyp T totS τ₁ σ s Cp Sp tr →
      ∀ τ ∈ Icc τ₁ σ, |tr.al τ| ≤ T.abar τ₁ τ ∧ tr.Λ τ ≤ T.Lbar τ₁ τ + 2 * Cp
-- CellsB1.lean:20,135,143
theorem cells_B1 (T : Table) : cells_B1_statement T
theorem cells_B1_A15 : cells_B1_statement A15.table := cells_B1 _
theorem B1_of_cells_A15 (totS : Rhs) (hC : CellsCert totS A15.table) (hJ : JointScaling totS)
    (τ₁ σ s Cp Sp : ℝ) (tr : Traj) (h : TrajHyp A15.table totS τ₁ σ s Cp Sp tr) :
    ∀ τ ∈ Icc τ₁ σ, |tr.al τ| ≤ A15.table.abar τ₁ τ ∧ tr.Λ τ ≤ A15.table.Lbar τ₁ τ + 2 * Cp
-- TableCheck.lean:17
theorem tableCheck_A15 : A15.table.tableCheck = true := by decide +kernel
-- BSBridge.lean (open CWFlow.Hairclip.Step3)
def stateOf (N : EIS.EINorms) : VState := ⟨N.A, N.B, N.D4, N.V0, N.V2, N.V4⟩          -- :27
theorem lyap_stateOf (S : Shrinker) (hσ : S.sigmaTip ≤ 32) (w : ℝ → ℝ) :
    lyap (stateOf (EIS.normsOf S w)) = Lam S w                                          -- :34
def bsConsts (T : Table) (τ₁ : ℝ) (K : BSConsts) : BSConsts :=
  { K with alphaBar := T.abar τ₁, Lbar := T.Lbar τ₁, twoC := (T.twoC : ℝ) }            -- :44
def trajOf (S : Shrinker) (D : SlowData) (B : BSData) (φ : ℝ → ℝ) : Traj where          -- :48
  Λ := fun τ => LamOf S D (B.alpha τ) (B.uAt τ)
  al := B.alpha
  x := fun τ => stateOf (EIS.normsOf S (B.w D τ))
  φ := φ
def MemOthers (S : Shrinker) (D : SlowData) (γ : ℝ × ℝ → ℂ) (θ₀ : ℝ) (B : BSData) (K : BSConsts) (τ : ℝ) : Prop :=
  MemReg S γ θ₀ B τ ∧ MemScalar S D γ B K τ ∧ MemLate B K τ                             -- :55
def TrajObligation (S : Shrinker) (D : SlowData) (γ : ℝ × ℝ → ℂ) (θ₀ : ℝ) (B : BSData) (K : BSConsts)
    (τmod : WithTop ℝ) (T : Table) (totS : Rhs) : Prop :=
  ∀ σ : ℝ, B.τ₁ ≤ σ → (σ : WithTop ℝ) < τmod →
    (∀ τ ∈ Icc B.τ₁ σ, MemOthers S D γ θ₀ B (bsConsts T B.τ₁ K) τ) →
    ∃ (φ : ℝ → ℝ) (s Cp Sp : ℝ), TrajHyp T totS B.τ₁ σ s Cp Sp (trajOf S D B φ)        -- :62
theorem firstTouch_of_cells {S : Shrinker} {D : SlowData} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ} {B : BSData} {K : BSConsts}
    {τmod : WithTop ℝ} {T : Table} {totS : Rhs} (hB1 : cells_B1_statement T) (hT : T.tableCheck = true)
    (hC : CellsCert totS T) (hJ : JointScaling totS) (hO : TrajObligation S D γ θ₀ B K τmod T totS)
    (σ : ℝ) (hσ : (σ : WithTop ℝ) < τmod)
    (hoth : ∀ τ ∈ Icc B.τ₁ σ, MemOthers S D γ θ₀ B (bsConsts T B.τ₁ K) τ) :
    ∀ τ ∈ Icc B.τ₁ σ, MemNoGap S D B (bsConsts T B.τ₁ K) τ                              -- :71
theorem alpha_ode_of_modulation {α : ℝ → ℝ} {lamt βv bnd lamtAbs τ : ℝ} (hlink : lamt ≤ -lamtAbs)
    (hd : HasDerivWithinAt α (lamt * α τ + βv) (Ici τ) τ) (h0 : α τ ≠ 0) (hb : |βv| ≤ bnd) :
    ∃ d : ℝ, HasDerivWithinAt (fun t => |α t|) d (Ici τ) τ ∧ d ≤ -lamtAbs * |α τ| + bnd   -- :95
theorem handoff_fits :
    handoffAlpha ≤ A15.table.alpha1 ∧ handoffSqrtL ^ 2 ≤ A15.table.Ly1 ∧
      handoffAlpha ≤ A125.table.alpha1 ∧ handoffSqrtL ^ 2 ≤ A125.table.Ly1              -- :122
```
`TotS.lean` / `TotSMono.lean` (namespace `CWFlow.Hairclip.Cells`; `open CWFlow.Hairclip.EIS CWFlow.Hairclip.E02S`):
```lean
-- TotS.lean:629
def totS : Rhs := fun al x =>
  let N := normsOfVState x
  totSOf al N (supsV eiC N) (ssetSup e02C eiC N)
-- TotS.lean:2221
theorem totS_jointScaling : JointScaling totS
-- TotSMono.lean:? (theorem TotSMono)
theorem TotSMono {al1 al2 : ℝ} {x : VState} (h0 : 0 ≤ al1) (h12 : al1 ≤ al2) (hx : x.Nonneg) :
    totS al1 x ≤ totS al2 x
-- TotSMono.lean:888
theorem totSOf_normsOf_le_totS (S : Step3.Shrinker) (D : Step3.SlowData) (B : Finset ℝ) (w : ℝ → ℝ)
    (hW : NumEIW S eiC) (hreg : EIReg D B w) (hlo : -2.25 ≤ S.sigmaTip) (hhi : S.sigmaTip ≤ -2.249)
    {al : ℝ} (hal : 0 ≤ al) :
    totSOf al (normsOf S w) (supsV eiC (normsOf S w)) (ssetSup e02C eiC (normsOf S w))
      ≤ totS al (stateOf (normsOf S w))
-- TotSMono.lean:973
theorem pairings_le_totS (S : Step3.Shrinker) (D : Step3.SlowData) (B Bf : Finset ℝ)
    (α a b β : ℝ) (w : ℝ → ℝ)
    (hW : NumEIW S eiC) (hT : NumEIT S D B eiC) (hN02 : E02Num S D e02C)
    (hSpec : NumSpectral S D e02C) (hM : ModM.ModHairNum2 S D B Bf)
    (hlo : -2.25 ≤ S.sigmaTip) (hhi : S.sigmaTip ≤ -2.249)
    (hreg : EIReg D B w) (htip : E02Tip w) (hcons : Constraints S D w)
    (hmodEq : ModEq S D α a b β w)
    (hmodB : ModBounds eiC α a b β (normsOf S w) (supsV eiC (normsOf S w)))
    (hBox : EIBox S α w) (hBe : BeBox eiC w)
    (h0 : E0Box α w) (h8 : H8Box α w) (h2 : E2Box α w) (hJ : JetBox16 w) :
    pairE0 S D α a b β w + Step3.epsE * pairE2 S D α a b β w
        + Step3.muL * (pair0 S D α a b β w + Step3.epsI * pair2 S D α a b β w)
      ≤ totS |α| (stateOf (normsOf S w))
          + Step3.muL * (K0OR S D α a b w + Step3.epsI * K2OR S D α a b w)
```
(`pairings_le_totS_of_bounds` at TotSMono.lean:~915 is the same with the four pairing bounds as hypotheses.)

### C.4 E02_hair_block2 (ModM/E02Block2.lean; `namespace CWFlow.Hairclip.ModM`; `open CWFlow.Hairclip.Step3 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS CWFlow.Hairclip.E02S`)
```lean
structure ModHairNum2 (S : Shrinker) (D : SlowData) (B Bf : Finset ℝ) extends ModHairNum S D B Bf : Prop where
  ff : NumModFF S D modC
def E02_hair_block2_statement : Prop :=
  ∀ (S : Shrinker) (D : SlowData) (B Bf : Finset ℝ) (α a b β : ℝ) (w : ℝ → ℝ) (P : EISup) (R : E02Sup),
    E02Common S D B eiC e02C α a b β w P R → NumEIW S eiC → E02Num S D e02C → E0Box α w → H8Box α w →
    E2Box α w → JetBox16 w → ModHairNum2 S D B Bf →
      pairE0 S D α a b β w
          ≤ -neg0 e02C (normsOf S w) + R0p e02C eiC |α| (normsOf S w) P R + forcE0 e02C eiC |α| (normsOf S w) ∧
        pairE2 S D α a b β w
          ≤ -neg2 (normsOf S w) + R2p e02C eiC |α| (normsOf S w) P R + forcE2 e02C eiC |α| (normsOf S w)
theorem E02_hair_block2 : E02_hair_block2_statement
```

### C.5 Flux2 (Flux2/Flux2.lean; `namespace CWFlow.Hairclip.Flux2`; `open CWFlow.Hairclip.Step3 CWFlow.Hairclip.EIS CWFlow.Hairclip.U1P CWFlow.Hairclip.Cells`)
```lean
-- :32
structure Flux2Standing (S : Shrinker) (D : Step3.SlowData) (τ₁ τ' : ℝ)
    (α a b : ℝ → ℝ) (w : ℝ → ℝ → ℝ) : Prop where
  hle : τ₁ ≤ τ'
  box : ∀ τ ∈ Icc τ₁ τ', EIS.EIBox S (α τ) (w τ)
  ab : ∀ τ ∈ Icc τ₁ τ', |a τ| ≤ 1e-6 ∧ |b τ| ≤ 1e-6
  n_cont : ∀ l ≤ 4, ContinuousOn (fun τ => U1P.NOR (w τ) l) (Icc τ₁ τ')
  s2_cont : ContinuousOn (fun τ => U1P.s2OR (w τ)) (Icc τ₁ τ')
-- :41
structure NumFlux2 (S : Shrinker) (D : Step3.SlowData) (FC : Flux2Consts) : Prop where
  k0_le : ∀ {τ₁ τ' : ℝ} {α a b : ℝ → ℝ} {w : ℝ → ℝ → ℝ},
    Flux2Standing S D τ₁ τ' α a b w →
    ∀ τ ∈ Icc τ₁ τ', EIS.K0OR S D (α τ) (a τ) (b τ) (w τ) ≤ FC.K0bar
  k2_le : ∀ {τ₁ τ' : ℝ} {α a b : ℝ → ℝ} {w : ℝ → ℝ → ℝ},
    Flux2Standing S D τ₁ τ' α a b w →
    ∀ τ ∈ Icc τ₁ τ', |EIS.K2OR S D (α τ) (a τ) (b τ) (w τ)| ≤
      (FC.Dpt + (U1P.NOR (w τ) 4 + FC.a3 * U1P.NOR (w τ) 3)) *
        (FC.Xpt + (FC.x3 * U1P.NOR (w τ) 3 + FC.d110 * FC.N2bar * U1P.s2OR (w τ)))
  win_N3 : ∀ {τ₁ τ' : ℝ} {α a b : ℝ → ℝ} {w : ℝ → ℝ → ℝ},
    Flux2Standing S D τ₁ τ' α a b w →
    ∀ σ τ : ℝ, τ₁ ≤ σ → σ ≤ τ → τ ≤ τ' →
      ∫ u in σ..τ, U1P.NOR (w u) 3 ^ 2 ≤ FC.n3c + FC.n3s * (τ - σ)
  win_N4 : ∀ {τ₁ τ' : ℝ} {α a b : ℝ → ℝ} {w : ℝ → ℝ → ℝ},
    Flux2Standing S D τ₁ τ' α a b w →
    ∀ σ τ : ℝ, τ₁ ≤ σ → σ ≤ τ → τ ≤ τ' →
      ∫ u in σ..τ, U1P.NOR (w u) 4 ^ 2 ≤ FC.n4c + FC.n4s * (τ - σ)
  win_s2 : ∀ {τ₁ τ' : ℝ} {α a b : ℝ → ℝ} {w : ℝ → ℝ → ℝ},
    Flux2Standing S D τ₁ τ' α a b w →
    ∀ σ τ : ℝ, τ₁ ≤ σ → σ ≤ τ → τ ≤ τ' →
      ∫ u in σ..τ, U1P.s2OR (w u) ^ 2 ≤ FC.sig2c + FC.sig2s * (τ - σ)
-- :64  def Flux2Arith (FC : Flux2Consts) : Prop := … (closed arithmetic; see file)
-- :80
theorem flux2Arith_hair : Flux2Arith flux2Consts_hair
-- :101
theorem flux2Standing_of_U1c {S : Shrinker} {D : Step3.SlowData} {τ₁ τ' : ℝ}
    {α a b : ℝ → ℝ} {uC : ℝ × ℝ → ℝ} (hle : τ₁ ≤ τ')
    (hc : U1P.U1cConcl D α τ₁ τ' uC)
    (hbox : ∀ τ ∈ Icc τ₁ τ', EIS.EIBox S (α τ) (U1P.wSl D α uC τ))
    (hab : ∀ τ ∈ Icc τ₁ τ', |a τ| ≤ 1e-6 ∧ |b τ| ≤ 1e-6) :
    Flux2Standing S D τ₁ τ' α a b (U1P.wSl D α uC)
-- :234
theorem flux2_I3p_holds {S : Shrinker} {D : Step3.SlowData} {FC : Flux2Consts}
    {τ₁ τ' : ℝ} {α a b : ℝ → ℝ} {w : ℝ → ℝ → ℝ}
    (hN : NumFlux2 S D FC) (hA : Flux2Arith FC) (hs : Flux2Standing S D τ₁ τ' α a b w) :
    EIS.I3p EIS.eiC (Icc τ₁ τ')
      (fun τ => EIS.K0OR S D (α τ) (a τ) (b τ) (w τ))
      (fun τ => EIS.K2OR S D (α τ) (a τ) (b τ) (w τ))
      (fun τ => muL * epsI * U1P.phi2 FC.toPhi2C (w τ))
      FC.s FC.Cp FC.Sp
-- :274
theorem trajHyp_flux_fields {S : Shrinker} {D : Step3.SlowData} {FC : Flux2Consts}
    {τ₁ τ' : ℝ} {α a b : ℝ → ℝ} {w : ℝ → ℝ → ℝ}
    (hN : NumFlux2 S D FC) (hA : Flux2Arith FC) (hs : Flux2Standing S D τ₁ τ' α a b w) :
    let φ : ℝ → ℝ := fun τ => muL * epsI * U1P.phi2 FC.toPhi2C (w τ)
    (∀ τ ∈ Icc τ₁ τ', 0 ≤ φ τ) ∧
    IntervalIntegrable φ volume τ₁ τ' ∧
    (∀ σ τ : ℝ, τ₁ ≤ σ → σ ≤ τ → τ ≤ τ' → (∫ u in σ..τ, φ u) ≤ FC.Cp + FC.Sp * (τ - σ)) ∧
    0 < FC.s ∧
    FC.Sp ≤ FC.s ∧
    0 ≤ FC.Cp ∧
    2 * FC.Cp ≤ (Cells.AEq.twoC : ℝ)
```
`Cp_le` match: `TrajHyp.Cp_le` wants `(A15.table.twoC : ℝ)`; `A15.table.twoC := AEq.twoC` so defeq by unfolding `A15.table` (INFERRED; may need `show`/`rfl`).

### C.6 SA / Theorem A (namespace `CWFlow.Hairclip.Step3.SA.D1`; `open TR Conv`)
```lean
-- CoreChartProof.lean:158
theorem SA_theorem_holdsT (hN : NumD1.NumD1) (hN2 : NumD1L2.NumD1L2) : SA_theorem_statementT SAlit
-- CoreChartProof.lean:163
theorem SA_F1_holds (K : SAConsts) : SA_F1_statement K
-- RampBoxProof.lean:150 (Sonnet/; not yet built per handoff)
theorem SA_rampBoxT_holds : SA_rampBoxT_statement
-- TheoremT.lean:50,63
def CoreChartC (c : ℝ) (D : SlowData) (B : BSData) (τ : ℝ) : Prop :=
  ∃ W : ChartW, ∀ σ ∈ Icc (28 : ℝ) 60,
    |W.Y σ - σ| ≤ eC ∧ (σ + c < XS → ChartIdC c (B.vA τ) (B.w D τ) (dProfC D (B.alpha τ) c) W σ) ∧
      |W.χ 0 σ| ≤ chiC0 ∧ |W.χ 1 σ| ≤ chiC1
def CoreChartT (S : Shrinker) (D : SlowData) (B : BSData) (τ : ℝ) : Prop := CoreChartC (-S.sigmaTip) D B τ
-- TheoremT.lean:73
def SA_rampBoxT_statement : Prop :=
  ∀ (S : Shrinker) (D : SlowData) (B : BSData) (τ : ℝ),
    ContDiffOn ℝ 2 (fun s => B.f τ (Real.exp s)) (Icc (Real.log 14) (Real.log 700)) →
    700 ≤ B.Ymax τ → |B.alpha τ| ≤ alpha1 → DProfFactsC (-S.sigmaTip) D → RampChartC (-S.sigmaTip) D B τ →
    (∀ x ∈ Icc (14 - ws19 + -S.sigmaTip) (28 + ws19 + -S.sigmaTip),
      |deriv (B.w D τ) x| ≤ sI1 ∧ |iteratedDeriv 2 (B.w D τ) x| ≤ M1ver / 28) →
    ∀ y ∈ Icc (14 : ℝ) 28, BoxAtStrict B (1 / 20) (52 / 100) (1 / 50) (52 / 100) τ y
-- TheoremT.lean:88
def SA_theorem_statementT (K : SAConsts) : Prop :=
  ∀ (S : Shrinker) (D : SlowData) (B : BSData) (τ' : ℝ) (N2 : Fin 3 → ℝ), SAHypT S D B τ' N2 →
    (∀ j : Fin 3, shellE (B.vA B.τ₁) j 14 60 ≤ H2thr j) →
    (∀ j : Fin 3, shellE (B.vA B.τ₁) j 60 700 ≤ H2fthr j) →
    (∀ j : Fin 3, ∀ τ ∈ Icc B.τ₁ τ', EA B j τ ≤ K.EhVec N2 HOdat j) ∧
    (∀ k : Fin 3, IntervalIntegrable (XA B k) volume B.τ₁ τ' ∧
      ∀ τa T : ℝ, Window B.τ₁ τ' τa T →
        (∫ τ in τa..τa + T, XA B k τ) ≤ K.C0of N2 HOdat k + K.C1of N2 HOdat k * T) ∧
    (∀ τ ∈ Icc B.τ₁ τ', ∀ y ∈ Icc (28 : ℝ) 60,
      |B.vA τ y| ≤ S0core (K.EhVec N2 HOdat) ∧ |sDer 1 (B.vA τ) (Real.log y)| ≤ S1core (K.EhVec N2 HOdat)) ∧
    (∀ τ ∈ Icc B.τ₁ τ', CoreChartT S D B τ → ∀ x ∈ Icc (34.25 : ℝ) 60,
      (x + S.sigmaTip) * |wD2 (B.w D τ) x| ≤ S1core (K.EhVec N2 HOdat) + dCore 1 + chiC1)
```
`SAHypT`, `SA_F1_statement`, `SAConsts` are in §E. (`SA_theorem_statementT` needs `SAHypT` = 28 lines of state hypotheses on `[τ₁, τ']`.)

### C.7 LemmaU (LemmaU/Closure.lean; `namespace CWFlow.Hairclip.LemmaU`; `open CWFlow.Curve CWFlow.Hairclip Step3`)
```lean
-- :34
def Bfine : ℕ → ℝ
  | 0 => 4.8722e-6
  | 1 => 2.6267e-4
  | _ => 0.025848
-- :112
structure LemmaUHyp (S : Shrinker) (D : U1.SlowData5) (I : Set ℝ) (γ : ℝ × ℝ → ℂ) (θ₀ : ℝ)
    (B : BSData) (K : BSConsts) (τ' : ℝ) : Prop where
  lam1_pos : 0 < B.lam1
  lam_pos : ∀ τ ∈ Icc B.τ₁ τ', 0 < B.lam τ
  alpha1_le : |B.alpha B.τ₁| ≤ 1.5e-4
  mem_I : ∀ τ ∈ Icc B.τ₁ τ', (B.P τ).t ∈ I
  energy_crude :
    P3.P3_corA_statement →
    ∀ τ ∈ Icc B.τ₁ τ', ∀ ρ : ℝ, Launched B.lam1 B.lam B.τ₁ τ ρ → ∀ j < 3,
      energyU B.lam1 (B.lam τ) ρ (B.v τ) j ≤ 2 * K.Bh j
  v_bounds_zoneI_II :
    ∀ τ ∈ Icc B.τ₁ τ', ∀ y : ℝ, 56 ≤ y → B.lam τ * y < rChi * B.lam1 →
      |B.v τ y| ≤ 0.09 ∧ |y * deriv (B.v τ) y| ≤ 0.45
  energy_fine :
    ∀ τ ∈ Icc B.τ₁ τ', ∀ ρ ∈ Icc (150 * B.lam1) (168.67 * B.lam1), ∀ j < 3,
      energyU B.lam1 (B.lam τ) ρ (B.v τ) j ≤ Bfine j
-- :241
theorem lemmaU_closure
    {S : Shrinker} {D : U1.SlowData5} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ}
    {B : BSData} {K : BSConsts} {τ' : ℝ}
    (hγ : Curve.IsCDF I γ) (hτ_le : B.τ₁ ≤ τ')
    (hN1 : SA.D1.NumD1.NumD1) (hN2 : SA.D1.NumD1L2.NumD1L2)
    (hBS_prior : ∀ τ ∈ Icc B.τ₁ τ',
      MemReg S γ θ₀ B τ ∧ MemB1c S D.toSlowData B τ ∧ MemF1 B K τ ∧ MemF2 B τ ∧ MemB2 D.toSlowData B K τ)
    (hP3 : P3.P3_corA_statement)
    (hU1dV : U1P.U1dV_statement)
    (hLU : LemmaUHyp S D I γ θ₀ B K τ') :
    (∀ τ ∈ Icc B.τ₁ τ', MemB3Ua B K τ ∧ MemB3Ubc B τ) ∧ UFine B Bfine τ'
-- :311
structure LemmaWStep2Hyp (S : Shrinker) (I : Set ℝ) (γ : ℝ × ℝ → ℂ) (θ₀ : ℝ) (B : BSData) (τ' : ℝ) : Prop where
  ray_to_cyl :
    Curve.IsCDF I γ → Icc B.t1 ((B.P τ').t) ⊆ I → 0 < B.lam1 →
    (∀ τ ∈ Icc B.τ₁ τ', MemG S γ θ₀ B τ) →
    UFine B Bfine τ' →
    H6.UFineStrip γ B.t1 B.lam1 B.ϑ₁ ((B.P τ').t)
      (H6.stripSet S.rayY (B.P B.τ₁).xi B.lam1) 0.1015028 0.0476842 0.0541452
-- :332
theorem ufineStrip_of_ufine
    {S : Shrinker} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ} {B : BSData} {τ' : ℝ}
    (hγ : Curve.IsCDF I γ) (hI : Icc B.t1 ((B.P τ').t) ⊆ I)
    (hlam1 : 0 < B.lam1) (hG : ∀ τ ∈ Icc B.τ₁ τ', MemG S γ θ₀ B τ)
    (hU : UFine B Bfine τ') (hW : LemmaWStep2Hyp S I γ θ₀ B τ') :
    H6.UFineStrip γ B.t1 B.lam1 B.ϑ₁ ((B.P τ').t)
      (H6.stripSet S.rayY (B.P B.τ₁).xi B.lam1) 0.10151 0.047685 0.054146
```
VERIFIED from the proof body (Closure.lean:252–260): `have _ := SA.D1.SA_theorem_holdsT hN1 hN2` and `have _ := hU1dV` are discarded;
`MemB3Ua` is literally `hLU.energy_crude hP3 τ hτ`, `UFine` is literally `hLU.energy_fine`. Only `MemB3Ubc` is genuinely derived
(from `hLU.v_bounds_zoneI_II` + `U₁` bounds + IFT differentiability). Likewise `ufineStrip_of_ufine` is `hW.ray_to_cyl …` + monotonicity.

### C.8 Zone3 (Zone3/Assemble.lean; `namespace CWFlow.Hairclip.Zone3`; `open CWFlow.Curve CWFlow.Hairclip Step3 H6 LemmaU M1`; `open Gauge (Cyl GraphArc graphFn)`; `open LemmaO (dx HypA)`; `open scoped … ENNReal NNReal ComplexConjugate`)
```lean
-- :42
theorem horizon_of_frameLaw {B : BSData} {τ' abar : ℝ} (hτ : B.τ₁ ≤ τ')
    (hlam : ∀ τ ∈ Icc B.τ₁ τ', 0 < B.lam τ)
    (hFL : ∀ τ ∈ Icc B.τ₁ τ', FrameLaw B τ)
    (ha : ∀ τ ∈ Icc B.τ₁ τ', |B.a τ| ≤ abar)
    (habar : abar ≤ 2.14039e-7) :
    B.t1 ≤ (B.P τ').t ∧ H6.Horizon B.lam1 abar B.t1 ((B.P τ').t)
-- :83
theorem ymax_ge_700_of_modLaw_BS {B : BSData} {Dm : ℝ≥0∞} (hDm : 0 < Dm)
    (hlam : ∀ τ ∈ modDom B.τ₁ Dm, 0 < B.lam τ)
    (hFL : ∀ τ ∈ modDom B.τ₁ Dm, FrameLaw B τ)
    (hF2 : ∀ τ ∈ modDom B.τ₁ Dm, MemF2 B τ)
    {τ : ℝ} (hτ : τ ∈ modDom B.τ₁ Dm) :
    700 ≤ B.Ymax τ
-- :100
theorem anchor_le_65 {S : Shrinker} (hN : Hairclip.Num.TipS S) {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ}
    {B : BSData} {τ : ℝ} (hY : yG0 ≤ B.Ymax τ)
    (hGS : MemGS S γ θ₀ B τ) (hG : MemG S γ θ₀ B τ)
    (hGS2 : GSWith S ((B.P τ).curve γ) θ₀ XS 5.40e-4 0.0410) :
    |B.h (τ, yG0)| ≤ 65
-- :174
def OverlapCompat (γ : ℝ × ℝ → ℂ) (c m : Cyl) (t₁ t : ℝ) (umc upc umm upm : ℝ → ℝ) : Prop :=
  0 < (c.e * conj m.e).re ∧
    |(c.e * conj m.e).im| ≤ 0.16 ∧
    |(c.e * conj m.e).im| < 4 * (c.e * conj m.e).re ∧
    (∀ s ∈ Icc t₁ t, max (umc s) (umm s) ≤ min (upc s) (upm s)) ∧
    (∀ s ∈ Icc t₁ t, ∀ u ∈ Icc (umc s) (upc s),
      |m.xi (γ (s, u))| ≤ m.X * m.L → u ∈ Icc (umm s) (upm s))
-- :185  structure OverlapWitness (γ) (t₁ lam1 : ℝ) (ϑ₁ : ℝ → ℝ) (θend t : ℝ) (c : Cyl) (umc upc : ℝ → ℝ)  -- Type-valued; fields
--        Fm hFm θm hθm_mem m hm_mem am bm hArc_m hDm umm upm hJm hθm_in u₀ hu₀c hu₀m hmxi (verbatim in file :185–204)
-- :211  structure Zone3GeomHyp (I : Set ℝ) (γ : ℝ × ℝ → ℂ) (t₁ lam1 abar : ℝ) (ϑ₁ : ℝ → ℝ) (θend t : ℝ) (strip : Set ℂ) : Prop
--        fields cone_transfer, far_transfer (each a ∀-statement: given H5, MemberDev bounds, UFineStrip, member cylinder,
--        GraphArc, HypA ⇒ ∃ OverlapWitness, OverlapCompat → the drift-corrected cylinder derivative bounds). Verbatim: file :211–252.
-- :298
theorem h6GeomDrift_holds {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {t₁ lam1 abar : ℝ} {ϑ₁ : ℝ → ℝ}
    {θend t : ℝ} {strip : Set ℂ}
    (hγ : Curve.IsCDF I γ) (hsub : Icc t₁ t ⊆ I) (htt : t₁ ≤ t) (hH : H6.Horizon lam1 abar t₁ t)
    (hZ : Zone3GeomHyp I γ t₁ lam1 abar ϑ₁ θend t strip) :
    H6.H6GeomDrift γ t₁ lam1 ϑ₁ θend t strip
-- :356
theorem memB4_closure_of_bs {S : Shrinker} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ}
    {B : BSData} {τ' abar : ℝ}
    (hγ : Curve.IsCDF I γ) (hτ : B.τ₁ ≤ τ') (hI : Icc B.t1 ((B.P τ').t) ⊆ I)
    (h5 : H5 γ B.t1 B.lam1 B.ϑ₁ B.θend)
    (hlam : ∀ τ ∈ Icc B.τ₁ τ', 0 < B.lam τ)
    (hFL : ∀ τ ∈ Icc B.τ₁ τ', FrameLaw B τ)
    (ha : ∀ τ ∈ Icc B.τ₁ τ', |B.a τ| ≤ abar)
    (habar : abar ≤ 2.14039e-7)
    (hG : ∀ τ ∈ Icc B.τ₁ τ', MemG S γ θ₀ B τ)
    (hB4 : ∀ τ ∈ Icc B.τ₁ τ', MemB4 γ B τ)
    (hU : UFine B Bfine τ')
    (hW : LemmaWStep2Hyp S I γ θ₀ B τ')
    (hGeom : Zone3GeomHyp I γ B.t1 B.lam1 abar B.ϑ₁ B.θend ((B.P τ').t)
      (H6.stripSet S.rayY (B.P B.τ₁).xi B.lam1)) :
    H6.OBounds coneFam γ B.t1 B.lam1 (coneCentres B.ϑ₁) ((B.P τ').t) 0.1016 0.0708 0.0719 ∧
      H6.OBounds farFam γ B.t1 B.lam1 (farCentres B.ϑ₁ B.θend) ((B.P τ').t) 0.0876 0.1316 0.1616 ∧
      ((0.1016 : ℝ) * 2.46 ≤ 1 / 4 ∧ (0.0708 : ℝ) * 2.54 ≤ coneFam.K ∧ (0.0719 : ℝ) * 2.50 ≤ coneFam.K ∧
        (0.0876 : ℝ) * 2.85 ≤ 1 / 4 ∧ (0.1316 : ℝ) * 2.27 ≤ farFam.K ∧ (0.1616 : ℝ) * 1.85 ≤ farFam.K) ∧
      MemB4 γ B τ'
-- :385  memB4_closure_of_bs_nodrift — same with Zone3GeomNoDriftHyp and (0.1016, 0.0707, 0.0718)/(0.0876, 0.1313, 0.1614)
-- :419
structure Zone3M1Hyp (S : Shrinker) (γ : ℝ × ℝ → ℂ) (θ₀ : ℝ) (B : BSData) (Dm : ℝ≥0∞)
    (Etip Crest Cray Kfar L₁ : ℝ) : Prop where
  gs2 : ∀ τ ∈ modDom B.τ₁ Dm, GSWith S ((B.P τ).curve γ) θ₀ XS 5.40e-4 0.0410
  far_cover : ∀ τ ∈ modDom B.τ₁ Dm, ∀ θ : ℝ, 130 ≤ ‖(B.P τ).curve γ θ‖ →
    (∃ y ∈ Icc yG0 (B.Ymax τ),
      (B.P τ).curve γ θ = S.rayPt y (B.h (τ, y)) ∧ |curv ((B.P τ).curve γ) θ| ≤ Cray / y) ∨
    |curv (fun θ' => γ ((B.P τ).t, θ')) θ| ≤ Kfar
  energy : ∀ τ ∈ modDom B.τ₁ Dm,
    EnergyRegions (fun θ => γ ((B.P τ).t, θ)) (B.lam τ) Etip Crest Kfar L₁
-- :431
theorem buildM1Inputs_of_BS {S : Shrinker} {D : SlowData} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ}
    {B : BSData} {K : BSConsts} {Dm : ℝ≥0∞} {Etip Crest Cray Kfar L₁ : ℝ}
    (hN : Hairclip.Num.TipS S)
    (hDm : 0 < Dm)
    (hlam : ∀ τ ∈ modDom B.τ₁ Dm, 0 < B.lam τ)
    (hFL : ∀ τ ∈ modDom B.τ₁ Dm, FrameLaw B τ)
    (hBS : ∀ τ ∈ modDom B.τ₁ Dm, Mem S D γ θ₀ B K τ)
    (hZ : Zone3M1Hyp S γ θ₀ B Dm Etip Crest Cray Kfar L₁) :
    M1Inputs S γ θ₀ B Dm Etip Crest Cray Kfar L₁
-- :462
theorem m1Inputs_of_BS {S : Shrinker} {D : SlowData} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ}
    {B : BSData} {K : BSConsts} {Dm Tmax : ℝ≥0∞} {Etip Crest Cray Kfar L₁ : ℝ}
    (hN : Hairclip.Num.TipS S) (hγ : MaxCDF Tmax γ)
    (hDm : 0 < Dm)
    (hlam : ∀ τ ∈ modDom B.τ₁ Dm, 0 < B.lam τ)
    (hFL : ∀ τ ∈ modDom B.τ₁ Dm, FrameLaw B τ)
    (hBS : ∀ τ ∈ modDom B.τ₁ Dm, Mem S D γ θ₀ B K τ)
    (hZ : Zone3M1Hyp S γ θ₀ B Dm Etip Crest Cray Kfar L₁)
    (hin : ∀ τ ∈ modDom B.τ₁ Dm, ENNReal.ofReal (tOf B τ) < Tmax)
    (hP2c : P2cEnd B.τ₁ Dm (tOf B) Tmax) (ht1 : 0 < B.t1) (hl1 : B.lam1 ≤ 6.75e-5)
    (hE : 0 ≤ Etip) (hCr : 0 ≤ Crest) (hC : 0 ≤ Cray) (hK : 0 ≤ Kfar) :
    <same conclusion as M1.endgame_of_BS, §D>
```
(`m1Inputs_of_BS` = `endgame_of_BS … (buildM1Inputs_of_BS …)`; it is the closest thing to a final assembly in the tree.)

### C.9 H6/EndFace headline theorems (H6/EndFace.lean; `namespace CWFlow.Hairclip.H6`; `open Set Real MeasureTheory CWFlow.Curve CWFlow.Hairclip.Chart`; `open Gauge (Cyl GraphArc graphFn xiOf)`; `open LemmaO (dx HypA HypI Params coneP farP S11 B0 rr)`; `open Step3`)
```lean
-- :273
theorem endFaces_disjoint_of_common_pt {c m : Cyl} {p0 : ℂ} {H H0 Rm S : ℝ}
    (hcxi : |c.xi p0| ≤ c.X * c.L) (hceta : |c.eta p0| ≤ H0) (hmxi : |m.xi p0| ≤ Rm)
    (hcos : 0 ≤ (c.e * (starRingEnd ℂ) m.e).re) (hsin : |(c.e * (starRingEnd ℂ) m.e).im| ≤ S)
    (_hS0 : 0 ≤ S) (hgap : (H + H0) * S < m.X * m.L - Rm) :
    ∀ z : ℂ, |c.eta z| ≤ H →
      ¬ (c.xi z = c.X * c.L ∧ m.xi z = -(m.X * m.L)) ∧
        ¬ (m.xi z = m.X * m.L ∧ c.xi z = -(c.X * c.L))
-- :610
theorem meet_and_mem_of_handoff_overlap {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {c m : Cyl}
    {t₁ lam1 abar θc θm ac bc am bm t u₀ : ℝ} {umc upc umm upm : ℝ → ℝ} {Fc Fm : OFamily}
    (hFc : Fc = coneFam ∨ Fc = farFam) (hFm : Fm = coneFam ∨ Fm = farFam)
    (hγ : IsCDF I γ) (hsub : Icc t₁ t ⊆ I) (htt : t₁ ≤ t) (hH : Horizon lam1 abar t₁ t)
    (hc_mem : IsMemberCyl (fun θ => γ (t₁, θ)) θc (Fc.Lrel * lam1) Fc.X c)
    (hm_mem : IsMemberCyl (fun θ => γ (t₁, θ)) θm (Fm.Lrel * lam1) Fm.X m)
    (hArc_c : ArcAt γ c t₁ θc ac bc) (hDc : OData Fc γ c t₁ ac bc)
    (hArc_m : ArcAt γ m t₁ θm am bm) (hDm : OData Fm γ m t₁ am bm)
    (hJc : GraphArc γ c t₁ t umc upc) (hθc : θc ∈ Icc (umc t₁) (upc t₁))
    (hJm : GraphArc γ m t₁ t umm upm) (hθm : θm ∈ Icc (umm t₁) (upm t₁))
    (hAc : HypA c.X ((t - t₁) / c.L ^ 4) Fc.K Fc.K (graphFn γ c t₁ umc upc))
    (hu₀c : u₀ ∈ Icc (umc t₁) (upc t₁)) (hu₀m : u₀ ∈ Icc (umm t₁) (upm t₁))
    (hmxi : |m.xi (γ (t₁, u₀))| ≤ 3 / 2 * m.L) :
    0 < (c.e * (starRingEnd ℂ) m.e).re ∧
      |(c.e * (starRingEnd ℂ) m.e).im| ≤ 0.16 ∧
      |(c.e * (starRingEnd ℂ) m.e).im| < 4 * (c.e * (starRingEnd ℂ) m.e).re ∧
      (∀ s ∈ Icc t₁ t, max (umc s) (umm s) ≤ min (upc s) (upm s)) ∧
      (∀ s ∈ Icc t₁ t, ∀ u ∈ Icc (umc s) (upc s),
        |m.xi (γ (s, u))| ≤ m.X * m.L → u ∈ Icc (umm s) (upm s))
-- :786
theorem h6_strict_drift :
    (0.1016 : ℝ) * 2.46 ≤ 1 / 4 ∧ (0.0708 : ℝ) * 2.54 ≤ coneFam.K ∧ (0.0719 : ℝ) * 2.50 ≤ coneFam.K ∧
      (0.0876 : ℝ) * 2.85 ≤ 1 / 4 ∧ (0.1316 : ℝ) * 2.27 ≤ farFam.K ∧ (0.1616 : ℝ) * 1.85 ≤ farFam.K
```

---------------------------------------------------------------------------------------------------------------------
## D. Endgame and what `hairclip_blowup` can conclude

### D.1 M1FrameLaw (Hairclip/M1FrameLaw.lean; `namespace CWFlow.Hairclip.M1`; `open CWFlow.Curve`; `open scoped Topology ENNReal NNReal`)
```lean
-- :44
def modDom (τ₁ : ℝ) (Dm : ℝ≥0∞) : Set ℝ := {τ | τ₁ ≤ τ ∧ ENNReal.ofReal (τ - τ₁) < Dm}
-- :50
theorem self_mem_modDom {τ₁ : ℝ} {Dm : ℝ≥0∞} (h : 0 < Dm) : τ₁ ∈ modDom τ₁ Dm
-- section phys: variable (τ₁ : ℝ) (Dm : ℝ≥0∞) (t lam xi : ℝ → ℝ)
def tauOf (s : ℝ) : ℝ := invFunOn t (modDom τ₁ Dm) s                 -- :246
def lamP (s : ℝ) : ℝ := lam (tauOf τ₁ Dm t s)                         -- :249
def pP (s : ℝ) : ℂ := (xi (tauOf τ₁ Dm t s) : ℂ)                      -- :252
def physEnd : ℝ≥0∞ := ⨆ τ ∈ modDom τ₁ Dm, ENNReal.ofReal (t τ)        -- :255
def P2cEnd (Tmax : ℝ≥0∞) : Prop := Dm ≠ ⊤ → physEnd τ₁ Dm t = Tmax    -- :260
-- :95  structure ModLaw (τ₁ : ℝ) (Dm : ℝ≥0∞) (t lam xi a b : ℝ → ℝ) (abar bbar : ℝ) : Prop  (fields Dm_pos lam_pos t_deriv lam_deriv xi_deriv a_le b_le; derivatives are HasDerivWithinAt on modDom — VERIFIED from modLaw_of_BS)
```
### D.2 M1Assemble (Hairclip/M1Assemble.lean; `namespace CWFlow.Hairclip.M1`; `open CWFlow.Curve CWFlow.Hairclip.Step3`; `open scoped Topology Real ContDiff ENNReal NNReal`)
```lean
-- :36
def hairclipConsts (Cray Kfar : ℝ) : EndgameConstsL where
  abar := 1e-6
  Cp := 1e-6 / (1 / 4 - 1e-6)
  Θ := 6.782
  ℓ := 20.53
  ρtip := 13.2
  R := 130
  Cfar := 3 * Cray
  Kfar := Kfar
-- :47,49
def tOf (B : BSData) (τ : ℝ) : ℝ := (B.P τ).t
def xiOf (B : BSData) (τ : ℝ) : ℝ := (B.P τ).xi
-- :52
theorem modLaw_of_BS {B : BSData} {Dm : ℝ≥0∞} (hDm : 0 < Dm) (hpos : ∀ τ ∈ modDom B.τ₁ Dm, 0 < B.lam τ)
    (hFL : ∀ τ ∈ modDom B.τ₁ Dm, Step3.FrameLaw B τ) (hF2 : ∀ τ ∈ modDom B.τ₁ Dm, MemF2 B τ) :
    ModLaw B.τ₁ Dm (tOf B) B.lam (xiOf B) B.a B.b 1e-6 1e-6
-- :71
structure M1Inputs (S : Shrinker) (γ : ℝ × ℝ → ℂ) (θ₀ : ℝ) (B : BSData) (Dm : ℝ≥0∞)
    (Etip Crest Cray Kfar L₁ : ℝ) : Prop where
  Dm_pos : 0 < Dm
  lam_pos : ∀ τ ∈ modDom B.τ₁ Dm, 0 < B.lam τ
  frame : ∀ τ ∈ modDom B.τ₁ Dm, Step3.FrameLaw B τ
  gs2 : ∀ τ ∈ modDom B.τ₁ Dm, GSWith S ((B.P τ).curve γ) θ₀ XS 5.40e-4 0.0410
  far : ∀ τ ∈ modDom B.τ₁ Dm, ∃ (h : ℝ → ℝ) (Y₀ Y₁ : ℝ),
    FarCover S ((B.P τ).curve γ) (fun θ => γ ((B.P τ).t, θ)) h Y₀ Y₁ 130 Cray Kfar
  energy : ∀ τ ∈ modDom B.τ₁ Dm, EnergyRegions (fun θ => γ ((B.P τ).t, θ)) (B.lam τ) Etip Crest Kfar L₁
-- :82
theorem trappedL_of_BS {S : Shrinker} {D : SlowData} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ} {B : BSData} {K : BSConsts}
    {Dm Tmax : ℝ≥0∞} {Etip Crest Cray Kfar L₁ : ℝ} (hN : Hairclip.Num.TipS S) (hγ : MaxCDF Tmax γ)
    (hI : M1Inputs S γ θ₀ B Dm Etip Crest Cray Kfar L₁)
    (hBS : ∀ τ ∈ modDom B.τ₁ Dm, Mem S D γ θ₀ B K τ)
    (hin : ∀ τ ∈ modDom B.τ₁ Dm, ENNReal.ofReal (tOf B τ) < Tmax)
    (hP2c : P2cEnd B.τ₁ Dm (tOf B) Tmax) (ht1 : 0 < B.t1)
    (hE : 0 ≤ Etip) (hCr : 0 ≤ Crest) (hC : 0 ≤ Cray) (hK : 0 ≤ Kfar) :
    TrappedL Tmax (physEnd B.τ₁ Dm (tOf B)) γ B.t1 (lamP B.τ₁ Dm (tOf B) B.lam)
      (pP B.τ₁ Dm (tOf B) (xiOf B)) (hairclipConsts Cray Kfar)
-- :146
theorem endgame_of_BS {S : Shrinker} {D : SlowData} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ} {B : BSData} {K : BSConsts}
    {Dm Tmax : ℝ≥0∞} {Etip Crest Cray Kfar L₁ : ℝ} (hN : Hairclip.Num.TipS S) (hγ : MaxCDF Tmax γ)
    (hI : M1Inputs S γ θ₀ B Dm Etip Crest Cray Kfar L₁)
    (hBS : ∀ τ ∈ modDom B.τ₁ Dm, Mem S D γ θ₀ B K τ)
    (hin : ∀ τ ∈ modDom B.τ₁ Dm, ENNReal.ofReal (tOf B τ) < Tmax)
    (hP2c : P2cEnd B.τ₁ Dm (tOf B) Tmax) (ht1 : 0 < B.t1) (hl1 : B.lam1 ≤ 6.75e-5)
    (hE : 0 ≤ Etip) (hCr : 0 ≤ Crest) (hC : 0 ≤ Cray) (hK : 0 ≤ Kfar) :
    let lam := lamP B.τ₁ Dm (tOf B) B.lam
    let p := pP B.τ₁ Dm (tOf B) (xiOf B)
    let k := hairclipConsts Cray Kfar
    ∃ (T : ℝ) (pstar : ℂ), EndgameConclusionL Tmax (physEnd B.τ₁ Dm (tOf B)) γ B.t1 lam p k T pstar ∧
      T - B.t1 ≤ 2.1e-17 ∧
      (∀ t ∈ Ico B.t1 T, ∃ θ : ℝ, ‖γ (t, θ) - pstar‖ ≤ (13.2 + k.Cp) * lam t ∧
        0.33 * (T - t) ^ (-(1 / 4) : ℝ) ≤ |curv (fun θ' => γ (t, θ')) θ|) ∧
      ∀ t ∈ Ico B.t1 T, ∃ a b : ℝ, a ≤ b ∧ b - a ≤ 2 * Real.pi ∧
        (∀ θ ∈ Icc a b, ‖γ (t, θ) - pstar‖ ≤ (13.2 + k.Cp) * lam t) ∧
        2.24 / lam t ≤ ∫ θ in a..b, curv (fun θ' => γ (t, θ')) θ ^ 2 * ‖deriv (fun θ' => γ (t, θ')) θ‖ ∧
        2.24 / lam t ≤ bendingEnergy (fun θ => γ (t, θ))
```
### D.3 The conclusion structures
```lean
-- EndgameCore.lean:94  (namespace CWFlow.Hairclip; open CWFlow.Curve)
structure EndgameConclusionL (Tmax Tf : ℝ≥0∞) (γ : ℝ × ℝ → ℂ) (t₁ : ℝ) (lam : ℝ → ℝ) (p : ℝ → ℂ)
    (k : EndgameConstsL) (T : ℝ) (pstar : ℂ) : Prop where
  T_eq : Tmax = ENNReal.ofReal T
  Tf_eq : Tf = Tmax
  t₁_lt_T : t₁ < T
  T_le : T - t₁ ≤ lam t₁ ^ 4 / (1 - 4 * k.abar)
  scale_bounds : ∀ t ∈ Ico t₁ T, lam t ^ 4 / (1 + 4 * k.abar) ≤ T - t ∧ T - t ≤ lam t ^ 4 / (1 - 4 * k.abar)
  lam_tendsto : Tendsto lam (𝓝[<] T) (𝓝 0)
  pstar_axis : pstar.im = 0
  centre_bound : ∀ t ∈ Ico t₁ T, ‖p t - pstar‖ ≤ k.Cp * lam t
  centre_tendsto : Tendsto p (𝓝[<] T) (𝓝 pstar)
  rate : ∀ t ∈ Ico t₁ T, ∃ θ : ℝ, ‖γ (t, θ) - pstar‖ ≤ (k.ρtip + k.Cp) * lam t ∧
    k.Θ / (k.ℓ * (1 + 4 * k.abar) ^ (1 / 4 : ℝ)) * (T - t) ^ (-(1 / 4) : ℝ) ≤ |curv (fun θ' => γ (t, θ')) θ|
  tip_energy : ∀ t ∈ Ico t₁ T, ∃ a b : ℝ, a ≤ b ∧ b - a ≤ 2 * Real.pi ∧
    (∀ θ ∈ Icc a b, ‖γ (t, θ) - pstar‖ ≤ (k.ρtip + k.Cp) * lam t) ∧
    k.Θ ^ 2 / (k.ℓ * lam t) ≤
      ∫ θ in a..b, curv (fun θ' => γ (t, θ')) θ ^ 2 * ‖deriv (fun θ' => γ (t, θ')) θ‖ ∧
    k.Θ ^ 2 / (k.ℓ * lam t) ≤ bendingEnergy (fun θ => γ (t, θ))
  energy_tendsto : ∀ K : ℝ, ∃ t₀ ∈ Ico t₁ T, ∀ t ∈ Ico t₀ T, K < bendingEnergy (fun θ => γ (t, θ))
  bdd_off : ∀ r₀ > 0, ∃ C : ℝ, ∀ t ∈ Ico t₁ T, ∀ θ : ℝ, r₀ ≤ ‖γ (t, θ) - pstar‖ →
    |curv (fun θ' => γ (t, θ')) θ| ≤ C
  unbdd_near : ∀ r₀ > 0, ∀ K : ℝ, ∃ t₀ ∈ Ico t₁ T, ∀ t ∈ Ico t₀ T, ∃ θ : ℝ,
    ‖γ (t, θ) - pstar‖ < r₀ ∧ K < |curv (fun θ' => γ (t, θ')) θ|
```
`TrappedCoreL`/`TrappedL`/`EndgameConstsL` (EndgameCore.lean:36–90) and heavy `TrappedCore`/`Trapped`/`EndgameConsts`/`EndgameConclusion`
(Curve/Endgame.lean:51–146) are field-for-field the same except: heavy versions use `lift (Φ t)` for `fun θ => γ (t, θ)` and
`EndgameConclusion` has the extra field
```lean
  not_extendable : ∀ (T' : ℝ) (Ψ : ℝ → Circle → ℂ), 0 < T' → IsFlow E1 Jc T' Ψ → Ψ 0 = Φ 0 → T' < T
```
`endgame_core_hairclip` (EndgameCore.lean:392) has the same conclusion shape as `endgame_of_BS` with generic `lam p k t₁ Tf`.

### D.4 What the final theorem can honestly deliver (INFERRED)
* Route 1 (handoff plan): `endgame_of_BS` with `γ := fun q => Φ q.1 (Circle.exp q.2)`, `Tmax := Tstar`, `hγ := maxCDF_of_isMaximalCDF hmax`.
  Gives `EndgameConclusionL` + the three numeric clauses; finiteness of the maximal time is the field `T_eq : Tstar = ENNReal.ofReal T`.
  `not_extendable` is not in it but follows in 3 lines from `hmax.maximal` and `T_eq` exactly as in OfFlow.lean:79–82.
* Route 2 (`endgame_via_core`) requires a heavy `Trapped Tmax Tf Φ t₁ lam p k`; nothing produces it (no `TrappedL → Trapped`). Not usable without new glue.
* Neither route mentions `X0Curve`/`b2`; the final statement must add `Φ 0 = F0 b2 hcl` (from `exists_maximal_from_gamma0`) to tie the
  blow-up to the explicit initial curve.

---------------------------------------------------------------------------------------------------------------------
## E. Certificate-type bundles (verbatim unless marked)

Namespace/variable notes (VERIFIED): `NumMod`, `NumNl0`, `NumModE0` are declared under `variable (S : Shrinker) (D : SlowData)`,
so their real parameter lists are `NumMod S D C C2`, `NumNl0 S D C`, `NumModE0 S D C`; `NumGard` has `variable (S : Shrinker)`,
so it is `NumGard S C`; `NumE0T`, `NumE0N` have `variable (S : Shrinker) (D : SlowData)` → `NumE0T S D C`, `NumE0N S D C`.

### E.1 Shrinker family
```lean
-- Hairclip/Shrinker.lean:59  (namespace CWFlow.Hairclip)
structure Shrinker where
  Γ : ℝ → ℂ
  smooth : ContDiff ℝ ∞ Γ
  unit : ∀ x, ‖deriv Γ x‖ = 1
  sym : ∀ x, Γ (-x) = conj (Γ x)
  tip_tangent : deriv Γ 0 = -Complex.I
  profile : ∀ x, deriv (deriv (curv Γ)) x = 1 / 4 * inner ℝ (Γ x) (Complex.I * deriv Γ x)
  sigmaTip : ℝ
  q_asymp : Tendsto (fun x => inner ℝ (Γ x) (deriv Γ x) - x) atTop (𝓝 sigmaTip)
  rayDir : ℂ
  rayDir_tendsto : Tendsto (deriv Γ) atTop (𝓝 rayDir)
-- Hairclip/SAD1/ChartTrue.lean:41  (namespace CWFlow.Hairclip.Step3.SA.D1.TR)
def TipEncl (S : Shrinker) : Prop := tipLo ≤ -S.sigmaTip ∧ -S.sigmaTip ≤ tipHi
-- U1/Defs.lean:71 (CWFlow.Hairclip.U1)
def SigmaTipBox (S : Shrinker) : Prop := -2.25 ≤ S.sigmaTip ∧ S.sigmaTip ≤ -2.249
-- Hairclip/M1Tip.lean:29  (namespace Hairclip.Num — ROOT, not CWFlow!)
structure TipS (S : CWFlow.Hairclip.Shrinker) : Prop where
  turning_ge : (3.4321 : ℝ) ≤ |S.turning S.X0|
  X0_le : S.X0 ≤ 10.2491
  X0_nonneg : 0 ≤ S.X0
  k0_ge : (1.5398 : ℝ) ≤ S.k 0
  D_le : S.D ≤ 2.5009
-- Hairclip/DefsEnergy.lean:71 (CWFlow.Hairclip.Step3)
structure SlowData where
  psi3 : ℝ → ℝ
  h2 : ℝ → ℝ
  lamt : ℝ
  f3 : ℝ → ℝ
  psi3_contDiff : ContDiff ℝ 4 psi3
  h2_contDiff : ContDiff ℝ 4 h2
  psi3_even : ∀ x, psi3 (-x) = psi3 x
  h2_even : ∀ x, h2 (-x) = h2 x
-- SlowData5: §A.5;  SlowData6: §B.
-- SAD1/ChartTrue.lean:84  (namespace CWFlow.Hairclip.Step3.SA.D1.TR)
structure DProfFactsC (c : ℝ) (D : SlowData) : Prop where
  ramp : ∀ α : ℝ, |α| ≤ alpha1 → ∀ k : Fin 4, ∀ y ∈ Icc (14 - ws19) (28 + ws19),
    |sDer k (dProfC D α c) (Real.log y)| ≤ dRamp k
  core : ∀ α : ℝ, |α| ≤ alpha1 → ∀ k : Fin 4, ∀ y ∈ Icc (28 : ℝ) 60, |sDer k (dProfC D α c) (Real.log y)| ≤ dCore k
  wnorm : ∀ α : ℝ, |α| ≤ alpha1 → ∀ m : Fin 4,
    ∫ y in (14 - ws19)..(28 + ws19), wW (y + c) * iteratedDeriv m (dProfC D α c) y ^ 2 ≤ dWram m
-- SAD1/ChartTrue.lean:100
def RampChartC (c : ℝ) (D : SlowData) (B : BSData) (τ : ℝ) : Prop :=
  ∃ W : ChartW,
    (∀ y ∈ Icc (14 : ℝ) 28, ∃ σ ∈ Icc (14 - ws19) (28 + ws19), W.Y σ = y) ∧
    (∀ σ ∈ Icc (14 - ws19) (28 + ws19),
      HasDerivAt W.Y (W.dY σ) σ ∧ 0 < W.dY σ ∧ ChartIdC c (B.vA τ) (B.w D τ) (dProfC D (B.alpha τ) c) W σ ∧
      |W.Y σ - σ| ≤ eR ∧ |W.Y σ / (σ * W.dY σ) - 1| ≤ epsR ∧
      (∀ m : ℕ, m ≤ 3 →
        W.dY σ * (σ / W.Y σ) ^ (2 * m) * wW (W.Y σ + c) / wW (σ + c) ≤ 1 + rhoR) ∧
      (∀ k : Fin 4, |W.χ k σ| ≤ chiRamp k) ∧
      |W.β22 σ| ≤ b22R ∧ |W.β32 σ| ≤ b32R ∧ |W.β33 σ| ≤ b33R ∧ |sDer 1 W.β22 (Real.log σ)| ≤ db22R) ∧
    (∀ k : Fin 4, ∫ σ in (14 - ws19)..(28 + ws19), wW (σ + c) * W.χ k σ ^ 2 ≤ XRamp k) ∧
    (∀ k : Fin 4, IntervalIntegrable (fun σ => wW (σ + c) * W.χ k σ ^ 2) volume (14 - ws19) (28 + ws19))
-- CoreChartT: §C.6
```
### E.2 Large numerics bundles (field names only)
* `CWFlow.Hairclip.EIS.NumEIW (S : Shrinker) (C : EIC) : Prop` — EIS/NumW.lean:27, ~130 lines. Fields:
  `MU1 MU2 E1 E0 PSI1 PSI2 KAP_IR KAP_Z1 KAP RWR KWIR AF BF CF0 CF1 CF2 CF3 k4_1 k4_2 k4_3 k4_4 k3_1 k3_2 k3_3 Z2i T0 T2 TC0 TC2 Q2B PHI34 PHI34_c4 KW PSI1W C1W c1 PHX K12 KREG01 KREG12 KREG24 KREG48 KREG812`.
* `CWFlow.Hairclip.EIS.NumEIT (S : Shrinker) (D : SlowData) (B : Finset ℝ) (C : EIC) : Prop` — EIS/NumT.lean:24, ~287 lines. Fields:
  zone tables `IR_*` (c, c_a, c_b, d010(_a,_b), d100(_a,_b), d200(_a,_b), d110(_a,_b), d300(_a,_b), A0, A1, B0, B1, EA0, EA1, DQ0, DQ1, kU),
  `ZA_*` and `ZB_*` (same family minus A0/B0/EA1), then `hd_A0 hd_B0 hd_EA1 C0Hb C0P NP3 NH2 NP12 NAB FN FNW FNWd`.
* `CWFlow.Hairclip.EIS.NumEI (S) (D) (B) : Prop := { W : NumEIW S eiC, T : NumEIT S D B eiC }` (EIS/EIStatement.lean:41).
* `CWFlow.Hairclip.E02S.NumE02T (S) (D) (C : E02C)` (E02S/Hyp.lean:43): fields `tip`, `far` (atB bounds ≤ ND1..ND8 / NF1..NF7).
* `CWFlow.Hairclip.Step3.SA.D1.NumD1.NumD1 : Prop` (SAD1/NumD1.lean:332): `fab ramp0 ramp1 rampAux zone outer outer0 outer1 sliver forc uprof` (each a sub-structure `NumFab`, `NumRamp0`, … defined earlier in that file).
* `CWFlow.Hairclip.Step3.SA.D1.NumD1L2.NumD1L2 : Prop` (SAD1/NumD1L2.lean:296): `fab ramp rampAux zone outer forc`.
* `CWFlow.Hairclip.ModM.ModArith (C : ModC) (CE : EIC) (C2 : E02C)` (ModM/Arith.lean:1719) — extends ModArith0..ModArith11; **proved** by `modArith_hair`.
* LemmaU/LemmaW "step-2 bound bundles": these are `LemmaUHyp` and `LemmaWStep2Hyp` (§C.7) — there is no separate numeric bundle; the
  numbers `(0.1015028, 0.0476842, 0.0541452)` are hard-coded in `LemmaWStep2Hyp.ray_to_cyl`.
* Flux2 data hypotheses: `NumFlux2 S D FC` (§C.5, verbatim), `Flux2Consts` (below), `Flux2Arith` (proved at `flux2Consts_hair`).

The remaining bundles, extracted verbatim:

### lean/CWFlow/Hairclip/E02S/Spectral.lean:42
context: 29:open Set MeasureTheory intervalIntegral;33:namespace CWFlow.Hairclip.E02S;35:open CWFlow.Hairclip.Step3 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS;
```lean
structure NumSpectral (S : Shrinker) (D : SlowData) (C : E02C) : Prop where
  /-- θ-form coercivity (`step3_proof_v32.tex:130`; `certificate_step3_theta_T1.json`):
  `⟨Lv, v⟩_ρ + θ‖v″‖²_ρ ≤ −ω‖v‖²_ρ` on even `v ⊥ f₁, f₂, f₃`, `θ = 1 − 1/thFM`, `ω = thOmega`. -/
  theta : ∀ v, SpecClass S v → Perp123 S D v →
    ipRho S (LAt S v) v + (1 - 1 / C.thFM) * normRhoSq S (iteratedDeriv 2 v) ≤ -(C.thOmega * normRhoSq S v)
  /-- projection (E0 lemma (i); `e0v4b_constants.json` `N3P`). -/
  proj123 : ∀ v, SpecClass S v → Perp123 S D v → |ipRho S (g0 S D) v| ≤ C.N3P * nrm S v
  /-- `‖χψ̂₃‖_ρ ≤ n₃` (E0 lemma (i), E2 couplings; `e2v4b_constants.json` `N3E2`). -/
  g0norm : nrm S (g0 S D) ≤ C.N3E2
  /-- the adjoint residual of `f₃` (E0 lemma (ii); `e0_lemma_consts.json` `beta_lead_split/eps1`, `Pi3/X_direct_cert`). -/
  u3res : ∃ u3 : ℝ → ℝ,
    (∀ v, SpecClass S v → ipRho S (LAt S v) D.f3 = ipRho S v u3 + D.lamt * ipRho S v D.f3) ∧
      nrm S u3 ≤ C.EPS1 ∧ |ipRho S u3 (g0 S D)| ≤ C.XU3
  /-- Gram of `f₁, f₂` (`e2v4b_constants.json` `NF12`). -/
  nf12 : ∀ y1 y2 : ℝ, nrm S (fun x => y1 * f1 S x + y2 * f2 S x) ≤ C.NF12 * Real.sqrt (y1 ^ 2 + y2 ^ 2)
  /-- the E2 lead quadratic form (`mod_forms.json` `L2max_upper = 43.3271 ≤ MODE2`). -/
  q2lead : ∀ v, SpecClass S v → ipRho S v (f1 S) = 0 → ipRho S v (f2 S) = 0 →
    ∀ y1 y2 : ℝ,
      y1 * ipRho S (f1 S) (f1 S) + y2 * ipRho S (f2 S) (f1 S) = ipRho S (LAt S v) (f1 S) →
      y1 * ipRho S (f1 S) (f2 S) + y2 * ipRho S (f2 S) (f2 S) = ipRho S (LAt S v) (f2 S) →
        -(y1 * ipRho S (f1 S) (Drho v)) - y2 * ipRho S (f2 S) (Drho v) ≤ C.MODE2 * normRhoSq S v
  /-- **`λ̃` is the certificate double** (review F-3): the certificates of `f₃`, `u₃`, `ε₁`, `X` are built for
  `λ̃ = −0.2561532224577463` (`e2_consts.json` `a_LAMT`). The verifier's `LAMT = −0.2561532` is less negative by
  `2.2458·10⁻⁸`; consumers of `α_τ = λ̃α + β` use `D.lamt ≤ −0.2561532` (the safe direction, `a_LAMT.direction`). -/
  lamt : D.lamt = -C.LAMTabs
```

### lean/CWFlow/Hairclip/E02S/Gard.lean:49
context: 22:open Set MeasureTheory intervalIntegral;26:namespace CWFlow.Hairclip.E02S;28:open CWFlow.Hairclip.Step3 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS CWFlow.Hairclip.K6;30:variable (S : Shrinker);
```lean
structure NumGard (C : E02C) : Prop where
  gard : ∀ x ∈ Icc (0 : ℝ) S.xChi1, -mu2R S x ≤ C.R143 ∧ |e1R S x| ≤ C.R163 ∧ |e0R S x| ≤ C.R107
```

### lean/CWFlow/Hairclip/ModM/Statement.lean:130
context: 25:open Set MeasureTheory intervalIntegral;29:namespace CWFlow.Hairclip.ModM;31:open CWFlow.Hairclip.Step3 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS CWFlow.Hairclip.E02S;33:variable (S : Shrinker) (D : SlowData);
```lean
structure NumMod (C : ModC) (C2 : E02C) : Prop where
  m00 : Mem (ipRho S (f1 S) (f1 S)) C.m00lo C.m00hi
  m01 : Mem (ipRho S (f1 S) (f2 S)) C.m01lo C.m01hi
  m11 : Mem (ipRho S (f2 S) (f2 S)) C.m11lo C.m11hi
  c0 : |ipRho S (f1 S) D.f3| ≤ C.g13
  c1 : |ipRho S (f2 S) D.f3| ≤ C.g23
  r0 : Mem (ipRho S (g0 S D) (f1 S)) C.r0lo C.r0hi
  r1 : Mem (ipRho S (g0 S D) (f2 S)) C.r1lo C.r1hi
  g33L : Mem (ipRho S (g0 S D) D.f3) C.g33Llo C.g33Lhi
  g33P : Mem (ipRho S (g0 S D) D.f3) C.g33Plo C.g33Phi
  nf3 : nrm S D.f3 ≤ C.nf3
  gA : Mem (ipRho S (gA S D) D.f3) C.gAlo C.gAhi
  gB : Mem (ipRho S (gB S D) D.f3) C.gBlo C.gBhi
  /-- G-b, box form: `∃ G′ ∈ [Ĝ_π]`, `(h₁⟨Lv, f₁⟩ + h₂⟨Lv, f₂⟩)² ≤ h ᵀG′h ‖v‖²` on `{f₁, f₂}^⊥`. -/
  gb : ∃ G' : ℝ × ℝ × ℝ, Mem G'.1 C.gp00lo C.gp00hi ∧ Mem G'.2.1 C.gp01lo C.gp01hi ∧ Mem G'.2.2 C.gp11lo C.gp11hi ∧
    ∀ v, SpecClass S v → ipRho S v (f1 S) = 0 → ipRho S v (f2 S) = 0 → ∀ h1 h2 : ℝ,
      (h1 * ipRho S (LAt S v) (f1 S) + h2 * ipRho S (LAt S v) (f2 S)) ^ 2
        ≤ (G'.1 * h1 ^ 2 + 2 * G'.2.1 * (h1 * h2) + G'.2.2 * h2 ^ 2) * normRhoSq S v
  /-- G-c: `⟨Lv, f₃⟩ = ⟨v, u₃⟩ + λ̃⟨v, f₃⟩`, `‖u₃‖ ≤ ε₁`, `ρu₃²` integrable (`e0_lemma_consts.json eps1`). -/
  u3 : ∃ u3 : ℝ → ℝ, (∀ v, SpecClass S v → ipRho S (LAt S v) D.f3 = ipRho S v u3 + D.lamt * ipRho S v D.f3) ∧
    nrm S u3 ≤ C2.EPS1 ∧ IntervalIntegrable (fun x => rho x * u3 x ^ 2) volume 0 S.xChi1 ∧
    AEStronglyMeasurable u3 (volume.restrict (Ioc 0 S.xChi1))
  /-- G-e, `a`-row (`e1_j`, `Pq1_j`, `Pq0_j`, `ISq_j`, `ISqk_j`): with the constraint term `⟨w̃, f_j⟩` (`A₁` contains
  `−u`). -/
  EA0 : ∀ α (w : ℝ → ℝ) S0 S1, EBox S α w → ContDiffOn ℝ 1 w (Ioo (-1) 61) → (∀ x ∈ Icc S.xChi0 S.xChi1,
    |w x| ≤ S0 ∧ |deriv w x| ≤ S1) → |ipRho S (chiA1 S D α w) (f1 S) + ipRho S (wTilde S w) (f1 S)|
      ≤ eRow C.e1_0 C.Pq1_0 C.Pq0_0 C.ISq_0 C.ISqk_0 |α| (normsOf S w).W1 (normsOf S w).A S1 S0
  EA1 : ∀ α (w : ℝ → ℝ) S0 S1, EBox S α w → ContDiffOn ℝ 1 w (Ioo (-1) 61) → (∀ x ∈ Icc S.xChi0 S.xChi1,
    |w x| ≤ S0 ∧ |deriv w x| ≤ S1) → |ipRho S (chiA1 S D α w) (f2 S) + ipRho S (wTilde S w) (f2 S)|
      ≤ eRow C.e1_1 C.Pq1_1 C.Pq0_1 C.ISq_1 C.ISqk_1 |α| (normsOf S w).W1 (normsOf S w).A S1 S0
  EA2 : ∀ α (w : ℝ → ℝ) S0 S1, EBox S α w → ContDiffOn ℝ 1 w (Ioo (-1) 61) → (∀ x ∈ Icc S.xChi0 S.xChi1,
    |w x| ≤ S0 ∧ |deriv w x| ≤ S1) → |ipRho S (chiA1 S D α w) D.f3 + ipRho S (wTilde S w) D.f3|
      ≤ eRow C.e1_2 C.Pq1_2 C.Pq0_2 C.ISq_2 C.ISqk_2 |α| (normsOf S w).W1 (normsOf S w).A S1 S0
  /-- G-e, `b`-row (`e2_j`, `Pc1_j`, `Pc0_j`, `ISc_j`, `ISck_j`). -/
  EB0 : ∀ α (w : ℝ → ℝ) S0 S1, EBox S α w → ContDiffOn ℝ 1 w (Ioo (-1) 61) → (∀ x ∈ Icc S.xChi0 S.xChi1,
    |w x| ≤ S0 ∧ |deriv w x| ≤ S1) → |ipRho S (chiB1 S D α w) (f1 S)|
      ≤ eRow C.e2_0 C.Pc1_0 C.Pc0_0 C.ISc_0 C.ISck_0 |α| (normsOf S w).W1 (normsOf S w).A S1 S0
  EB1 : ∀ α (w : ℝ → ℝ) S0 S1, EBox S α w → ContDiffOn ℝ 1 w (Ioo (-1) 61) → (∀ x ∈ Icc S.xChi0 S.xChi1,
    |w x| ≤ S0 ∧ |deriv w x| ≤ S1) → |ipRho S (chiB1 S D α w) (f2 S)|
      ≤ eRow C.e2_1 C.Pc1_1 C.Pc0_1 C.ISc_1 C.ISck_1 |α| (normsOf S w).W1 (normsOf S w).A S1 S0
  EB2 : ∀ α (w : ℝ → ℝ) S0 S1, EBox S α w → ContDiffOn ℝ 1 w (Ioo (-1) 61) → (∀ x ∈ Icc S.xChi0 S.xChi1,
    |w x| ≤ S0 ∧ |deriv w x| ≤ S1) → |ipRho S (chiB1 S D α w) D.f3|
      ≤ eRow C.e2_2 C.Pc1_2 C.Pc0_2 C.ISc_2 C.ISck_2 |α| (normsOf S w).W1 (normsOf S w).A S1 S0
  /-- G-f, U-3 form (`lem_integrals.json kappa_j`). -/
  SU0 : ∀ (w : ℝ → ℝ) S0 S1 S2 S3, ContDiffOn ℝ 4 w (Ioo (-1) 61) → StripSup S w S0 S1 S2 S3 →
    |ipRho S (pComm S w) (f1 S)| ≤ C.kap0_0 * S0 + C.kap0_1 * S1 + C.kap0_2 * S2 + C.kap0_3 * S3
  SU1 : ∀ (w : ℝ → ℝ) S0 S1 S2 S3, ContDiffOn ℝ 4 w (Ioo (-1) 61) → StripSup S w S0 S1 S2 S3 →
    |ipRho S (pComm S w) (f2 S)| ≤ C.kap1_0 * S0 + C.kap1_1 * S1 + C.kap1_2 * S2 + C.kap1_3 * S3
  SU2 : ∀ (w : ℝ → ℝ) S0 S1 S2 S3, ContDiffOn ℝ 4 w (Ioo (-1) 61) → StripSup S w S0 S1 S2 S3 →
    |ipRho S (pComm S w) D.f3| ≤ C.kap2_0 * S0 + C.kap2_1 * S1 + C.kap2_2 * S2 + C.kap2_3 * S3
  /-- G-f, R-2 form (one integration by parts; `r2_strip_ibp.json kappa_new`, `κ′_{j,3} = 0`). -/
  SR0 : ∀ (w : ℝ → ℝ) S0 S1 S2 S3, ContDiffOn ℝ 4 w (Ioo (-1) 61) → StripSup S w S0 S1 S2 S3 →
    |ipRho S (pComm S w) (f1 S)| ≤ C.kap0_0 * S0 + C.kap0_1 * S1 + C.kapR0_2 * S2
  SR1 : ∀ (w : ℝ → ℝ) S0 S1 S2 S3, ContDiffOn ℝ 4 w (Ioo (-1) 61) → StripSup S w S0 S1 S2 S3 →
    |ipRho S (pComm S w) (f2 S)| ≤ C.kap1_0 * S0 + C.kap1_1 * S1 + C.kapR1_2 * S2
  SR2 : ∀ (w : ℝ → ℝ) S0 S1 S2 S3, ContDiffOn ℝ 4 w (Ioo (-1) 61) → StripSup S w S0 S1 S2 S3 →
    |ipRho S (pComm S w) D.f3| ≤ C.kap2_0 * S0 + C.kap2_1 * S1 + C.kapR2_2 * S2
```

### lean/CWFlow/Hairclip/ModM/E0Facts.lean:26
context: 19:namespace CWFlow.Hairclip.ModM;21:open CWFlow.Hairclip.Step3 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS CWFlow.Hairclip.E02S;23:variable (S : Shrinker) (D : SlowData);
```lean
structure NumModE0 (C : ModC) : Prop where
  qfull : ∀ v, SpecClass S v → Perp123 S D v → ∀ y1 y2 : ℝ,
    y1 * ipRho S (f1 S) (f1 S) + y2 * ipRho S (f2 S) (f1 S) = ipRho S (LAt S v) (f1 S) →
    y1 * ipRho S (f1 S) (f2 S) + y2 * ipRho S (f2 S) (f2 S) = ipRho S (LAt S v) (f2 S) →
    ∀ c13 c23 : ℝ, Mem c13 C.c13lo C.c13hi → Mem c23 C.c23lo C.c23hi →
      |-(y1 * ipRho S (gA S D) v) + y2 * ipRho S (gB S D) v + c13 * y1 * ipRho S (g0 S D) v
          + c23 * y2 * ipRho S (g0 S D) v| ≤ C.Qfull * normRhoSq S v
  /-- two-sided (review M-5; the certificate gives `[0.01511, 0.01688]`). -/
  h2c : |ipRho S (chiH2 S D) D.f3| ≤ C.h2chi
```

### lean/CWFlow/Hairclip/ModM/FFields.lean:79
context: 28:open Set MeasureTheory intervalIntegral Filter Topology;32:namespace CWFlow.Hairclip.ModM;34:open CWFlow.Hairclip.Step3 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS CWFlow.Hairclip.E02S CWFlow.Hairclip.K6;
```lean
structure NumModFF (S : Shrinker) (D : SlowData) (C : ModC) : Prop where
  agC : ∀ x ∈ Icc (0 : ℝ) S.xChi0, |S.k x| * (1e-3 * |D.psi3 x| + 1e-6 * |D.h2 x| + 0.01) ≤ 1 - AGL
  agS : ∀ x ∈ Icc S.xChi0 S.xChi1, |S.k x| * (1e-3 * |D.psi3 x| + 1e-6 * |D.h2 x| + 0.02) ≤ 1 - AGL
  e1 : ∀ j, ∫ x in (0 : ℝ)..S.xChi1, rho x * |fJ S D j x| * GaA S D x ≤ e1V C j
  pq1 : ∀ j, ∫ x in (0 : ℝ)..S.xChi0, rho x * (S.q x * fJ S D j x / AGL) ^ 2 ≤ Pq1V C j ^ 2
  isq : ∀ j, ∫ x in S.xChi0..S.xChi1, rho x * |S.q x * fJ S D j x| / AGL ≤ ISqV C j
  e2 : ∀ j, ∫ x in (0 : ℝ)..S.xChi1, rho x * |fJ S D j x| * GaB S D x ≤ e2V C j
  pc1 : ∀ j, ∫ x in (0 : ℝ)..S.xChi0, rho x * (cosTh S x * fJ S D j x / AGL) ^ 2 ≤ Pc1V C j ^ 2
  isc : ∀ j, ∫ x in S.xChi0..S.xChi1, rho x * |cosTh S x * fJ S D j x| / AGL ≤ IScV C j
  kap : ∀ j i, ∫ x in (0 : ℝ)..S.xChi1, rho x * |fJ S D j x| * |coefC S i x| ≤ kapV C j i
  /-- R-2 (derivation owed). -/
  kapR : ∀ j, ∫ x in S.xChi0..S.xChi1, rho x * |r2Coef S (fJ S D j) x| ≤ kapRV C j
  /-- `f₃ ∈ C¹` near the strip (design R-5; needed by the R-2 derivation). -/
  f3c1 : ContDiffOn ℝ 1 D.f3 (Ioo (S.xChi0 - 1) (S.xChi1 + 1))
```

### lean/CWFlow/Hairclip/EIS/EIStatement.lean:41
context: 31:open Set MeasureTheory intervalIntegral;35:namespace CWFlow.Hairclip.EIS;37:open CWFlow.Hairclip.Step3 CWFlow.Hairclip.K6;
```lean
structure NumEI (S : Shrinker) (D : SlowData) (B : Finset ℝ) : Prop where
  W : NumEIW S eiC
  T : NumEIT S D B eiC
```

### lean/CWFlow/Hairclip/E02S/Statement.lean:53
context: 42:open Set MeasureTheory intervalIntegral;46:namespace CWFlow.Hairclip.E02S;48:open CWFlow.Hairclip.Step3 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS;
```lean
structure E02Common (S : Shrinker) (D : SlowData) (B : Finset ℝ) (CE : EIC) (C : E02C)
    (α a b β : ℝ) (w : ℝ → ℝ) (P : EISup) (R : E02Sup) : Prop where
  spec : NumSpectral S D C
  tipLo : -2.25 ≤ S.sigmaTip
  tipHi : S.sigmaTip ≤ -2.249
  reg : EIReg D B w
  tip : E02Tip w
  cons : Constraints S D w
  modEq : ModEq S D α a b β w
  modB : ModBounds CE α a b β (normsOf S w) P
  sup : SupHyp w P
  rsup : RegSupHyp w R
  box : EIBox S α w
  /-- S2: the closed arithmetic of the coded constants (`E02Arith`; for the hair instance a `norm_num` theorem). -/
  arith : E02Arith CE C
```

### lean/CWFlow/Hairclip/E02S/Statement.lean:70
context: 42:open Set MeasureTheory intervalIntegral;46:namespace CWFlow.Hairclip.E02S;48:open CWFlow.Hairclip.Step3 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS;
```lean
structure E02Num (S : Shrinker) (D : SlowData) (C : E02C) : Prop where
  t : NumE0T S D C
  n : NumE0N S D C
  g : NumGard S C
  e2 : NumE02T S D C
```

### lean/CWFlow/Hairclip/ModM/NlPairNum0.lean:29
context: 18:open Set MeasureTheory intervalIntegral;22:namespace CWFlow.Hairclip.ModM;24:open CWFlow.Hairclip.Step3 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS CWFlow.Hairclip.E02S;26:variable (S : Shrinker) (D : SlowData);
```lean
structure NumNl0 (C : ModC) : Prop where
  lin0 : ∀ α : ℝ, |α| ≤ 5e-4 → ∫ x in (0 : ℝ)..S.xChi0, Lam S D (PsiI S D 0) α x ^ 2 / rho x ≤ (C.mI0 * α) ^ 2
  lin1 : ∀ α : ℝ, |α| ≤ 5e-4 → ∫ x in (0 : ℝ)..S.xChi0, Lam S D (PsiI S D 1) α x ^ 2 / rho x ≤ (C.mI1 * α) ^ 2
  lin2 : ∀ α : ℝ, |α| ≤ 5e-4 → ∫ x in (0 : ℝ)..S.xChi0, Lam S D (PsiI S D 2) α x ^ 2 / rho x ≤ (C.mI2 * α) ^ 2
  off : ∀ α : ℝ, |α| ≤ 5e-4 →
    |∫ x in (0 : ℝ)..S.xChi0, Lam S D (PsiI S D 0) α x * Lam S D (PsiI S D 1) α x / rho x| ≤ C.offab * α ^ 2
  sl0 : ∀ α : ℝ, |α| ≤ 5e-4 → ∫ x in S.xChi0..S.xChi1, |Lam S D (PsiI S D 0) α x| ≤ C.sl0 * |α|
  sl1 : ∀ α : ℝ, |α| ≤ 5e-4 → ∫ x in S.xChi0..S.xChi1, |Lam S D (PsiI S D 1) α x| ≤ C.sl1 * |α|
  sl2 : ∀ α : ℝ, |α| ≤ 5e-4 → ∫ x in S.xChi0..S.xChi1, |Lam S D (PsiI S D 2) α x| ≤ C.sl2 * |α|
  gq0 : ∀ α : ℝ, |α| ≤ 5e-4 → ∀ x ∈ Icc (0 : ℝ) S.xChi0, GamPt S D (PsiI S D 0) α x
    (C.gq0_00 * rho x) (C.gq0_01 * rho x) (C.gq0_11 * rho x) (C.gq0_02 * rho x) (C.gq0_12 * rho x) (C.gq0_22 * rho x)
  gq1 : ∀ α : ℝ, |α| ≤ 5e-4 → ∀ x ∈ Icc (0 : ℝ) S.xChi0, GamPt S D (PsiI S D 1) α x
    (C.gq1_00 * rho x) (C.gq1_01 * rho x) (C.gq1_11 * rho x) (C.gq1_02 * rho x) (C.gq1_12 * rho x) (C.gq1_22 * rho x)
  gq2 : ∀ α : ℝ, |α| ≤ 5e-4 → ∀ x ∈ Icc (0 : ℝ) S.xChi0, GamPt S D (PsiI S D 2) α x
    (C.gq2_00 * rho x) (C.gq2_01 * rho x) (C.gq2_11 * rho x) (C.gq2_02 * rho x) (C.gq2_12 * rho x) (C.gq2_22 * rho x)
  mc0 : ∀ α : ℝ, |α| ≤ 5e-4 → ∀ x ∈ Icc (0 : ℝ) S.xChi0,
    RemBox S D (PsiI S D 0) α x (C.Mc0_1 * rho x) (C.Mc0_2 * rho x) (C.Mc0_3 * rho x)
  mc1 : ∀ α : ℝ, |α| ≤ 5e-4 → ∀ x ∈ Icc (0 : ℝ) S.xChi0,
    RemBox S D (PsiI S D 1) α x (C.Mc1_1 * rho x) (C.Mc1_2 * rho x) (C.Mc1_3 * rho x)
  mc2 : ∀ α : ℝ, |α| ≤ 5e-4 → ∀ x ∈ Icc (0 : ℝ) S.xChi0,
    RemBox S D (PsiI S D 2) α x (C.Mc2_1 * rho x) (C.Mc2_2 * rho x) (C.Mc2_3 * rho x)
  /-- `∫_strip |γ^i_kl| ≤ sg^i_kl`, in the order `00, 01, 11, 02, 12, 22`. -/
  sg0 : ∀ α : ℝ, |α| ≤ 5e-4 →
    (∫ x in S.xChi0..S.xChi1, |gam00 S D (PsiI S D 0) α x|) ≤ C.sg0_00 ∧
    (∫ x in S.xChi0..S.xChi1, |gam01 S D (PsiI S D 0) α x|) ≤ C.sg0_01 ∧
    (∫ x in S.xChi0..S.xChi1, |gam11 S D (PsiI S D 0) α x|) ≤ C.sg0_11 ∧
    (∫ x in S.xChi0..S.xChi1, |gam02 S D (PsiI S D 0) α x|) ≤ C.sg0_02 ∧
    (∫ x in S.xChi0..S.xChi1, |gam12 S D (PsiI S D 0) α x|) ≤ C.sg0_12 ∧
    (∫ x in S.xChi0..S.xChi1, |gam22 S D (PsiI S D 0) α x|) ≤ C.sg0_22
  sg1 : ∀ α : ℝ, |α| ≤ 5e-4 →
    (∫ x in S.xChi0..S.xChi1, |gam00 S D (PsiI S D 1) α x|) ≤ C.sg1_00 ∧
    (∫ x in S.xChi0..S.xChi1, |gam01 S D (PsiI S D 1) α x|) ≤ C.sg1_01 ∧
    (∫ x in S.xChi0..S.xChi1, |gam11 S D (PsiI S D 1) α x|) ≤ C.sg1_11 ∧
    (∫ x in S.xChi0..S.xChi1, |gam02 S D (PsiI S D 1) α x|) ≤ C.sg1_02 ∧
    (∫ x in S.xChi0..S.xChi1, |gam12 S D (PsiI S D 1) α x|) ≤ C.sg1_12 ∧
    (∫ x in S.xChi0..S.xChi1, |gam22 S D (PsiI S D 1) α x|) ≤ C.sg1_22
  sg2 : ∀ α : ℝ, |α| ≤ 5e-4 →
    (∫ x in S.xChi0..S.xChi1, |gam00 S D (PsiI S D 2) α x|) ≤ C.sg2_00 ∧
    (∫ x in S.xChi0..S.xChi1, |gam01 S D (PsiI S D 2) α x|) ≤ C.sg2_01 ∧
    (∫ x in S.xChi0..S.xChi1, |gam11 S D (PsiI S D 2) α x|) ≤ C.sg2_11 ∧
    (∫ x in S.xChi0..S.xChi1, |gam02 S D (PsiI S D 2) α x|) ≤ C.sg2_02 ∧
    (∫ x in S.xChi0..S.xChi1, |gam12 S D (PsiI S D 2) α x|) ≤ C.sg2_12 ∧
    (∫ x in S.xChi0..S.xChi1, |gam22 S D (PsiI S D 2) α x|) ≤ C.sg2_22
  sm0 : ∀ α : ℝ, |α| ≤ 5e-4 → RemL1 S D (PsiI S D 0) α C.sM0_1 C.sM0_2 C.sM0_3
  sm1 : ∀ α : ℝ, |α| ≤ 5e-4 → RemL1 S D (PsiI S D 1) α C.sM1_1 C.sM1_2 C.sM1_3
  sm2 : ∀ α : ℝ, |α| ≤ 5e-4 → RemL1 S D (PsiI S D 2) α C.sM2_1 C.sM2_2 C.sM2_3
```

### lean/CWFlow/Hairclip/SAD1/NumD1.lean:332
context: 18:open Set Real MeasureTheory intervalIntegral;22:namespace CWFlow.Hairclip.Step3.SA.D1.NumD1;24:open LemmaO (coefA coefB coefA1 coefA2 coefB1 coefC4 sPoly sPoly1);
```lean
structure NumD1 : Prop where
  fab : NumFab
  ramp0 : NumRamp0
  ramp1 : NumRamp1
  rampAux : NumRampAux
  zone : NumZone
  outer : NumOuter
  outer0 : NumOuter0
  outer1 : NumOuter1
  sliver : NumSliver
  forc : NumForc
  uprof : NumUprof
```

### lean/CWFlow/Hairclip/SAD1/NumD1L2.lean:296
context: 19:open Set Real MeasureTheory intervalIntegral;23:namespace CWFlow.Hairclip.Step3.SA.D1.NumD1L2;25:open LemmaO (coefA coefB sPoly sPoly1 sPoly2);26:open NumD1 (Comps prof yR yO epsOmY convY dS2 chiA chiB qZ RepsF);
```lean
structure NumD1L2 : Prop where
  fab : NumFabL2
  ramp : NumRamp2
  rampAux : NumRampAux2
  zone : NumZone2
  outer : NumOuter2
  forc : NumForc2
```

### lean/CWFlow/Hairclip/SAD1/HypT.lean:32
context: 21:open Set Real MeasureTheory intervalIntegral;22:open scoped ContDiff;26:namespace CWFlow.Hairclip.Step3.SA.D1;28:open TR;
```lean
structure SAHypT (S : Shrinker) (D : SlowData) (B : BSData) (τ' : ℝ) (N2 : Fin 3 → ℝ) : Prop where
  le : B.τ₁ ≤ τ'
  smooth : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => B.f q.1 (Real.exp q.2))
    (Icc B.τ₁ τ' ×ˢ Icc (Real.log 14) (Real.log 700))
  u_smooth : ContDiffOn ℝ ∞ B.u (Icc B.τ₁ τ' ×ˢ Icc (-XS) XS)
  alpha_smooth : ContDiffOn ℝ ∞ B.alpha (Icc B.τ₁ τ')
  alpha_le : ∀ τ ∈ Icc B.τ₁ τ', |B.alpha τ| ≤ alpha1
  alpha_mod : ∃ lt : ℝ, |lt + pExp / 4| ≤ DL ∧
    ∀ τ ∈ Ioo B.τ₁ τ', |deriv B.alpha τ - lt * B.alpha τ| ≤ betabar
  ab : ∀ τ ∈ Icc B.τ₁ τ', |B.a τ| ≤ abar ∧ |B.b τ| ≤ abar
  slope : ∃ cθ : ℝ, |cθ| ≤ 1 ∧ ∀ τ ∈ Ioo B.τ₁ τ', ∀ s ∈ Ioo (Real.log 14) (Real.log 700),
    SlopeEqAt (B.a τ) (B.b τ) cθ (fun q : ℝ × ℝ => B.f q.1 (Real.exp q.2)) τ s
  box_ramp : ∀ τ ∈ Icc B.τ₁ τ', ∀ y ∈ Icc (14 : ℝ) 28, BoxAt B (1 / 20) (52 / 100) (1 / 50) (52 / 100) τ y
  box_core : ∀ τ ∈ Icc B.τ₁ τ', ∀ y ∈ Icc (28 : ℝ) 60, BoxAt B (11 / 100) (52 / 100) (1 / 50) (52 / 100) τ y
  box_seg : ∀ τ ∈ Icc B.τ₁ τ', ∀ y ∈ Icc (60 : ℝ) 350, BoxAt B (3 / 20) (13 / 25) (161 / 1000) (61 / 100) τ y
  box_out : ∀ τ ∈ Icc B.τ₁ τ', ∀ y ∈ Icc (350 : ℝ) 700, BoxAt B (1 / 2) 1 (331 / 500) (1166 / 1000) τ y
  outer : ∀ τ ∈ Icc B.τ₁ τ', ∀ k : Fin 3, outerL2 (B.vA τ) k ≤ N2 k
  hjw_int : ∀ m ∈ ({0, 1, 2, 4} : Finset ℕ),
    IntervalIntegrable (fun τ => VSq (B.w D τ) m) volume B.τ₁ τ'
  hjw : ∀ m ∈ ({0, 1, 2, 4} : Finset ℕ), ∀ τa T : ℝ, Window B.τ₁ τ' τa T →
    ∫ τ in τa..τa + T, VSq (B.w D τ) m ≤ Jm m * (1 + kappaJ) + sm m * T
  sigmaTip : S.sigmaTip ≤ 32
  lam_peak : ∀ τ ∈ Icc B.τ₁ τ', LamOf S D (B.alpha τ) (B.uAt τ) ≤ peak ^ 2
  interp : ∀ τ ∈ Icc B.τ₁ τ', ∀ m ∈ ({1, 3} : Finset ℕ),
    VSq (B.w D τ) m ≤ √(VSq (B.w D τ) (m - 1) * VSq (B.w D τ) (m + 1)) + c1W * VSq (B.w D τ) (m - 1)
  chart : ∀ τ ∈ Icc B.τ₁ τ', RampChartC (-S.sigmaTip) D B τ
  dprof : DProfFactsC (-S.sigmaTip) D
  tip : TipEncl S
```

### lean/CWFlow/Hairclip/SA/Statement.lean:152
context: 24:open Set Real MeasureTheory intervalIntegral;28:namespace CWFlow.Hairclip.Step3.SA;
```lean
def SA_F1_statement (K : SAConsts) : Prop :=
  ∀ (B : BSData) (KB : BSConsts) (τ' : ℝ) (N2 : Fin 3 → ℝ),
    (∀ k : Fin 3, (k : ℕ) ≠ 0 → KB.C0 k = K.C0of N2 HOdat k ∧ KB.C1 k = K.C1of N2 HOdat k) →
    (∀ k : Fin 3, ∀ τa T : ℝ, Window B.τ₁ τ' τa T →
      (∫ τ in τa..τa + T, XA B k τ) ≤ K.C0of N2 HOdat k + K.C1of N2 HOdat k * T) →
    ∀ τ ∈ Icc B.τ₁ τ', MemF1 B KB τ ∧
      ∀ k : ℕ, k = 1 ∨ k = 2 → ∀ τa T : ℝ, B.τ₁ ≤ τa → 0 ≤ T → τa + T ≤ τ →
        (∫ τ'' in τa..(τa + T), ∫ s in Real.log 28..Real.log 350,
            Real.exp (-(4 * s)) * (28 / Real.exp s) * sDer (k + 2) (B.vA τ'') s ^ 2)
          ≤ KB.C0 k + KB.C1 k * T
```

### lean/CWFlow/Hairclip/SA/Defs.lean:65
context: 15:open Set Real MeasureTheory intervalIntegral;19:namespace CWFlow.Hairclip.Step3.SA;
```lean
structure SAConsts where
  gp : Fin 3 → ℝ
  F2 : Fin 3 → ℝ
  Gh : Fin 3 → Fin 3 → ℝ
  kap : Fin 3 → Fin 3 → ℝ
  Dsrc : Fin 3 → ℝ
  Ds : Fin 3 → ℝ
```

### lean/CWFlow/Hairclip/ModM/E02Block.lean:44
context: 24:open Set MeasureTheory intervalIntegral;28:namespace CWFlow.Hairclip.E02S;37:end CWFlow.Hairclip.E02S;39:namespace CWFlow.Hairclip.ModM;41:open CWFlow.Hairclip.Step3 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS CWFlow.Hairclip.E02S;
```lean
structure ModHairNum (S : Shrinker) (D : SlowData) (B Bf : Finset ℝ) : Prop where
  num : NumMod S D modC e02C
  nl0 : NumNl0 S D modC
  /-- structural [hand] (the even extension of `f₃`) -/
  f3r : F3Reg D Bf
  e0m : NumModE0 S D modC
  numT : NumEIT S D B eiC
  f3c : Continuous D.f3
```

### lean/CWFlow/Hairclip/E02S/NumE0T.lean:251
context: 28:open Set MeasureTheory intervalIntegral;32:namespace CWFlow.Hairclip.E02S;34:open CWFlow.Hairclip.Step3 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS;36:variable (S : Shrinker) (D : SlowData);
```lean
structure NumE0T (C : E02C) : Prop where
  /-- `CFr_abc` (`cubic_E0fine_0.001_0.01_0.01.json`): core Taylor remainder, per region. -/
  cf : ∀ r : Fin 7, ∀ x ∈ Icc (cfLo r) (cfHi S r), ∀ α h0 h1 h2 : ℝ, |α| ≤ 1e-3 → |h0| ≤ 0.01 → |h1| ≤ 0.01 →
    |R3 S D 1 0 0 α x h0 h1 h2| ≤ 1 / 2 * cfSum C r h0 h1 h2
  /-- `ALIN_*` (`alin_E0_spec_0.001.json`, max over regions; core `σ ≤ 29`). -/
  alin : ∀ x ∈ Icc (0 : ℝ) S.xChi0, ∀ α : ℝ, |α| ≤ 1e-3 →
    (∀ h0 h1 : ℝ, |acoef S D 1 0 0 α x 0 0 * h0 ^ 2 + (acoef S D 1 0 0 α x 0 1 + acoef S D 1 0 0 α x 1 0) * (h0 * h1)
        + acoef S D 1 0 0 α x 1 1 * h1 ^ 2| ≤ C.ALIN_sq * |α| * (h0 ^ 2 + h1 ^ 2)) ∧
    |acoef S D 1 0 0 α x 0 2 + acoef S D 1 0 0 α x 2 0| ≤ C.ALIN_AB * |α| ∧
    |acoef S D 1 0 0 α x 1 2 + acoef S D 1 0 0 α x 2 1| ≤ C.ALIN_W1B * |α| ∧
    |acoef S D 1 0 0 α x 2 2| ≤ C.ALIN_BB * |α|
  /-- `C_DR_CORE` (core drift `α`-form). -/
  cdr : ∀ x ∈ Icc (0 : ℝ) S.xChi0, ∀ α : ℝ, |α| ≤ 2.5e-4 → |cdrAt S D 1 0 α x| ≤ C.C_DR_CORE * |α|
  /-- `M_STRIP_*` (weight `X = χ²`; `m₀₀ = |b₀₀| + |c_dr|`). -/
  mstrip : ∀ x ∈ Icc S.xChi0 S.xChi1, ∀ α : ℝ, |α| ≤ 2.5e-4 →
    |acoef S D (chiSq S 0 x) (chiSq S 1 x) (chiSq S 2 x) α x 0 0| + |cdrAt S D (chiSq S 0 x) (chiSq S 1 x) α x|
        ≤ C.M_STRIP_00 * |α| ∧
    |acoef S D (chiSq S 0 x) (chiSq S 1 x) (chiSq S 2 x) α x 0 1 + acoef S D (chiSq S 0 x) (chiSq S 1 x) (chiSq S 2 x) α x 1 0|
        ≤ C.M_STRIP_01 * |α| ∧
    |acoef S D (chiSq S 0 x) (chiSq S 1 x) (chiSq S 2 x) α x 0 2 + acoef S D (chiSq S 0 x) (chiSq S 1 x) (chiSq S 2 x) α x 2 0|
        ≤ C.M_STRIP_02 * |α| ∧
    |acoef S D (chiSq S 0 x) (chiSq S 1 x) (chiSq S 2 x) α x 1 1| ≤ C.M_STRIP_11 * |α| ∧
    |acoef S D (chiSq S 0 x) (chiSq S 1 x) (chiSq S 2 x) α x 1 2 + acoef S D (chiSq S 0 x) (chiSq S 1 x) (chiSq S 2 x) α x 2 1|
        ≤ C.M_STRIP_12 * |α| ∧
    |acoef S D (chiSq S 0 x) (chiSq S 1 x) (chiSq S 2 x) α x 2 2| ≤ C.M_STRIP_22 * |α|
  /-- `C3S_*` (strip cubic, weight `χ²`, all three jets in the box `0.02`). -/
  c3s : ∀ x ∈ Icc S.xChi0 S.xChi1, ∀ α h0 h1 h2 : ℝ, |α| ≤ 2.5e-4 → |h0| ≤ 0.02 → |h1| ≤ 0.02 → |h2| ≤ 0.02 →
    |R3 S D (chiSq S 0 x) (chiSq S 1 x) (chiSq S 2 x) α x h0 h1 h2|
      ≤ C.C3S_012 * |h1| * h2 ^ 2 + C.C3S_021 * h1 ^ 2 * |h2| + C.C3S_030 * |h1| ^ 3 + C.C3S_102 * |h0| * h2 ^ 2
        + C.C3S_111 * |h0| * |h1| * |h2| + C.C3S_120 * |h0| * h1 ^ 2 + C.C3S_201 * h0 ^ 2 * |h2|
        + C.C3S_210 * h0 ^ 2 * |h1| + C.C3S_300 * |h0| ^ 3
  /-- `AG_MIN`, `CD1`, `CD0`, `CA1`, `CA0`, `CB0` (`e0_strip_drift.py:16–20`; `ag = 1 − |k|(|u₀| + 0.02)`). -/
  drift : ∀ x ∈ Icc (0 : ℝ) S.xChi1, ∀ α : ℝ, |α| ≤ 2.5e-4 →
    C.AG_MIN ≤ 1 - |S.k x| * (|u0d D α x 0| + 0.02) ∧
    |S.q x| * |S.k x| / (4 * (1 - |S.k x| * (|u0d D α x 0| + 0.02)) ^ 2) ≤ C.CD1 ∧
    |S.q x| * |u0d D α x 1| * S.k x ^ 2 / (4 * (1 - |S.k x| * (|u0d D α x 0| + 0.02)) ^ 3) ≤ C.CD0 ∧
    |S.q x| / (1 - |S.k x| * (|u0d D α x 0| + 0.02)) ≤ C.CA1 ∧
    |S.q x| * |u0d D α x 1| * |S.k x| / (1 - |S.k x| * (|u0d D α x 0| + 0.02)) ^ 2 ≤ C.CA0 ∧
    |u0d D α x 1| * |S.k x| / (1 - |S.k x| * (|u0d D α x 0| + 0.02)) ^ 2 ≤ C.CB0
  /-- strip integrals and sups (`IR`, `IRW`, `RW`, `SRW`; `sup|χ′| = 35/48`). -/
  strip : (∫ x in S.xChi0..S.xChi1, rho x) ≤ C.IR ∧ (∫ x in S.xChi0..S.xChi1, rho x ^ 2 / wW x) ≤ C.IRW ^ 2 ∧
    (∀ x ∈ Icc S.xChi0 S.xChi1, rho x / wW x ≤ C.RW ∧ Real.sqrt (rho x / wW x) ≤ C.SRW) ∧
    ∀ x, |deriv S.chi x| ≤ 35 / 48
  /-- strip commutator (`SB`, `IA`, `SA`, `DS0 … DS3` = `sB`, `IA`, `sA`, `d3 … d0` of `run_coup.py`). -/
  comm : (∀ x ∈ Icc S.xChi0 S.xChi1, max (comAt S comB x) 0 * (rho x / wW x) ≤ C.SB) ∧
    (∫ x in S.xChi0..S.xChi1, max (comAt S comA x) 0 * rho x) ≤ C.IA ∧
    2 * (∫ x in S.xChi0..S.xChi1, max (comAt S comA x) 0 * rho x * PhiH x) ≤ C.SA ∧
    ∀ x ∈ Icc S.xChi0 S.xChi1,
      |comAt S comCoef3 x| * Real.sqrt (rho x / wW x) ≤ C.DS0 ∧ |comAt S comCoef2 x| * Real.sqrt (rho x / wW x) ≤ C.DS1 ∧
      |comAt S comCoef1 x| * Real.sqrt (rho x / wW x) ≤ C.DS2 ∧ |comAt S comCoef0 x| * Real.sqrt (rho x / wW x) ≤ C.DS3
```

### lean/CWFlow/Hairclip/E02S/NumE0T.lean:308
context: 28:open Set MeasureTheory intervalIntegral;32:namespace CWFlow.Hairclip.E02S;34:open CWFlow.Hairclip.Step3 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS;36:variable (S : Shrinker) (D : SlowData);
```lean
structure NumE0N (C : E02C) : Prop where
  /-- `‖y₁g_A + y₂g_B‖_ρ ≤ GABN|y|` (operator norm, `gram7_g3.json`). -/
  gabn : ∀ y1 y2 : ℝ, nrm S (fun x => y1 * gA S D x + y2 * gB S D x) ≤ C.GABN * Real.sqrt (y1 ^ 2 + y2 ^ 2)
  /-- `‖χĥ₂‖_ρ ≤ NH2R` (`e2_consts.json`). -/
  nh2r : nrm S (fun x => S.chi x * D.h2 x) ≤ C.NH2R
  /-- `‖χ(A₁(u₀) + αg_A)‖_ρ ≤ RA2·α²` (`e0_strip_drift.py:21`). -/
  ra2 : ∀ α : ℝ, |α| ≤ 2.5e-4 →
    nrm S (fun x => S.chi x * A1 (S.k x) (S.q x) (u0 D α x) (deriv (u0 D α) x) + α * gA S D x) ≤ C.RA2 * α ^ 2
  /-- `‖χ(B₁(u₀) − αg_B)‖_ρ ≤ RB2·α²` (`e0_strip_drift.py:22`; `|cos θ| ≤ 1` there). -/
  rb2 : ∀ α : ℝ, |α| ≤ 2.5e-4 →
    nrm S (fun x => S.chi x * B1 (S.k x) (cosTh S x) (u0 D α x) (deriv (u0 D α) x) - α * gB S D x) ≤ C.RB2 * α ^ 2
```

### lean/CWFlow/Hairclip/ModM/Statement.lean:201
context: 25:open Set MeasureTheory intervalIntegral;29:namespace CWFlow.Hairclip.ModM;31:open CWFlow.Hairclip.Step3 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS CWFlow.Hairclip.E02S;33:variable (S : Shrinker) (D : SlowData);
```lean
def NlPair (C : ModC) (B : Finset ℝ) : Prop :=
  ∀ (α : ℝ) (w : ℝ → ℝ) (S0 S1 S2 S3 : ℝ), EIReg D B w → E02Tip w → Constraints S D w →
    NlBox S α w S0 S1 S2 S3 →
    NlPairV C (gvOf S D (0, 0, 0)) (msOf S D α 0 0 0 w S0 S1 S2 S3)
```

### lean/CWFlow/Hairclip/Flux2/Consts.lean:21
context: 14:open Set;18:namespace CWFlow.Hairclip.Flux2;
```lean
structure Flux2Consts where
  lam1 : ℝ
  lam2 : ℝ
  x3 : ℝ
  d110 : ℝ
  a3 : ℝ
  N0bar : ℝ
  N1bar : ℝ
  N2bar : ℝ
  W57 : ℝ
  n3c : ℝ
  n3s : ℝ
  n4c : ℝ
  n4s : ℝ
  sig2c : ℝ
  sig2s : ℝ
  K0bar : ℝ
  Dpt : ℝ
  Xpt : ℝ
  K2pt : ℝ
  Cpp : ℝ
  Spp : ℝ
  s : ℝ
  Cp : ℝ
  Sp : ℝ
```

### lean/CWFlow/Hairclip/EIS/Hyp.lean:56
context: 24:open Set MeasureTheory intervalIntegral;28:namespace CWFlow.Hairclip.EIS;30:open CWFlow.Hairclip.Step3 CWFlow.Hairclip.K6 CWFlow.Hairclip.GraphOp;
```lean
structure EIBox (S : Shrinker) (α : ℝ) (w : ℝ → ℝ) : Prop where
  /-- (B-a) table level -/
  Ba : |α| ≤ 2.5e-4
  /-- (B-b) IR jet box -/
  Bb : ∀ x ∈ Icc xIR0 xIR1, |w x| ≤ 1e-3 ∧ |deriv w x| ≤ 1e-3
  /-- (B-c) -/
  Bc : ∀ x ∈ Icc xIR1 xOR1, |deriv w x| ≤ 0.02
  /-- (B-d) -/
  Bd : (∀ x ∈ Icc xIR1 26, |w x| ≤ 0.02) ∧ ∀ x ∈ Icc 26 xOR1, |w x| ≤ 1 / 2
  /-- (B-f) the modulation validity box (WP-9 `ValidityBox`: `|α| ≤ 5·10⁻⁴`, `A, W₁ ≤ 10⁻³`, strip sups `≤ 0.02`) -/
  Bf : ValidityBox S α w
```

### lean/CWFlow/Hairclip/EIS/Hyp.lean:33
context: 24:open Set MeasureTheory intervalIntegral;28:namespace CWFlow.Hairclip.EIS;30:open CWFlow.Hairclip.Step3 CWFlow.Hairclip.K6 CWFlow.Hairclip.GraphOp;
```lean
structure EIReg (D : SlowData) (B : Finset ℝ) (w : ℝ → ℝ) : Prop where
  w4 : ContDiffOn ℝ 4 w (Ioo (-1) 61)
  w5 : ∀ x ∈ Ioo (-1 : ℝ) 61, x ∉ B → ContDiffAt ℝ 5 w x
  w5b : ∃ M : ℝ, ∀ x ∈ Icc (0 : ℝ) 60, x ∉ B → |iteratedDeriv 5 w x| ≤ M
  s5 : ∀ x ∈ Ioo (-1 : ℝ) 61, x ∉ B → ContDiffAt ℝ 5 D.psi3 x ∧ ContDiffAt ℝ 5 D.h2 x
  s5b : ∃ M : ℝ, ∀ x ∈ Icc (0 : ℝ) 60, x ∉ B → |iteratedDeriv 5 D.psi3 x| ≤ M ∧ |iteratedDeriv 5 D.h2 x| ≤ M
  zB : xIR0 ∈ B ∧ xIR1 ∈ B ∧ xOR0 ∈ B ∧ xOR1 ∈ B
  /-- even class (`ei:36`): odd derivatives vanish at the tip (needed by the `ρ`-interpolation, WP-21d). -/
  even : deriv w 0 = 0 ∧ iteratedDeriv 3 w 0 = 0
```

### lean/CWFlow/Hairclip/P3/P3Statement.lean:92
context: 31:open Set Real Filter Topology;32:open scoped ContDiff;36:namespace CWFlow.Hairclip.P3;
```lean
def P3_corA_statement : Prop :=
  ∀ (X t0 T K₂ K₃ : ℝ) (h : ℝ × ℝ → ℝ), 0 < X → t0 < T →
    ContDiffOn ℝ ∞ h (Ico t0 T ×ˢ Icc (-X) X) →
    (∀ t ∈ Ico t0 T, ∀ x ∈ Icc (-X) X,
      dth t0 T h t x = -derivWithin (fun y => (gv (-X) X h t y)⁻¹ *
        derivWithin (fun z => kap (-X) X h t z) (Icc (-X) X) y) (Icc (-X) X) x) →
    (∀ t ∈ Ico t0 T, ∀ x ∈ Icc (-X) X, |dxk (-X) X h 1 t x| ≤ 1 / 4) →
    (∀ t ∈ Ico t0 T, ∀ x ∈ Icc (-X) X, |dxk (-X) X h 2 t x| ≤ K₂) →
    (∀ t ∈ Ico t0 T, ∫ x in (-X)..X, dxk (-X) X h 3 t x ^ 2 ≤ K₃ ^ 2) →
    P3Hyp (-X) X t0 T (1 / 4) K₂ (2 * K₃ ^ 2 + 9 / 4 * X * K₂ ^ 4) h
```

### lean/CWFlow/Hairclip/U1P/U1DVStatement.lean:43
context: 18:open Set Filter Topology;19:open scoped ContDiff;23:namespace CWFlow.Hairclip.U1P;25:open CWFlow.Curve CWFlow.Hairclip Step3 U1;
```lean
def U1dV_statement : Prop :=
  ∀ (S : Shrinker) (D : SlowData) (I : Set ℝ) (γ : ℝ × ℝ → ℂ) (θtip : ℝ),
    IsCDF I γ → 3 / 2 ≤ S.k 0 → ‖S.Γ 0‖ ≤ 3 →
  ∀ (𝒪 : Set P4) (Aa Ab Aβ : P4 → ℝ), IsOpen 𝒪 →
    ContDiffOn ℝ ∞ Aa 𝒪 → ContDiffOn ℝ ∞ Ab 𝒪 → ContDiffOn ℝ ∞ Aβ 𝒪 →
  ∀ (t lam xi α : ℝ → ℝ) (τ₁ τ' : ℝ) (Yt : ℝ → ℝ), τ₁ < τ' →
    ContinuousOn Yt (Icc τ₁ τ') → (∀ τ ∈ Icc τ₁ τ', 184 < Yt τ) →
    (∀ τ ∈ Icc τ₁ τ', K5.framePt4 t lam xi α τ ∈ 𝒪 ∧ t τ ∈ I ∧ 0 < lam τ ∧
      HasDerivWithinAt t (lam τ ^ 4) (Icc τ₁ τ') τ ∧
      HasDerivWithinAt lam (-(1 / 4 - Aa (K5.framePt4 t lam xi α τ)) * lam τ) (Icc τ₁ τ') τ ∧
      HasDerivWithinAt xi (-(lam τ * Ab (K5.framePt4 t lam xi α τ))) (Icc τ₁ τ') τ ∧
      HasDerivWithinAt α (D.lamt * α τ + Aβ (K5.framePt4 t lam xi α τ)) (Icc τ₁ τ') τ) →
    (∀ τ ∈ Icc τ₁ τ', ∃ u θ h ϑ : ℝ → ℝ,
      GRayAt S (FramePt.curve ⟨t τ, lam τ, xi τ, α τ⟩ γ) θtip (Yt τ) u θ h ϑ) →
      ∃ (W : Set (ℝ × ℝ)) (Θr H : ℝ × ℝ → ℝ), U1dVConcl S γ θtip t lam xi α τ₁ τ' Yt W Θr H
```

### lean/CWFlow/Hairclip/M1Regions.lean:42
context: 30:open Set Function Filter MeasureTheory;31:open scoped Topology Real ContDiff;35:namespace CWFlow.Hairclip.M1;37:open CWFlow.Curve CWFlow.Hairclip.Step3;
```lean
structure FarCover (S : Shrinker) (c cphys : ℝ → ℂ) (h : ℝ → ℝ) (Y₀ Y₁ R Cray Kfar : ℝ) : Prop where
  Y₀_nonneg : 0 ≤ Y₀
  h_contDiffOn : ContDiffOn ℝ 1 h (Icc Y₀ Y₁)
  slope : ∀ y ∈ Icc Y₀ Y₁, |derivWithin h (Icc Y₀ Y₁) y| ≤ 1 / 2
  anchor : |h Y₀| ≤ 65
  cover : ∀ θ, R ≤ ‖c θ‖ →
    (∃ y ∈ Icc Y₀ Y₁, c θ = S.rayPt y (h y) ∧ |curv c θ| ≤ Cray / y) ∨ |curv cphys θ| ≤ Kfar
```

### lean/CWFlow/Hairclip/M1Regions.lean:144
context: 30:open Set Function Filter MeasureTheory;31:open scoped Topology Real ContDiff;35:namespace CWFlow.Hairclip.M1;37:open CWFlow.Curve CWFlow.Hairclip.Step3;
```lean
def EnergyRegions (c0 : ℝ → ℂ) (ℓ Etip Crest Kfar L₁ : ℝ) : Prop :=
  ∃ a b : ℝ, a ≤ b ∧ b ≤ a + 2 * π ∧ (∫ θ in a..b, curv c0 θ ^ 2 * ‖deriv c0 θ‖) ≤ Etip / ℓ ∧
    (∀ θ ∈ Icc b (a + 2 * π), |curv c0 θ| ≤ Crest / ℓ + Kfar) ∧ (∫ θ in (0 : ℝ)..2 * π, ‖deriv c0 θ‖) ≤ L₁
```

### lean/CWFlow/Hairclip/Defs2Families.lean:167
context: 32:open Set Real;36:namespace CWFlow.Hairclip;38:namespace Step3;40:open Gauge (Cyl GraphArc graphFn);41:open LemmaO (dx HypA HypI);
```lean
def H5 (γ : ℝ × ℝ → ℂ) (t₁ lam1 : ℝ) (ϑ₁ : ℝ → ℝ) (θend : ℝ) : Prop :=
  OHandOff coneFam γ t₁ lam1 (coneCentres ϑ₁) ∧ OHandOff farFam γ t₁ lam1 (farCentres ϑ₁ θend)
```

### lean/CWFlow/Hairclip/Defs2Families.lean:171
context: 32:open Set Real;36:namespace CWFlow.Hairclip;38:namespace Step3;40:open Gauge (Cyl GraphArc graphFn);41:open LemmaO (dx HypA HypI);
```lean
def B4 (γ : ℝ × ℝ → ℂ) (t₁ lam1 : ℝ) (ϑ₁ : ℝ → ℝ) (θend : ℝ) (t : ℝ) : Prop :=
  OApriori coneFam γ t₁ lam1 (coneCentres ϑ₁) t ∧ OApriori farFam γ t₁ lam1 (farCentres ϑ₁ θend) t
```

### lean/CWFlow/Hairclip/Defs2Families.lean:176
context: 32:open Set Real;36:namespace CWFlow.Hairclip;38:namespace Step3;40:open Gauge (Cyl GraphArc graphFn);41:open LemmaO (dx HypA HypI);
```lean
def OMembersAt (γ : ℝ × ℝ → ℂ) (t₁ lam1 : ℝ) (ϑ₁ : ℝ → ℝ) (θend : ℝ) (t : ℝ) : Prop :=
  OGraph coneFam γ t₁ lam1 (coneCentres ϑ₁) t ∧ OGraph farFam γ t₁ lam1 (farCentres ϑ₁ θend) t
```

### lean/CWFlow/Hairclip/DefsChart.lean:77
context: 24:open Set Filter Topology;28:namespace CWFlow.Hairclip;30:namespace Step3;
```lean
def GSWith (S : Shrinker) (c : ℝ → ℂ) (θ₀ X c₁ c₂ : ℝ) : Prop :=
  ∃ u θ : ℝ → ℝ, IsTipChart S c X u θ ∧ θ 0 = θ₀ ∧
    (∀ x ∈ Icc (-X) X, |S.k x * u x| ≤ c₁) ∧
    (∀ x ∈ Icc (-X) X, |derivWithin u (Icc (-X) X) x| ≤ c₂)
```

### lean/CWFlow/Hairclip/DefsChart.lean:96
context: 24:open Set Filter Topology;28:namespace CWFlow.Hairclip;30:namespace Step3;
```lean
def GSat (S : Shrinker) (γ : ℝ × ℝ → ℂ) (θ₀ : ℝ) (P : FramePt) : Prop := GS S (P.curve γ) θ₀
```


---------------------------------------------------------------------------------------------------------------------
## F. Existing partial top-level assembly files

No file named `HairclipMain`, `Step3Close`, or containing `hairclip_blowup`/`Step3Close` exists under `lean/CWFlow` (VERIFIED by grep).
Candidates that compose pieces:
* `Hairclip/Zone3/Assemble.lean` (505 l., unbuilt): `m1Inputs_of_BS` = `M1.endgame_of_BS ∘ buildM1Inputs_of_BS`; the most downstream
  assembly in the tree. Takes `BS` on all of `modDom`, `FrameLaw`, `P2cEnd`, `Zone3M1Hyp` as hypotheses.
* `Hairclip/M1Assemble.lean` (179 l.): `trappedL_of_BS`, `endgame_of_BS` — M1 endgame from BS-shaped hypotheses (module doc lists the open hypotheses).
* `HairclipGlue/C1Main.lean` (121 l., heavy, unbuilt): Γ₀ → circle flow → `IsMaximalCDF`, `MaxCDF`, `SymAbout`, `H6` at t₁.
* `HairclipGlue/OfFlow.lean` (112 l.): `endgame_via_core` (heavy endgame re-proved from light core); shows how light↔heavy statements correspond.
* `Hairclip/Cells/BSBridge.lean` (147 l.): reduces `BootstrapHyp.first_touch` (in Step3 form) to `cells_B1_statement` + `TrajObligation`.
* `Hairclip/Bootstrap.lean` (147 l.): abstract closure; has a non-vacuity `example` with trivial data (shows how to build a `BootstrapHyp`).
* `Hairclip/ModM/ContSetComplete.lean` (909 l., unbuilt): ContSet for `BmodM`, meant to feed `U1P.modulation_bc` (doc :849 says "directly matching").
* `Hairclip/U1P/U1Main.lean` (197 l.): `U1X_holds`, `eiReg_of_U1ConclX`, `sa_u_smooth_of_U1Concl`, `sa_w_eq_of_U1Concl` — bridges U‑1 to `EIReg`/`SAHypT`.
* `Hairclip/All6.lean` (12 l.): aggregator only (no theorems). `ModM/Assemble.lean`, `ModM/Final.lean` are generated algebra for the modulation bounds, not top-level.

---------------------------------------------------------------------------------------------------------------------
## Gaps and mismatches

Legend: [V] verified by reading; [I] inferred.

### G.1 Wiring step 1: C1Main + Tstar_gt + H6 + symAbout + maxCDF
* `exists_maximal_from_gamma0` needs `hcl : closureInt b2 = 0`; source: `exists_b2_closure_zero hsign` → `⟨b2, hb2, hcl⟩`. `hsign` (the
  `closureInt` sign bracket, an integral of 3,761 sine modes) must be a Cert4 hypothesis; nothing in Lean proves it. [V]
* Outputs match the consumers literally: `MaxCDF Tstar (fun q => Φ q.1 (Circle.exp q.2))` is exactly the `hγ : MaxCDF Tmax γ` of
  `endgame_of_BS`/`Tstar_gt_of_bendingEnergy_bdd` with `γ := fun q => Φ q.1 (Circle.exp q.2)`. [V]
* `Tstar_gt_of_bendingEnergy_bdd` needs `hbdd` (bending-energy bound on `[t₀, t_end]`): no Lean producer — Cert4 (P1/P2 validated evolution). [V]
* `H6_at_time_of_maximal` gives `Step3.H6 (fun θ => Φ t₁ (Circle.exp θ)) 0`; its only consumer is `HandOffWith.h6`, and **nothing downstream
  (modulation_bc, bootstrap, endgame_of_BS, buildM1Inputs) consumes `HandOff`/`HandOffWith`**. So the H6 discharge is decorative unless
  Cert4 is phrased as `HandOffWith` minus `h6`. [V]
* `SymAbout` is only exported on `Ioo 0 T` for each real `T` with `ofReal T < Tstar`; `modulation_bc`/`contSet_BmodM_Iend` need
  `SymAbout (Iend t₀ Tend) γ θtip` and `IsCDF (Iend t₀ Tend) γ` with `Tend : EReal`. For `Tstar < ⊤`, `Iend 0 (Tstar.toReal : EReal)` and
  `Ioo 0 Tstar.toReal` are equal sets but `MaxCDF.cdf` gives `IsCDF (Ioo 0 T)` only for `ofReal T ≤ Tstar` (OK at `T = Tstar.toReal`); SymAbout is
  only given for `ofReal T < Tstar` (strict) — need to glue/union. For `Tstar = ⊤` you need `IsCDF` on `(0, ∞)`: **no IsCDF union/mono
  lemma exists** (only `IsCDF.curv_sq_le`). New lemma required (or case split, or restrict to `Tend := (T:EReal)` for a fixed finite `T`, which
  then breaks the `P2cEnd`/`Tend = Tmax` identification). [V for absence; I for fix]

### G.2 Wiring step 2: modulation_bc + contSet_BmodM_Iend
* `modulation_bc` does NOT return `P2cEnd` (handoff claim is wrong). It returns `τm : EReal`, `P : ℝ → P4` with **one-sided**
  `HasDerivWithinAt P (modField …) (Ici τ₁) τ`, and a conditional end-behaviour clause in `EReal`. [V] ContSetMod.lean:95–107
* Consumers want `B : BSData` (`B.P : ℝ → FramePt`, plus `a b u θ h ϑ ϑ₁ θend`), `Dm : ℝ≥0∞` with `modDom B.τ₁ Dm`, `FrameLaw B τ`
  (**two-sided `HasDerivAt`**) on all of `modDom` including `τ = τ₁`, and `P2cEnd B.τ₁ Dm (tOf B) Tmax`. **No theorem in the tree produces
  `Step3.FrameLaw`** (grep: only consumers). [V] At `τ₁` a two-sided derivative cannot come from `HasDerivWithinAt … (Ici τ₁)`; you must
  define `B.P` on `τ < τ₁` by an extension (e.g. affine `P₁ + (τ-τ₁)•modField P₁`) and prove `HasDerivAt` by gluing left/right derivatives. [I]
  `B.a := fun τ => AMod S D γ 0 (P τ) 0`, `B.b := fun τ => AMod … 1` — matches `FrameLaw.lam_deriv` via `modField_lam` (rfl); the ξ component
  needs a `modField` ξ-projection lemma (not found; `Lift.frameField` not opened). [I]
* `P2cEnd` needs: `Dm := ENNReal.ofReal (τr - τ₁)` (or ⊤) from `τm : EReal`; then from `Tendsto (fun τ => ((P τ).1 : EReal)) (𝓝[<] τr) (𝓝 Tend)`
  derive `physEnd τ₁ Dm (tOf B) = Tmax` (`⨆` over `modDom` of `ENNReal.ofReal (t τ)`, ENNReal) — requires monotonicity of `t` and an
  EReal↔ENNReal conversion with `Tend` identified with `Tmax`. No lemma exists. [V for absence]
* To even fire the end clause, need `∀ τ ∈ Ico τ₁ τr, P τ ∈ BmodM S D (Iend t₀ Tend) γ θtip Λbar`, i.e. per τ: `BmodSet` membership (GSat at
  `toFP (P τ)`, ValidityBox of `wOf … (gsU …)`, `LamOf … ≤ Λbar`), `0 < λ`, `t ∈ Iend`, `cMod = 0` (from modulation_bc), and `CoreBoxes`
  (`E0Box`, `JetBox16`, `d1core` on `[16.25, xChi0]`, `EBox`). BS gives B1c (`B1cBox`) which has no `JetBox16`/`H8Box` (needs `B1cBox16`,
  E02S/B1c16.lean); `EBox` via `ModM.ebox_of` needs `H8Box`+`JetBox16`. Also BS is phrased with `B.uAt τ` / `B.w D τ`, while BmodM uses
  `gsU S γ θtip (toFP P)` / `wAt` — needs a `gsU = B.uAt` identification (tip-chart uniqueness, `Step3.tipChart_unique`). And `LamOf ≤ Λbar`
  needs `Λbar ≥ sup_τ (Lbar τ + twoC)` (U1P/Misc.lean doc: "WP-22/28 obligation, not checked") together with `Λbar ≤ epsE * Bbar ^ 2`. [V/I]
* `contSet_BmodM_Iend.hreg : ∀ P ∈ BmodM …, EIReg … (wAt … P) ∧ E02Tip (wAt … P)` quantifies over **all** frame points of the set, not the path.
  Producers found only along a U‑1 path (`eiReg_of_U1ConclX`). Must be a hypothesis or a new fixed-P regularity lemma. [V]
* `modulation_bc.hP₁ : P₁ ∈ OMod …` and `hc : ∀ j, cMod … j P₁ = 0`: no producer from the hand-off (HandOffWith has `Constraints S D (wOf D P₁.alpha u)`
  with a chart witness `u`, not `cMod` at `toFP P₁` with `gsU`). Cert4 hypothesis or new lemma (`subM_holds` would give OMod if `P₁ ∈ BmodM`). [V/I]
* `ModNum S D B` needs `NumMod`, `NumSpectral`, `NumE0T`, `NumE0N`, `NlPair` (derivable via `nlPair_of_modC2` from `NumNl0`, `F3Reg D Bf`,
  `NumE0T`, `NlIntGam S D`), `SigmaTipBox S`, `Continuous D.f3` (= `D.f3_cont` of SlowData6), `0 < e02C.AG_MIN`, `NumEIT`; `arith` = `modArith_hair`. [V]

### G.3 Wiring step 3: bootstrap_closure on [τ₁, τm)
* `bootstrap_closure` is abstract over `BootstrapData ι`; **no instantiation with the Step3 members exists**. [V] You must construct
  `D : BootstrapData ι` (`Reg := MemReg S γ θ₀ B`, `Late := MemLate B K`, `NoGap := MemNoGap S D B K`, and encode `MemScalar` as finitely many
  real functions `Q i` with continuity on `[τ₁, σ]` under Reg — the members B1c, B2′, B3U(b,c), B4 are ∀-sup statements and structures, not
  `Q i τ ≤ c i`; this encoding is entirely missing) and then prove `D.BS σ ↔ Step3.BS … σ` (order of conjuncts differs: abstract
  `Mem = (Reg ∧ (∀ i, Q ≤ c) ∧ Late) ∧ NoGap` vs `Step3.Mem = Reg ∧ Scalar ∧ Late ∧ NoGap`). [V/I]
* Every `BootstrapHyp` field except `first_touch` and `gap` lacks a producer: `start`, `init_reg`, `init_gap`, `init_late`, `improve`,
  `reg_closed`, `reg_open`, `cont`, `late_closed`, `late_open`. Partial contributors: `lemmaU_closure` (MemB3Ubc only genuinely; MemB3Ua/UFine are
  restated hypotheses), `SA_F1_holds` (MemF1 from window bounds), `memB4_closure_of_bs` (strict OBounds = improvement data for B4),
  `SA_theorem_holdsT` (needs `SAHypT` — 28 state fields), GS lemmas (`GSUnique.lean`, not wired). [V absence by grep of field names; I for "partial"]
* `first_touch` via `firstTouch_of_cells` needs `hB1 : cells_B1_statement A15.table` (= `cells_B1_A15`), `tableCheck_A15`, `CellsCert totS A15.table`
  (Cert3, universal over all states), `totS_jointScaling`, and **`TrajObligation S D γ θ₀ B K τmod A15.table totS` — no producer** (only a toy in
  Cells/Sanity.lean). [V] `TrajHyp.energy` (integrated `Λ(t)−Λ(t₀) ≤ 2∫(totS + F0 − s + φ)`) is not produced by `pairings_le_totS` (pointwise
  bound on the pairings `pairE0 + εpairE2 + μ(pair0 + ε_I pair2)` by `totS + μ(K0OR + ε_I K2OR)`); the energy identity linking `dΛ/dτ` to the pairings
  and the absorption of `K0OR/K2OR` via Flux2's `I3p` into `−s + φ` are missing glue. [V for absence of TrajHyp producers; I for the exact missing step]
* `TrajHyp.flux_win/φ_*/s_pos/Sp_le/Cp_*` come from `trajHyp_flux_fields` provided `Flux2Standing S D τ₁ σ B.alpha B.a B.b w` with
  `w τ = B.w D τ` (Flux2 uses `U1P.wSl D α uC` via `flux2Standing_of_U1c`; identification needs `sa_w_eq_of_U1Concl`-type lemma), `EIBox` per τ
  (B1c→EIBox not found), and `NumFlux2` (Cert3). `Cp_le` target `(A15.table.twoC : ℝ)` vs produced `(Cells.AEq.twoC : ℝ)`: defeq by unfolding. [V/I]
* `TrajHyp.init_L/init_al` need `Λ(τ₁) ≤ (5e-8)^2`, `|α(τ₁)| ≤ 1.5e-4` — Cert4 (`handoff_fits` only compares rationals). [V]
* `K` must be `bsConsts A15.table B.τ₁ K₀` throughout, since `firstTouch_of_cells` concludes `MemNoGap S D B (bsConsts T B.τ₁ K) τ`. [V]
* Circularity: `memB4_closure_of_bs` takes `hB4 : ∀ τ ∈ Icc B.τ₁ τ', MemB4 γ B τ` and returns `MemB4 γ B τ'` *from `hB4 τ'`* (Assemble.lean:377, 381):
  it cannot close B4; only its OBounds/strict margins are new. [V]
* Conclusion domain mismatch: bootstrap gives `BS τ'` for each real `τ' < τmod : WithTop ℝ`; consumers want `∀ τ ∈ modDom B.τ₁ Dm, Mem …`
  with `Dm : ℝ≥0∞` and `modulation_bc` gives `τm : EReal`. Three different "end of interval" types (EReal / WithTop ℝ / ℝ≥0∞) need conversion lemmas. [V]

### G.4 Wiring step 4: buildM1Inputs_of_BS + endgame_of_BS
* `buildM1Inputs_of_BS` output `M1Inputs S γ θ₀ B Dm Etip Crest Cray Kfar L₁` matches `endgame_of_BS.hI` literally. [V]
* `endgame_of_BS` / `buildM1Inputs_of_BS` hypotheses without a producer in the tree:
  `hN : Hairclip.Num.TipS S` (Cert1), `hFL : ∀ τ ∈ modDom, FrameLaw B τ` (see G.2), `hlam` (λ>0; follows from `OMod ⊆ {λ>0}` via `OGS` [I]),
  `hBS : ∀ τ ∈ modDom, Mem …` (bootstrap, G.3), `hZ : Zone3M1Hyp` (gs2 = GS‑2 strict improvement, `far_cover`, `EnergyRegions` — all analytic,
  no producers), `hin : ∀ τ ∈ modDom, ofReal (tOf B τ) < Tmax` (from `P τ ∈ OMod` ⇒ `t ∈ Iend 0 Tend` + `Tend ↔ Tmax` conversion [I]),
  `hP2c` (G.2), `ht1 : 0 < B.t1` and `hl1 : B.lam1 ≤ 6.75e-5` (Cert4), `hE hCr hC hK` (sign side conditions; trivial if constants chosen ≥ 0). [V]
* `endgame_of_BS` concludes the LIGHT `EndgameConclusionL` (no `not_extendable`); `endgame_via_core` (heavy, with `not_extendable`) needs a
  heavy `Trapped`, for which there is no producer and no `TrappedL → Trapped` glue. Derive `not_extendable` from `IsMaximalCDF.maximal` + `T_eq`
  as in OfFlow.lean:79–82 if wanted. [V]

### G.5 modulation_bc / bootstrap_closure hypotheses summary (no producer found)
* `modulation_bc`: `hγ : IsCDF (Iend t₀ Tend) γ` (no union lemma when Tstar = ⊤), `hsym : SymAbout (Iend t₀ Tend) γ θtip` (same), `htip : SigmaTipBox S`
  (Cert1), `hP₁`, `hc` (Cert4/new lemma). For the end clause: `ContSet` (from `contSet_BmodM_Iend`, whose `hreg`, `hB0`, `hΛ`, `N : ModNum` are Cert/new),
  `τm = τr`, path-in-`BmodM` (G.2).
* `bootstrap_closure`: an entire `BootstrapData ι` + `BootstrapHyp` instance (G.3) — the single largest missing piece; it is not "wire
  existing lemmas", it is the step-3 closure proof itself (Reg = GS/G open/closed, U‑1 continuity of every scalar member, improvement table).

### G.6 Other mismatches / risks
* `Hairclip.Num.TipS` is in the ROOT namespace `Hairclip.Num`; inside `namespace CWFlow` the name `Hairclip.Num.TipS` resolves only if no
  `CWFlow.Hairclip.Num` exists (none found; `Numerics.lean` also uses root `Hairclip.Num`). Write `_root_.Hairclip.Num.TipS` to be safe. [V/I]
* `SlowData` layering: `lemmaU_closure` needs `U1.SlowData5`; `contSet_BmodM_Iend` needs `SlowData5`; `modulation_bc` needs `U1P.SlowData6`;
  members/endgame use `Step3.SlowData`. Use one `D6 : U1P.SlowData6` and pass `D6.toSlowData5`, `D6.toSlowData` consistently. [I]
* Unbuilt modules on the path (per handoff, not checked by me): TotS, TotSMono, LemmaU/Closure, Zone3/Assemble, ModM/ContSetComplete,
  Sonnet/RampBoxProof, HairclipGlue/{OfFlow,SymInst,C1Main}. Any signature may still change during tactic repair.
* `lemmaU_closure` silently discards `SA_theorem_holdsT hN1 hN2` and `hU1dV` (`have _ := …`, Closure.lean:253–254) and returns its own hypotheses
  (`hLU.energy_crude`, `hLU.energy_fine`): the "closure" adds no mathematical content for B3U(a)/U‑fine. Same pattern in `LemmaWStep2Hyp.ray_to_cyl`
  (= conclusion of `ufineStrip_of_ufine`) and `Zone3GeomHyp` (= the transfer inequalities `h6GeomDrift_holds` should establish). A certificate
  auditor will see these as analytic obligations, not numerics. [V]
* `p1_uniqueness` has no consumer on the path. [V by grep of its name: only Uniqueness.lean]
