# DESIGN1 — next Lean work packages: chart block, `TrajObligation` producer, `FluxTraj`, re-tune edits

2026-12-08 (Fable). Repo `C:\Users\micahw\hairclip` (`/mnt/c/Users/micahw/hairclip`), main = fa9efc4. Read-only
design; no Lean compiled. Python tools in `tools/` (exact rationals, < 100 MB).
Tags: **[read]** = I read the Lean declaration; **[calc]** = exact-rational check in `tools/`; **[est]** = estimate;
**[check]** = the implementer must confirm before relying on it.
Paths are relative to `lean/CWFlow/Hairclip/` unless they start with another root. Texts: `fix27_texts_v44/`.

## 0. Decisions in this design (read first)

| # | Decision | Why |
|---|---|---|
| D1 | **BeBox route = nested first touch with `improve_statement` (audit R1).** New antecedent row `Be0` (`|w′| ≤ 0.0153` on `[34.25, 60]`), new intermediate target `TrajObligationJB`; chain `TrajObligationJB → (BeBoxInduction, uses improve) → TrajObligationJ → (JetInduction, compiled) → TrajObligation`. Needs only the **crude** level-0 tip↔ray transfer (existing `tip_ray_key` + `ArmCoreS`), not the sharp chart. | No baseline change; margin `c′ + 7.2e-4 < 1` [calc]. |
| D2 | **One window chart.** On each window `[τ₁, σ]`, `σ > τ₁`, take the U-1 chart `uC` of `U1X_holds` once and use the slice `wSl D α uC τ` as the regular representative everywhere (joins, boxes, modulation, flux). | The slice is `EIReg` (`eiReg_of_U1ConclX`), smooth on `[57, 60]`, and it is the object `U1cConcl`/`U1cKConcl` speak about. **No congruence of `K0OR`/`K2OR` is needed**; step (ii) shrinks to `Lam`, `normsOf` and the boxes. |
| D3 | **`FluxTraj` is a per-trajectory `structure` in a new leaf file**, and the flux producer enters `TrajCanon` through a named interface `FluxObligation`. `TrajCanon` and `EndgameCanon3` can be compiled before the flux analysis exists. | Flux data is 3–5k lines and sits on the sharp chart block; it must not block the rest. |
| D4 | **Sharp chart = Lean-proved exact identity (generated staged algebra) + one fixed-number premise `ChartNum S D`** (pure real quantification over jets; certificate = `n1_chart` + `chart4_shell`). The crude transfer (BeBox) is separate and first. | The committed consumers (`RampChartC`, `CoreChartT`) hard-code the certified literals with 1e-9 pads; triangle-inequality majorants in Lean cannot reach them. |
| D5 | **Re-tune: SA side in NEW files, LemmaU/Glue side in place, K6 untouched.** | `SA/Consts.lean` has 225 importers incl. 3 heavy modules, `SA/Statement.lean` 222, `K6/NumericsK6.lean` 143 [calc, `tools/rdeps.py`]. Nothing outside `SAProof/Leaf*` consumes `N2sup`/`Ehdisp` [read]. |
| D6 | **`bsC′` loosened to `(.b1c 0.9, .f2 0.5, .b2core 0.6, .b2E j ↦ K.Eh j, .b3bc 0.52)`**, in the same edit batch as the re-tune literals. `b3bc_strict_crude` is kept and set to ratio **0.52** (it then proves the `.b3bc` part of `improve` from U-crude alone). | Only `c′ < c` is used (`bs_gap`); 0.51 fails after the re-tune (`hf1`: 0.265672 > 0.2652), 0.52 has room ×1.018. |
| D7 | `K₀`, `T`, `totS` instantiated in a new leaf `Glue/HairConsts.lean`; `NumU` is a generated structure owned by the Lemma U design (placeholder def here). | Makes the four open targets concrete. |

Two findings that correct inputs I was given:
1. **`LITERAL_TABLE.md` is not complete** (§5.2): it misses the `score_le` witnesses of `SAProof/Leaf.lean`
   (`S1_Ehdisp_le`, `S1_2Ehdisp_le` fail with the new `Ê₂`, shortfall 2.5e-5 relative [calc]) and the `Ab`/`w`
   square-root witnesses of `eh_box_sup` in `SAProof/LeafBox.lean`.
2. **The flux certificate was computed at the bootstrap-level (4·N₂^ref) constants**
   (`flux2_data.json`: `C0₂ = 116.35923142`, `C1₂ = 0.26059987544`), which are *below* the rounded Lean/`K₀` literals
   `116.3593`, `0.2605999`. The Lean replay of the windows therefore lands up to 6e-7 above the certified `n4c`;
   the Lean literal `n4c = 4.92680e-21` has only 1.8e-7 room. `Flux2/Consts.lean` (one importer) must get re-chosen
   window literals; `Flux2Arith` allows a uniform inflation of **3.98e-5** [calc, `tools/flux_arith_room.py`].

## 1. What exists (the lemmas to build on) [read]

| Need | Declaration | File |
|---|---|---|
| matched ray point of a tip point, generic curve, `Ymax = 700` | `tip_to_ray`, `tip_ray_key`, `tip_ray_first`, `tip_ray_second` | `Glue/TipRayCompare.lean:305, 399, 433, 451` |
| same, any `Ymax > 124`, at `x = 31` | `EnergyCanon.tip_to_ray31` | `Glue/EnergyCanon.lean:47` |
| restrict `IsCharts` to a smaller `Ymax`; `derivWithin` on a shorter interval | `isCharts_restrict`, `derivWithin_Icc_restrict` | `U1P/U1DBridge.lean:31, 25` |
| `|u| ≤ 61` from GS; `‖Γ‖ ≤ 3 + |x|` | `abs_le_61_of_gs`, `trc_norm_Γ_le` | `Glue/TipRayCompare.lean:269, 291` |
| numeric level-1/2 lemmas (hand-off constants) | `trc_level1`, `trc_level2`, `trc_final`, `trc_slow_jets`, `Uprof_lip`, `abs_dUprof_le` | `Glue/TipRayCompare.lean:190–260, 130–157` |
| shrinker facts | `ArmCoreS`, `ArmRampS`, `Num.TipS`, `SigmaTipBox`, `TR.TipEncl` | `Glue/TipRayCompare.lean:72`, `Glue/RegOpenField.lean`, `SAD1/ChartTrue.lean` |
| chart identity objects | `SA.ChartW`, `Conv.ChartIdC`, `TR.RampChartC`, `CoreChartC/T`, `TR.dProfC`, `TR.DProfFactsC` | `SA/Hyp.lean:52`, `SAD1/ConvStatement2.lean:80`, `SAD1/ChartTrue.lean:100`, `SAD1/TheoremT.lean:50` |
| U-1 on a window | `U1X_holds`, `U1ConclX`, `U1Concl` (`u_chart`, `u_even`, `w_cont`, `w_eq`, `Lam_deriv`), `eiReg_of_U1ConclX` | `U1P/U1Main.lean:30–130`, `U1/U1Statement.lean:86` |
| U-1(c) on `[57, 60]` | `U1c_holds` (`smooth_OR`, `N_cont`, `s2_cont`, `agmon`), `U1cK_guarded_holds` | `U1P/U1C.lean:151`, `Flux2/U1cKGuarded.lean:1031` |
| ray chart smooth in `(τ, s)` | `U1dV_holds`, `f_smoothV_of_modulation`, `sa_smooth_of_modulation`, `slope_exp_contDiffOn` | `U1P/U1DV.lean`, `U1P/U1DGlue.lean:104`, `Glue/ChartReg.lean:111` |
| joins | `lam_deriv_pairings`, `rhsA_eq_pairE0`, `rhsB_eq_pairE2`, `pair0/2_congr_XS` | `Traj/JoinE02.lean` |
| boxes | `stateBoxes_of_B1c`, `stateBoxes_of_mem`, `deriv_eq_wD1_rep`, `iteratedDeriv2_eq_wD2_rep` | `Traj/StateBoxes.lean` |
| pairing bound | `pairings_le_totS_d2a`, `modHyp2_of_E02_d2a` | `Traj/PairingsD2a.lean` |
| jet induction pattern | `first_touch_real`, `trajObligation_of_jet`, `contOn_jetQ_bsOfMod`, `hrep_bsCanon` | `Traj/JetInduction.lean` |
| congruence on `[−60, 60]` | `Lam_congr_XS`, `shapeRhoSq_congr_XS`, `constraints_congr_XS`, `modEq_congr_XS`, `validityBox_congr_XS`, `wD1/wD2_congr_XS` | `Glue/TipBoxLam.lean:53`, `ModM/TipCongr.lean` |
| modulation | `bridgeM_holds` (`ModEq` at `wAt`), `cMod_const_of_sol`, `cMod_handOff`, `modBounds2_holds`, `modBoundsR2_2_holds`, `beta_cells`, `qbl_le` | `ModM/ContSetComplete.lean:371`, `U1P/ModB.lean:28`, `Glue/HandOffInst.lean:88`, `ModM/Exports2.lean`, `ModM/Bridges.lean:37`, `ModM/Exports.lean:137` |
| cells | `cells_B1`, `firstTouch_of_cells`, `alpha_ode_of_modulation`, `lamtRes_le`, `lyap_stateOf`, `stateOf_nonneg`, `B1b_twoC` | `Cells/CellsB1.lean:20`, `Cells/BSBridge.lean` |
| path facts | `hsol_window`, `bsOfMod_P_of_le`, `frameLaw_bsOfMod`, `lam_pos_bsOfMod`, `ymax_ge_of_lam_le`, `curve_contDiff`, `supR_tip_continuousOn` | `Glue/ContField.lean:41`, `Glue/RegClosedGS.lean:85`, `Glue/FrameOfMod.lean`, `U1P/U1DGlue.lean:63`, `Glue/ChartReg.lean:74`, `Glue/ContTip.lean:109` |
| flux arithmetic | `Flux2Arith`, `flux2Arith_hair`, `abs_k2_le_split`, `phi2_win_le`, `flux2_I3p_holds`, `trajHyp_flux_fields` (all take the false `NumFlux2`) | `Flux2/Flux2.lean` |

Standing context of every `bsCanon` statement below (abbreviated **PC**):
```
variable {S : Shrinker} {D : SlowData6} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θtip τ₁ : ℝ} {τm : EReal} {P : ℝ → P4}
  {u θ h ϑ : ℝ → ℝ} {θend : ℝ}
-- B   := bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend
-- Aa  := fun Q => AMod S D.toSlowData γ θtip Q 0,  Ab := … 1,  Aβ := … 2
-- t τ := (P τ).1, lam τ := (P τ).2.1, xi τ := (P τ).2.2.1, α τ := (P τ).2.2.2
(hγ : IsCDF I γ) (hsym : SymAbout I γ θtip) (htip : SigmaTipBox S) (hτm : (τ₁ : EReal) < τm)
(hsol : ∀ τ, τ₁ ≤ τ → (τ : EReal) < τm →
   P τ ∈ OMod S D.toSlowData I γ θtip ∧ HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Ici τ₁) τ)
```
Graph-equation parameters at time `τ`: `(a, b, β) = (Aa (P τ), −Ab (P τ), Aβ (P τ))` (`b_graph = −b_frame`,
`BSMembers` doc; `B.a τ = Aa (P τ)`, `B.b τ = Ab (P τ)` for `τ ≥ τ₁` by `bsOfMod`'s definition, `Glue/FrameOfMod.lean:95`).

## 2. (A) The shared chart block

New directory `TipRay/` (the existing `Chart/` is WP-6's IFT material). Six Lean units and one Python gate.
Units A1–A2 are the crude block (BeBox). A3–A6 are the sharp block (flux shell, `SAHypT`).

### 2.1 Mathematics, in Lean atoms

Fix one time. `c := (B.P τ).curve γ`; tip chart `u` on `[−60, 60]`; ray chart `h` on `[14, Ymax]`; `ub` a smooth
representative of `u` (`ub = uC (τ, ·)`). Chart shift `cs` (`cs = −S.sigmaTip` true reading, `cs = yShift` Lean
reading); `x = σ + cs`. Atoms at `x` (all exist in Lean):

```
rY := S.rayY (S.T x)   (= cos δ)        rH := S.rayH (S.T x)   (= sin δ)        rY² + rH² = 1
d/dx rY = −k·rH,   d/dx rH = k·rY,   d/dx S.rayY (S.Γ x) = rY           (trc_hasDerivAt_rayY/H, :93–113)
al := GraphOp.alG (S.k x) (ub x) = 1 − k·ub,   bj i := iteratedDeriv (i+1) ub x   (b = bj 0 = u′)
Yc σ := S.rayY (S.Psi x (ub x)) = S.rayY (S.Γ x) − ub x · rH            (rayY_Psi)
Yc′  = al·rY − b·rH                                                      (= 1 − η of C:lem:id(a))
Fx σ := (al·rH + b·rY) / (al·rY − b·rH)                                  (= b + Φ of C:lem:id(b))
```
`tip_ray_key` says `f(Yc σ)·Yc′(σ) = al·rH + b·rY`, i.e. `f ∘ Yc = Fx` wherever `Yc′ ≠ 0`. Everything after that is
calculus on the explicit function `Fx − U ∘ Yc` of `σ`:
`z^A_k(Yc σ) = (Top^k (Fx − U∘Yc))(σ)`, `Top g := fun σ => Yc σ / deriv Yc σ * deriv g σ` (C:lem:id(c),(d)).

### 2.2 Units

**A1 `TipRay/Gen.lean` — the matched point for any `Ymax ≥ 700`** (150–250 lines).
Wrappers of the compiled `Ymax = 700` lemmas through `isCharts_restrict`.
```
/-- restriction does not change the slope at interior points -/
theorem slopeOf_restrict {Ymax : ℝ} {h : ℝ → ℝ} (hh : DifferentiableOn ℝ h (Icc yG0 Ymax)) (hY : 700 ≤ Ymax)
    {y : ℝ} (hy : y ∈ Icc yG0 700) : slopeOf 700 h y = slopeOf Ymax h y

theorem tip_ray_first_gen (S : Shrinker) (hN : Hairclip.Num.TipS S) (hC : ArmCoreS S) {c : ℝ → ℂ}
    (hc : Differentiable ℝ c) {θ₀ Ymax : ℝ} {u θ h ϑ : ℝ → ℝ} (hch : IsCharts S c θ₀ Ymax u θ h ϑ)
    (hY : 700 ≤ Ymax) (hu61 : ∀ x ∈ Icc (-XS) XS, |u x| ≤ 61) :
    ∀ x ∈ Icc (34.25 : ℝ) 60,
      S.rayY (S.Psi x (u x)) ∈ Icc (31 : ℝ) 58 ∧ |S.rayY (S.Psi x (u x)) - (x - yShift)| ≤ 1.1e-3 ∧
      slopeOf Ymax h (S.rayY (S.Psi x (u x))) *
          (GraphOp.alG (S.k x) (u x) * S.rayY (S.T x) - derivWithin u (Icc (-XS) XS) x * S.rayH (S.T x)) =
        GraphOp.alG (S.k x) (u x) * S.rayH (S.T x) + derivWithin u (Icc (-XS) XS) x * S.rayY (S.T x)
```
Inputs: `isCharts_restrict` (needs `yG0 < 700`), `tip_ray_first`, the `hYb`/`hYI` steps of `tipRay_handOff`
(`TipRayCompare.lean:590–603`, copy), `slopeOf_restrict` (`derivWithin_Icc_restrict`). Also here, for A6:
`tip_ray_first_ramp` — the same identity for `x ∈ Icc 16 34.25` with `ArmRampS` in place of `ArmCoreS`
(the matched point then lies in `[13.7, 32.1]`; the identity is asserted only where `14 < rayY …`). [check: the
`ArmRampS` fields give `rY ≥ 0.99` on `[15, 60]`; the position bound on `[16, 28]` needed by the IVT step is in
`ramp_slope_curve`, `Glue/RegOpenField.lean`.]

**A2 `TipRay/Crude.lean` — level 0 at a member time (the BeBox consumer)** (200–300 lines).
```
/-- numeric level 1 with the member slope box `|f| ≤ 0.11` -/
theorem trc_level1_core {F rY rH al u1 : ℝ} (hkey : F * (al * rY - u1 * rH) = al * rH + u1 * rY)
    (hF : |F| ≤ 0.11) (hrY : 0.99 ≤ rY) (hrY1 : rY ≤ 1) (hrH : |rH| ≤ 1e-6) (hal : |al - 1| ≤ 6.1e-5) :
    |u1 - F| ≤ 1e-5

/-- `|U(α, a) − U(α, b)| ≤ 6.7e-4·|a − b|` for `|α| ≤ 2.5e-4`, `a, b ∈ [14, 700]` (B1(c) level of `α`) -/
theorem Uprof_lip_b1c {α a b : ℝ} (hα : |α| ≤ 2.5e-4) (ha : a ∈ Icc (14 : ℝ) 700) (hb : b ∈ Icc (14 : ℝ) 700) :
    |Uprof α a - Uprof α b| ≤ 6.7e-4 * |a - b|

/-- **Crude level-0 transfer at one time.** Generic `BSData`; premises are members at `τ` and shrinker numbers. -/
theorem be0_of_s0 (S : Shrinker) (hN : Hairclip.Num.TipS S) (hR : ArmRampS S) (hC : ArmCoreS S)
    {Ds : SlowData} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ} {B : BSData} {τ r : ℝ}
    (hγ : IsCDF I γ) (ht : (B.P τ).t ∈ I)
    (hGS : MemGS S γ θ₀ B τ) (hG : MemG S γ θ₀ B τ) (hYm : 700 ≤ B.Ymax τ)
    (hα : |B.alpha τ| ≤ 2.5e-4)
    (hf0 : ∀ y ∈ Icc (28 : ℝ) 60, |B.f τ y| ≤ 0.11)
    (hs0 : ∀ y ∈ Icc (28 : ℝ) 60, ∀ y' ∈ Icc (28 : ℝ) 60,
      |B.vA τ y| + |dProf Ds (B.alpha τ) y'| ≤ r * 0.0153) :
    ∀ x ∈ Icc (34.25 : ℝ) 60, |wD1 (B.w Ds τ) x| ≤ r * 0.0153 + 1.1e-5
```
Proof: `w′(x) = u′ − P(x)`, `P(x) = d(y_x) + U(y_x)`, `y_x = x − yShift` (`trc_slow_jets`); `f(Y) = vA(Y) + U(Y)`;
so `w′(x) = vA(Y) − d(y_x) − (U(y_x) − U(Y)) + (u′ − f(Y))`, with `Y, y_x ∈ [28, 60]`.
Exact-rational nodes (all pass [calc]): `(0.11·6.1e-5 + 1.0001e-6 + 0.0121e-6)/0.98 = 7.88e-6 ≤ 1e-5`;
`6.7e-4·1.1e-3 = 7.4e-7 ≤ 1e-6` (`cU·p·2.5e-4·2 = 6.69e-4`); `1.1e-5/0.0153 = 7.2e-4 ≤ 1e-3`.
Risk: low (the hand-off version is compiled; no smooth representative is needed at level 0 because
`tip_ray_key` is stated with `derivWithin u`).

**A3 `TipRay/Transport.lean` — derivatives under a reparametrisation** (250–400 lines, generic, Mathlib only).
```
/-- `Top Y g = (Y / Y′)·g′`: the operator `y d/dy` in the parameter `σ`. -/
def Top (Y g : ℝ → ℝ) : ℝ → ℝ := fun σ => Y σ / deriv Y σ * deriv g σ

/-- If `v ∘ Y = G` near `σ` (`Y` smooth, `Y′ > 0`, `Y > 0`, `G` smooth), then `sDer k v (log (Y σ)) = (Top Y)^[k] G σ`. -/
theorem sDer_comp_eq {v Y G : ℝ → ℝ} {σ : ℝ} (k : ℕ) (hY : ContDiffAt ℝ ∞ Y σ) (hG : ContDiffAt ℝ ∞ G σ)
    (hY' : 0 < deriv Y σ) (hY0 : 0 < Y σ) (hvG : ∀ᶠ s in 𝓝 σ, v (Y s) = G s) :
    sDer k v (Real.log (Y σ)) = (Top Y)^[k] G σ

/-- `(Top Y)^[k]` against `D = σ d/dσ` through `ε = Y/(σ Y′) − 1`, `k ≤ 4` (universal identities). -/
theorem Top_iter_two …   -- T² = (1+ε)²D² + (1+ε)(Dε)·D
theorem Top_iter_three … theorem Top_iter_four …
```
`sDer_comp_eq` uses the inverse function theorem for `Y` at `σ` (`HasStrictDerivAt.to_localInverse`), so no
smoothness of `v` is assumed. One-sided ends (`σ` with `x = 60`) are excluded by the consumers
(`ChartIdC` is asked only for `σ + cs < XS`; the ramp is interior).

**A4 `TipRay/Jets.lean` + generated `TipRay/JetGen{0,1,2,3,4}.lean` — C:lem:id(d),(e) exactly**
(600–900 hand lines + 1.5–3k generated).
```
/-- The jet of the chart at `σ`: arm atoms and `ub`-derivatives. -/
structure CJet where
  σ : ℝ    Y : ℝ    rY : ℝ    rH : ℝ    k : Fin 5 → ℝ      -- k i = iteratedDeriv i S.k x
  u : ℝ    b : Fin 5 → ℝ                                    -- b i = iteratedDeriv (i+1) ub x
def cjet (S : Shrinker) (cs : ℝ) (ub : ℝ → ℝ) (σ : ℝ) : CJet

/-- generated (sympy, `tools/gen_chart.py` to be written in the gate A0): level-`k` expression of `(Top Yc)^[k] (Fx − U∘Yc)`,
    as `E k J = EA k J + Σ_{i ≥ 2} EB k i J * J.b i (+ EB422 J * (J.b 2)^2 for k = 4)`, with `EA`, `EB` not
    depending on `J.b i`, `i ≥ 2`. -/
def EA (α : ℝ) (k : Fin 5) (J : CJet) : ℝ      def EB (α : ℝ) (k : Fin 5) (i : Fin 5) (J : CJet) : ℝ

theorem top_iter_eq_E (S : Shrinker) {cs α : ℝ} {ub : ℝ → ℝ} (hub : ContDiff ℝ ∞ ub) {σ : ℝ} (k : Fin 5)
    (hden : 0 < (cjet S cs ub σ).rY * GraphOp.alG … - …) (hσ : 0 < σ) (hYpos : 0 < (cjet S cs ub σ).Y) :
    (Top (Yc S cs ub))^[k] (fun s => Fx S cs ub s - Uprof α (Yc S cs ub s)) σ =
      EA α k (cjet S cs ub σ) + ∑ i : Fin 5, EB α k i (cjet S cs ub σ) * (cjet S cs ub σ).b i
        + (if k = 4 then EB422 α (cjet S cs ub σ) * (cjet S cs ub σ).b 2 ^ 2 else 0)
```
Method: one `HasDerivAt` lemma per atom (`σ, Y, rY, rH, k i, u, b i`; all are in A1/`TipRayCompare`), then one
generated lemma per stage `k → k+1`: `HasDerivAt (fun σ => E k (cjet … σ)) (E′ k (cjet … σ)) σ` by composition and
`field_simp; ring`, and `Yc/Yc′ * E′ k = E (k+1)` by `ring`. Model: `GraphOpKssStages.lean` (stage lemmas split
so that no `maxHeartbeats` is needed), `SAD1/DivAlg*.lean` (generated `ring` identities).
Then the chart terms in the form the consumers want:
```
/-- `χ_k = E k − D^k(b − U(σ))`; split `χ_k = χadd_k + β_{k2} D²w′ + β_{k3} D³w′` (C:lem:bd): -/
def chiAdd (D : SlowData) (α : ℝ) (k : Fin 4) (J : CJet) (w1 w2 : ℝ) : ℝ   -- generated; uses P-jets of D at x and σ·w″
def beta (α : ℝ) (k j : ℕ) (J : CJet) : ℝ                                   -- β22, β32, β33 (others 0)
def chartW (S : Shrinker) (D : SlowData) (cs α : ℝ) (ub : ℝ → ℝ) : SA.ChartW   -- Y := Yc, dY := Yc′, χ := chiAdd ∘ cjet, β…

theorem chartIdC_of_charts (S : Shrinker) (hN : Hairclip.Num.TipS S) (hR : ArmRampS S) (hC : ArmCoreS S)
    (D : SlowData) {c : ℝ → ℂ} (hc : ContDiff ℝ ∞ c) {θ₀ Ymax α cs : ℝ} {u θ h ϑ ub : ℝ → ℝ}
    (hch : IsCharts S c θ₀ Ymax u θ h ϑ) (hY : 700 ≤ Ymax)
    (hub : ContDiff ℝ ∞ ub) (heq : EqOn ub u (Icc (-XS) XS))
    (hku : ∀ x ∈ Icc (-XS) XS, |S.k x * u x| ≤ 1 / 2) (hdu : ∀ x ∈ Icc (-XS) XS, |derivWithin u (Icc (-XS) XS) x| ≤ 1)
    (hcs : cs ∈ Icc (2.249 : ℝ) 2.25) {σ : ℝ} (hσ : σ ∈ Icc (13.9 : ℝ) 58) (hint : σ + cs < XS) :
    Conv.ChartIdC cs (fun y => slopeOf Ymax h y - Uprof α y) (wOf D α u) (TR.dProfC D α cs) (chartW S D cs α ub) σ ∧
      HasDerivAt (chartW S D cs α ub).Y ((chartW S D cs α ub).dY σ) σ ∧ 0 < (chartW S D cs α ub).dY σ
```
(`ChartIdC` has the guard `14 < W.Y σ` built in. `deriv (wOf D α u) (σ′ + cs)` equals the `ub` form near interior
points by `ModM.deriv_congr_XS`.) Level 4 for the shell is the separate statement
```
theorem chart4_of_charts … {σ} (hσ : σ ∈ Icc (54.7 : ℝ) 57.8) (hint : σ + cs < XS) :
    sDer 4 (fun y => slopeOf Ymax h y - Uprof α y) (Real.log (Yc S cs ub σ)) =
      sDer 4 (fun σ' => deriv (wOf D α u) (σ' + cs) + TR.dProfC D α cs σ') (Real.log σ) +
        (EA4s … + ∑ i ∈ {2,3,4}, EB α 4 i J * J.b i + EB422 α J * J.b 2 ^ 2)        -- = χ₄ of F:lem:chart4
```
Risk: **high** for `k = 3, 4` (expression swell; `ring` time). Mitigations: (i) keep `1 + ε_c`, `Φ` and their
`D`-jets as named intermediate atoms and use A3's `Top_iter_*` so that no stage multiplies them out;
(ii) gate A0 measures the generated term counts before any Lean is written; (iii) fallback for the shell only:
since the flux tolerance is 3.98e-5 relative and the true shell terms are ≈ 1e-36, the shell does not need the
certified `Ā₄, B̄₄ᵢ`; any bound `≤ 1e-9` relative is enough (see §4.4).

**A5 `TipRay/ChartNum.lean` — the fixed-number premise** (generated; 250–400 lines).
A plain `structure ChartNum (S : Shrinker) (D : SlowData) : Prop` whose fields quantify over **real numbers only**
(`σ`, `α`, `w0`, `w1`, `w2`, and for the shell `b2…b4` are not quantified: they multiply `EB`). Shape of each field:
```
ramp_chi : ∀ k : Fin 4, ∀ σ ∈ Icc (14 - ws19) (28 + ws19), ∀ α w0 w1 w2 : ℝ, |α| ≤ alpha1 →
    RampBox σ w0 w1 w2 →                      -- the verifier sups of C:lem:bd: |w| ≤ …, |w′| ≤ max(sI1, Sramp), |w″| ≤ sI2 (sliver: sI2′)
    |chiAdd D α k (cjetOf S (-S.sigmaTip) D α σ w0 w1 w2) w1 w2| ≤ chiRamp k
ramp_beta, ramp_dbeta, ramp_Y (|Y − σ| ≤ eR), ramp_eps (|Y/(σY′) − 1| ≤ epsR), ramp_wt (weight transfer, m ≤ 3)
ramp_X : ∀ k : Fin 4, ∃ M : ℝ → ℝ, IntervalIntegrable … ∧ (∀ σ α w0 w1 w2, … → |chiAdd …| ≤ M σ) ∧
    ∫ σ in (14 - ws19)..(28 + ws19), wW (σ - S.sigmaTip) * M σ ^ 2 ≤ XRamp k
core_Y (eC), core_chi0 (chiC0), core_chi1 (chiC1)                         -- σ ∈ [28, 60]
shell_A : ∀ k : Fin 5, … ≤ AshK k      shell_B : ∀ k i, … ≤ BshK k i      shell_B422      shell_rho (1 + ρ_c)
```
`cjetOf S cs D α σ w0 w1 w2` is `cjet` with `u := w0 + α ψ̂₃(x) + α² ĥ₂(x)`, `b 0 := w1 + P(x)`, `b 1 := w2 + P′(x)`.
Literals: the committed ones of `SA/Consts.lean` for ramp/core (`chiR*`, `XR*`, `eR`, `epsR`, `rhoR`, `b22R`, …,
`eC`, `chiC0`, `chiC1`); new tagged literals for the shell from `fix13_v37chain/flux/out/chart4_shell.json`
(`Ā₄ = 5.5456e-36`, `max B̄₄ᵢ = 2.1824e-35`, `B̄₄₂₂ = 1.3969e-36`) and the `k ≤ 3` core values.
This is a statement about `S` and `D` only (no trajectory, no function quantifier). Certificate: `n1_chart.py`,
`chart4_shell.py`. It joins the GAPS open-certificate list. **Statement review (Fable) before A6**: the reading
`cs = −σ_tip` vs `yShift`, the sliver `sI2′`, and that the boxes of `RampBox` are produced by members.

**A6 `TipRay/Canon.lean` — producers for `bsCanon`** (400–600 lines).
```
theorem rampChartC_bsCanon PC (hN) (hR) (hC) (hTE : TR.TipEncl S) (hCN : ChartNum S D.toSlowData)
    {W uC} {σ' τ : ℝ} (hτ : τ ∈ Icc τ₁ σ')
    (hU : U1ConclX S D.toSlowData5 γ θtip Aa Ab Aβ t lam xi α τ₁ σ' W uC) (hu : ∀ p ∈ U1.rect τ₁ σ', B.u p = uC p)
    (hReg : MemReg S γ θtip B τ) (hYm : 700 ≤ B.Ymax τ) (hα : |B.alpha τ| ≤ alpha1)
    (hbox : ∀ x ∈ Icc (14 - ws19 - S.sigmaTip) (28 + ws19 - S.sigmaTip),
       RampBox (x + S.sigmaTip) (B.w D.toSlowData τ x) (wD1 (B.w D.toSlowData τ) x) (wD2 (B.w D.toSlowData τ) x)) :
    TR.RampChartC (-S.sigmaTip) D.toSlowData B τ            -- = SAHypT.chart at τ

theorem coreChartT_bsCanon … (hbox on [28 − σtip, 60]) : SA.D1.CoreChartT S D.toSlowData B τ

/-- the shell data used by the flux lemma: for σ ∈ S_sh := [57 + σ_tip, 60 + σ_tip), k ≤ 4 -/
theorem shellChart_bsCanon … :
    ∀ x ∈ Ico (57 : ℝ) 60, ∀ k : Fin 5,
      sDer k (B.vA τ) (Real.log (Ysh x)) = sDer k (fun σ' => deriv (wSl … τ) (σ' - S.sigmaTip) + TR.dProfC … σ')
          (Real.log (x + S.sigmaTip)) + chiSh k x      ∧ |Ysh x − (x + S.sigmaTip)| ≤ eC ∧ |chiSh-coefficients| ≤ ChartNum shell literals
```
Inputs: A4, A5, `curve_contDiff`, `hsol` (`t ∈ I`), `MemG` (`IsCharts`), `MemGS`, `hU.u_chart` (so `ub := uC (τ, ·)`,
`heq`), the cover by IVT from `ramp_Y` (`eR = 4.39e-10 < 2⁻¹⁹`).
The α-level: ramp/core literals are certified for `|α| ≤ α₁ = 1.5e-4`, i.e. under B1(a). They are consumed by
`SAHypT` (inside `improve`, where `BS` is available). The **shell** fields must be certified at the box level
`|α| ≤ 2.5e-4` (the flux lemma does not use B1(a); `flux2_lemma_v44.tex:87`) [check: `chart4_shell.py` α-level].

**A0 (Python gate, before A4–A6)** `tools/gen_chart.py` (to be written by the A-agent, in its own dir): build `E k`,
`EA`, `EB`, `chiAdd`, `beta` with sympy from the atoms above, in the exact form Lean will hold; assert the structure
facts of C:lem:id(e)/F:lem:chart4 (linear in `b i`, `i ≥ 2`, except `b2²` at `k = 4`); evaluate them in `arb`
on the `n1_chart`/`chart4_shell` cells **with the Lean-shaped boxes** and check every `ChartNum` literal; print term
counts per stage. Kill criteria: a literal not reproduced, or a stage with more than ≈ 400 monomials after
atomisation. Size: 600–900 lines of Python; 0.5 day.

### 2.3 Sizes and order

| Unit | Lines | Needs | Consumer |
|---|---|---|---|
| A1 Gen | 150–250 | — | A2, A4 |
| A2 Crude | 200–300 | A1 | BeBox (B-i) |
| A0 gate | Python | — | A4–A6 |
| A3 Transport | 250–400 | — | A4 |
| A4 Jets + generated | 600–900 + 1.5–3k gen. | A0, A1, A3 | A6 |
| A5 ChartNum | 250–400 gen. | A0 | A6 |
| A6 Canon | 400–600 | A4, A5 | flux data, `SAHypT` |
| **total** | **1.9–2.9k hand + 1.5–3k generated** | | |

## 3. (B) The `TrajObligation` producer

### 3.1 Targets and the induction chain

```
/-- the BeBox row: `|w′| ≤ S^V_0 = 0.0153` on `[34.25, 60]` (chart derivative) -/
def Be0 (w : ℝ → ℝ) : Prop := ∀ x ∈ Icc (34.25 : ℝ) 60, |wD1 w x| ≤ 0.0153
def beQw (w : ℝ → ℝ) : ℝ := supR (Icc (34.25 : ℝ) 60) fun x => |wD1 w x| / 0.0153
def beQ (D : SlowData) (B : BSData) (τ : ℝ) : ℝ := beQw (B.w D τ)
theorem beQw_le_one_iff {w : ℝ → ℝ} : beQw w ≤ 1 ↔ Be0 w

/-- `TrajObligation` with `Jet810` and `Be0` added to the antecedent -/
def TrajObligationJB (S : Shrinker) (D : SlowData) (γ : ℝ × ℝ → ℂ) (θ₀ : ℝ) (B : BSData) (K : BSConsts)
    (τmod : WithTop ℝ) (T : Cells.Table) (totS : Cells.Rhs) : Prop :=
  ∀ σ : ℝ, B.τ₁ ≤ σ → (σ : WithTop ℝ) < τmod →
    (∀ τ ∈ Icc B.τ₁ σ, Cells.MemOthers S D γ θ₀ B (Cells.bsConsts T B.τ₁ K) τ ∧ Jet810 (B.w D τ) ∧ Be0 (B.w D τ)) →
    ∃ (φ : ℝ → ℝ) (s Cp Sp : ℝ), Cells.TrajHyp T totS B.τ₁ σ s Cp Sp (Cells.trajOf S D B φ)
```
`TrajCanon` proves `TrajObligationJB` (from `FluxObligation`, §4). Then
`trajObligationJ_of_be` (B-i) gives `TrajObligationJ`, and the compiled `trajObligation_bsCanon_of_jet` gives
`TrajObligation`. `improve_statement` is a premise of B-i only. It is not circular: `improve` assumes `BS`,
never `TrajObligation`; inside `endgame_handOff'` both are antecedents of the same conclusion.

### 3.2 Units, in the requested order

Common new fixed-number premises of the producer (all plain `Prop`s that exist [read]): `hE02 : E02Num S D e02C`,
`hSpec : NumSpectral S D e02C`, `hMH : ModM.ModHairNum2 S D (BU1 S) Bf`, `hNT : NumEIT S D (BU1 S) eiC`,
`hNE : NumEIW S eiC`, `hC : Cells.CellsCert Cells.totS Cells.A15.table`. [check: which of these `ModM.ModNum`
(already a premise of `endgame_handOff'`) contains; take them from it where possible.]

---
**(ii) `Traj/RepSlice.lean` — the window chart and the congruence `wSl ↔ B.w`** (200–300 lines).
```
theorem pathChart_bsCanon PC {σ : ℝ} (hlt : τ₁ < σ) (hσ : (σ : WithTop ℝ) < toWithTop τm)
    (hGS : ∀ τ ∈ Icc τ₁ σ, MemGS S γ θtip B τ) :
    ∃ (W : Set (ℝ × ℝ)) (uC : ℝ × ℝ → ℝ),
      U1ConclX S D.toSlowData5 γ θtip Aa Ab Aβ t lam xi α τ₁ σ W uC ∧
      (∀ p ∈ U1.rect τ₁ σ, B.u p = uC p) ∧ (∀ τ ∈ Icc τ₁ σ, B.alpha τ = α τ) ∧
      (∀ τ ∈ Icc τ₁ σ, B.a τ = Aa (P τ) ∧ B.b τ = Ab (P τ))

/-- the slice is a representative of `w(τ)` -/
theorem wSl_eqOn {…} (hu) (hα) {τ} (hτ : τ ∈ Icc τ₁ σ) :
    EqOn (U1P.wSl D.toSlowData α uC τ) (B.w D.toSlowData τ) (Icc (-XS) XS)
theorem e02Tip_wSl (hU : U1ConclX …) {τ} (hτ) : E02Tip (U1P.wSl D.toSlowData α uC τ)        -- from hU.u_even, ψ̂₃, ĥ₂ even

theorem VSq_congr_XS {w₁ w₂ : ℝ → ℝ} (h : EqOn w₁ w₂ (Icc (-XS) XS)) (j : ℕ) : VSq w₁ j = VSq w₂ j
theorem normsOf_congr_XS {S : Shrinker} (hlo : -2.25 ≤ S.sigmaTip) (hhi : S.sigmaTip ≤ -2.249) {w₁ w₂ : ℝ → ℝ}
    (h : EqOn w₁ w₂ (Icc (-XS) XS)) : EIS.normsOf S w₁ = EIS.normsOf S w₂
theorem lamOf_eq_Lam_wSl … : LamOf S D.toSlowData (B.alpha τ) (B.uAt τ) = Lam S (U1P.wSl D.toSlowData α uC τ)
```
Inputs: `U1X_holds` with `𝒪 := OMod …` exactly as `contOn_jetQ_bsOfMod` calls `U1_holds`
(`JetInduction.lean:211–262`: `hpath`, `hGS`, `hu`, `hα` are to be copied; `bsCanon` is `bsOfMod` with chosen
charts); `shapeRhoSq_congr_XS`; for `VSq`: integrand equality on `Ioo xIR0 xOR1` and `ζ(60) = 0`
(pattern of `pair0_congr_XS`, `JoinE02.lean:159`); `Lam_congr_XS`.
**Resolution of the `wb` ↔ `B.w` question:** `trajOf` uses `normsOf S (B.w D τ)` and `LamOf … (B.uAt τ)`; the
joins and the pairing bound are stated at a regular `wb`. With `wb := wSl … τ` the only identities needed are
`normsOf_congr_XS`, `lamOf_eq_Lam_wSl`, and the box transfer already in `stateBoxes_of_mem`. `K0OR`, `K2OR`, `NOR`,
`s2OR` are never evaluated at `B.w` (D2).
Pre-check nodes: none.

---
**(iii) `Traj/ModState.lean` — `Constraints`, `ModEq`, `ModBounds` at the slice** (250–350 lines).
```
theorem cMod_zero_path PC {P₁ : FramePt} (hP : toFP (P τ₁) = P₁) (H : HandOffWith S D.toSlowData γ θtip P₁ u θ h ϑ θend)
    {τ : ℝ} (hτ : τ₁ ≤ τ) (hτm' : (τ : EReal) < τm) : ∀ j : Fin 3, cMod S D.toSlowData γ θtip j (P τ) = 0
theorem constraints_wSl … : Step3.Constraints S D.toSlowData (wSl … τ)
theorem modEq_wSl … : ModEq S D.toSlowData (α τ) (Aa (P τ)) (-(Ab (P τ))) (Aβ (P τ)) (wSl … τ)

/-- `ModHyp2` at the true state, without `E02Common` (no `ModBounds` in the premises) -/
theorem modHyp2_wSl … (hM : Cells.MemOthers … τ) (hj : Jet810 (B.w D.toSlowData τ)) :
    ModM.ModHyp2 S D.toSlowData modC eiC e02C (BU1 S) Bf (α τ) (Aa (P τ)) (-(Ab (P τ))) (Aβ (P τ)) (wSl … τ)
theorem modBounds_wSl … : ModBounds eiC (α τ) (Aa (P τ)) (-(Ab (P τ))) (Aβ (P τ))
    (normsOf S (wSl … τ)) (supsV eiC (normsOf S (wSl … τ)))
theorem modBoundsR2_wSl … : <conclusion of ModM.modBoundsR2_2_statement at the slice>     -- for AlphaODE
```
Inputs: `cMod_const_of_sol` + `cMod_handOff` (value 0 at `τ₁`); `Constraints (wAt (P τ))` is `cMod = 0` unfolded
(`U1/ModStatement.lean:46`, `DefsEnergy.lean:178`) then `constraints_congr_XS`; `bridgeM_holds` then
`modEq_congr_XS`; field list of `ModHyp2` as in `modHyp2_of_E02_d2a` (`PairingsD2a.lean:46`) with `cons`, `modEq`
from above, `reg := eiReg_of_U1ConclX`, `tip := e02Tip_wSl`, boxes from `stateBoxes_of_mem`, `agmin` from
`e02Arith_hair`, `spec := hSpec`, `e0t/e0n := hE02`, the rest from `hMH`; `modBounds2_holds`,
`modBoundsR2_2_holds` (`ModM/Exports2.lean:52, 56`; they need `SupHyp` = `EI.derivedSups_statement_proof` and
`|α| ≤ 2.5e-4` = `B1cBox.alpha`).
Pre-check nodes: none (the arithmetic is inside `modArith_hair`).
This unit also discharges the state part of Lemma U's input P-d.

---
**(iv) `Traj/EnergyRate.lean` — the pointwise rate** (≈ 200 lines).
```
theorem lamRate_le PC … {σ} (hlt : τ₁ < σ) (hU : U1ConclX … τ₁ σ W uC) (hu) (hα) {τ} (hτ : τ ∈ Icc τ₁ σ)
    (hM : Cells.MemOthers S D.toSlowData γ θtip B (Cells.bsConsts Cells.A15.table τ₁ K₀) τ)
    (hj : Jet810 (B.w D.toSlowData τ)) (hbe : Be0 (B.w D.toSlowData τ)) :
    ∃ L' : ℝ, HasDerivWithinAt (fun s => LamOf S D.toSlowData (B.alpha s) (B.uAt s)) L' (Icc τ₁ σ) τ ∧
      L' ≤ 2 * (Cells.totS |B.alpha τ| (Cells.stateOf (EIS.normsOf S (B.w D.toSlowData τ)))
        + muL * (EIS.K0OR S D.toSlowData (α τ) (Aa (P τ)) (-(Ab (P τ))) (wSl … τ)
               + epsI * EIS.K2OR S D.toSlowData (α τ) (Aa (P τ)) (-(Ab (P τ))) (wSl … τ)))
```
Inputs: `lam_deriv_pairings` (then `HasDerivWithinAt.congr` with `lamOf_eq_Lam_wSl` on the window);
`pairings_le_totS_d2a` at `w := wSl … τ` with `hreg`, `htip`, `hcons`, `hmodEq`, `hmodB` from (ii), (iii),
`hBox`, `h0`, `hd2a`, `h2`, `hJ` from `stateBoxes_of_mem`, `hBe : BeBox eiC (wSl … τ)` from `Be0` +
`deriv_eq_wD1_rep` and the `w″` half of `StateBoxes`; `normsOf_congr_XS`.
Pre-check nodes: none.

---
**(vi-a) `Traj/AlphaODE.lean`** (≈ 150 lines) and **`Traj/TrajCont.lean`** (300–450 lines).
```
theorem alphaODE_wSl … : ∀ τ ∈ Ico τ₁ σ, B.alpha τ ≠ 0 → ∃ d : ℝ,
    HasDerivWithinAt (fun t => |B.alpha t|) d (Ici τ) τ ∧
      d ≤ -(Cells.AEq.lamtAbs : ℝ) * |B.alpha τ| + Cells.AEq.ac.beta |B.alpha τ| (LamOf S D.toSlowData (B.alpha τ) (B.uAt τ))
```
Inputs: the `α`-component of `hsol` (`α′ = D.lamt·α + Aβ (P τ)` within `Ici τ₁`, restricted to `Ici τ`);
`Cells.alpha_ode_of_modulation` with `hlink : D.lamt ≤ −lamtAbs` (`hSpec.lamt` + `Cells/E02SLink.lean`
`neg_LAMTabs_le`, `lamtRes_le`); `|Aβ| ≤ ac.beta |α| Λ` by `ModM.beta_cells` from `modBoundsR2_wSl`, with
`hAL : A ≤ √Λ` (definition of `Lam`) and `hQ` by `ModM.qbl_le` (`hint` = the interpolation `W₁² ≤ A(B + c₁A)`,
`EI.interp_statement`). `A15.table.ac = AEq.ac` by `rfl` [check].
```
theorem normsOf_wSl_continuousOn (hU : U1ConclX … τ₁ σ W uC) (htip : SigmaTipBox S) :
    ContinuousOn (fun τ => Cells.stateOf (EIS.normsOf S (wSl D.toSlowData α uC τ))) (Icc τ₁ σ)   -- componentwise statement
theorem totS_continuous : Continuous fun q : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ =>
    Cells.totS q.1 ⟨q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2.1, q.2.2.2.2.2.1, q.2.2.2.2.2.2⟩
theorem G_int_wSl … : IntervalIntegrable (fun τ => Cells.totS |B.alpha τ| (Cells.stateOf (EIS.normsOf S (B.w D.toSlowData τ)))) volume τ₁ σ
theorem Lam_al_cont … : ContinuousOn (fun τ => LamOf …) (Icc τ₁ σ) ∧ ContinuousOn B.alpha (Icc τ₁ σ)
```
Inputs: `hU.w_cont k (k ≤ 4)` + `U1P.contOn_param` (continuity of parameter integrals, used in
`Flux2/U1cKGuarded.lean`); `VState` has no topology, hence the product form. `totS` [read,
`Cells/TotS.lean:606–631`] is built from `+ * max min √` and divisions (126 `max/min`, 40 `√`, 43 `/`, no `if`);
prove one `Continuous` lemma per definition bottom-up with `fun_prop`. Risk: medium — a division by a non-constant
expression would need a positivity side condition; if one appears, restrict to `{al ≥ 0, x ≥ 0}` (`ContinuousOn`),
which is all `G_int` needs. `Lam_al_cont`: `Λ` has a derivative within the window at every point (iv);
`α` from `hU.path_smooth`.
Pre-check node: grep of `TotS.lean` denominators before starting (10 minutes).

---
**(v) flux** — §4. Interface used by `TrajCanon`:
```
def FluxObligation (S : Shrinker) (D : SlowData6) (γ) (θtip) (τ₁) (P) (B : BSData) (K : BSConsts) (τmod : WithTop ℝ)
    (FC : Flux2.Flux2Consts) : Prop :=
  ∀ (σ : ℝ) (W : Set (ℝ × ℝ)) (uC : ℝ × ℝ → ℝ), τ₁ < σ → (σ : WithTop ℝ) < τmod →
    U1ConclX S D.toSlowData5 γ θtip Aa Ab Aβ t lam xi α τ₁ σ W uC → (∀ p ∈ U1.rect τ₁ σ, B.u p = uC p) →
    (∀ τ ∈ Icc τ₁ σ, Cells.MemOthers S D.toSlowData γ θtip B K τ ∧ Jet810 (B.w D.toSlowData τ) ∧ Be0 (B.w D.toSlowData τ)) →
    Flux2.FluxTraj S D.toSlowData FC τ₁ σ α (fun τ => Aa (P τ)) (fun τ => -(Ab (P τ))) (U1P.wSl D.toSlowData α uC)
```

---
**(i) `Traj/BeBoxInduction.lean` — the BeBox route** (300–450 lines; plus A2).
```
/-- **`TrajObligationJB` ⇒ `TrajObligationJ`**, generic `BSData` (pattern of `trajObligation_of_jet`). -/
theorem trajObligationJ_of_be {S : Shrinker} {D : SlowData} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ} {B : BSData} {K : BSConsts}
    {τmod : WithTop ℝ} {T : Cells.Table} {totS : Cells.Rhs} {r : ℝ} (hr : r + 1e-3 < 1)
    (hT : T.tableCheck = true) (hC : Cells.CellsCert totS T) (hJ : Cells.JointScaling totS)
    (hcont : ∀ σ, B.τ₁ ≤ σ → (σ : WithTop ℝ) < τmod →
      (∀ τ ∈ Icc B.τ₁ σ, Cells.MemOthers S D γ θ₀ B (Cells.bsConsts T B.τ₁ K) τ) → ContinuousOn (beQ D B) (Icc B.τ₁ σ))
    (hchart : ∀ τ, B.τ₁ ≤ τ → (τ : WithTop ℝ) < τmod → Cells.MemOthers S D γ θ₀ B (Cells.bsConsts T B.τ₁ K) τ →
      (∀ y ∈ Icc (28 : ℝ) 60, ∀ y' ∈ Icc (28 : ℝ) 60, |B.vA τ y| + |dProf D (B.alpha τ) y'| ≤ r * 0.0153) →
      ∀ x ∈ Icc (34.25 : ℝ) 60, |wD1 (B.w D τ) x| ≤ r * 0.0153 + 1.1e-5)
    (hinit : ∃ (φ : ℝ → ℝ) (s Cp Sp : ℝ), Cells.TrajHyp T totS B.τ₁ B.τ₁ s Cp Sp (Cells.trajOf S D B φ))
    (himp : improve_statement S D γ θ₀ B (Cells.bsConsts T B.τ₁ K) τmod)
    (hr' : Glue.bsC' (Cells.bsConsts T B.τ₁ K) .b2core ≤ r)
    (hOJB : TrajObligationJB S D γ θ₀ B K τmod T totS) :
    TrajObligationJ S D γ θ₀ B K τmod T totS
```
Proof (per `σ` with `MemOthers ∧ Jet810` on `[τ₁, σ]`), with `q := beQ D B`, `b := 1`, `a := r + 1e-3`:
1. **Improvement.** If `q ≤ 1` on `[τ₁, t]`: `hOJB t` gives `TrajHyp` on `[τ₁, t]`; `Cells.cells_B1` gives
   B1(a,b) on `[τ₁, t]` (as `firstTouch_of_cells`, with `B1b_twoC`); with `MemOthers` this is
   `Step3.BS … (bsConsts T τ₁ K) t`; `himp t` at `.b2core` gives `bsQ … .b2core τ ≤ c′ ≤ r`, i.e.
   (`supR_le_iff`, as in `qB2core_le_one`) the `s0` row with `r·0.0153`; `hchart` gives
   `|wD1 w| ≤ r·0.0153 + 1.1e-5 ≤ (r + 1e-3)·0.0153`, so `q ≤ r + 1e-3` on `[τ₁, t]`.
2. **Base.** `hinit` + `cells_B1` on `[τ₁, τ₁]` give B1(a,b) at `τ₁`; with `MemOthers τ₁` this is `BS τ₁`; step 1's
   tail gives `q(τ₁) ≤ r + 1e-3 < 1`. (This is why the `σ = τ₁` `TrajHyp` is built first, from init data only.)
3. `first_touch_real` (`a < b` is `hr`) gives `q ≤ 1` on `[τ₁, σ]`; then `hOJB σ`.
```
theorem contOn_beQ_bsOfMod …   -- copy of contOn_jetQ_bsOfMod with Φ := fun _ _ b _ => |b| / 0.0153 on [34.25, 60]
theorem trajObligationJ_bsCanon_of_be PC (hN) (hR : ArmRampS S) (hCore : ArmCoreS S) … :
    TrajObligationJB … → improve_statement … → TrajObligationJ …
```
`hchart` for `bsCanon` is `be0_of_s0` (A2) with `hα := B1cBox.alpha`, `hf0 := MemB2.f0`, `hGS`, `hG` from
`MemReg`, `ht` from `hsol`, and `hYm : 700 ≤ B.Ymax τ`. [check: `700 ≤ Ymax τ` needs `λ(τ) ≤ λ₁`, i.e. F2
(`a ≤ ¼`) on all of `[τ₁, τ]`; `hchart` is used only at times of a window on which `MemOthers` holds, so state
`hchart` with the window hypothesis `∀ τ' ∈ Icc B.τ₁ τ, MemOthers …` instead of the single time — existing lemma
`Zone3.ymax_ge_700_of_modLaw_BS` / `U1P.ymax_ge_of_modLaw` + `frameLaw_bsOfMod`.]
Exact-rational nodes: `r := 0.6`: `0.6 + 1e-3 < 1`; `1.1e-5 ≤ 1e-3·0.0153 = 1.53e-5` ✓. (With the present
`c′ = 0.473` the same lemma applies with `r = 0.473`.)
Risk: low–medium (first-touch skeleton is compiled once already; the new part is bookkeeping).

---
**`Traj/TrajInit.lean` — the case `σ = τ₁`** (120–180 lines; generic `BSData`).
```
theorem trajHyp_τ₁ {S : Shrinker} {D : SlowData} {B : BSData} {T : Cells.Table} {totS : Cells.Rhs} {s Cp Sp : ℝ}
    (hσ : S.sigmaTip ≤ 32) (hs : 0 < s) (hSp : Sp ≤ s) (hCp0 : 0 ≤ Cp) (hCp : 2 * Cp ≤ (T.twoC : ℝ))
    (hL : LamOf S D (B.alpha B.τ₁) (B.uAt B.τ₁) ≤ (T.Ly1 : ℝ)) (hal : |B.alpha B.τ₁| ≤ (T.alpha1 : ℝ)) :
    Cells.TrajHyp T totS B.τ₁ B.τ₁ s Cp Sp (Cells.trajOf S D B fun _ => 0)
theorem init_bsCanon … (hP : toFP (P τ₁) = P₁) (H : HandOffWith …) :
    LamOf … (B.alpha τ₁) (B.uAt τ₁) ≤ (Cells.A15.table.Ly1 : ℝ) ∧ |B.alpha τ₁| ≤ (Cells.A15.table.alpha1 : ℝ)
```
All integrals are over a degenerate interval (`intervalIntegral.integral_same`), `Ico τ₁ τ₁ = ∅`, continuity on
a subsingleton (`Set.Subsingleton.continuousOn`, as in `contOn_jetQ_bsOfMod`). `lyap_eq` = `lyap_stateOf`.
`init_bsCanon`: `H.h1_Lam`, `H.h1_alpha`, `handOffId_bsCanon`, `gsU_eq_of_handOff`, `Lam_congr_XS`
(the same identification gives the premise `hinit` of `trajObligation_bsCanon_of_jet`:
`(5e-8)² ≤ (5.3085e-8)²`).

---
**`Traj/TrajCanon.lean` — `TrajObligationJB` for `bsCanon`** (≈ 300 lines).
```
theorem trajObligationJB_bsCanon PC (hN : Hairclip.Num.TipS S) (hNE) (hNT) (hE02) (hSpec) (hMH)
    {K₀ : BSConsts} {P₁ : FramePt} (hP : toFP (P τ₁) = P₁) (H : HandOffWith S D.toSlowData γ θtip P₁ u θ h ϑ θend)
    (hFA : Flux2.Flux2Arith Flux2.flux2Consts_hairR)
    (hF : FluxObligation S D γ θtip τ₁ P B (Cells.bsConsts Cells.A15.table τ₁ K₀) (toWithTop τm) Flux2.flux2Consts_hairR) :
    TrajObligationJB S D.toSlowData γ θtip B K₀ (toWithTop τm) Cells.A15.table Cells.totS
```
with `s := FC.s − 1.32e-33`, `Cp := FC.Cp`, `Sp := FC.Sp`, `φ τ := muL * epsI * U1P.phi2 FC.toPhi2C (wSl … τ)`
for `σ > τ₁`, and `trajHyp_τ₁` for `σ = τ₁`. Fields for `σ > τ₁`:
`lyap_eq`, `x_nonneg` (`lyap_stateOf`, `stateOf_nonneg`); `Λ_cont`, `al_cont`, `G_int` (TrajCont); flux fields
from `Flux2.trajHyp_flux_fields_traj` (§4.2) with `Flux2Standing` from `flux2Standing_of_U1c` (`U1c_holds`,
`EIBox` from `StateBoxes`, `|a|, |b| ≤ 1e-6` from `MemF2`); `energy`: `lamRate_le` + the pointwise flux
inequality `μK₀ + με_I K₂ ≤ μ(FLUX0 + ε_I FLUX2) − FC.s + φ` (from `hF.k0_le`, `abs_k2_le_split`) +
`intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le` (derivative within `Icc τ₁ σ` at `x < σ` gives the
right derivative: `HasDerivWithinAt.mono_of_mem_nhdsWithin` with `Icc_mem_nhdsGT`); `alpha_ode` (AlphaODE);
`init_L`, `init_al` (`init_bsCanon`).
Exact-rational nodes (pass [calc]): `T.F0 = (1 − 10⁻¹²)·μ(FLUX0 + ε_I FLUX2)`, `10⁻¹²·μ(FLUX0 + ε_I FLUX2) =
1.312192e-33 ≤ 1.32e-33`; `FC.Sp = 1.055e-28 ≤ FC.s − 1.32e-33`; `2·FC.Cp ≤ A15.table.twoC`
(`A15.table.twoC = AEq.twoC` by `rfl` [check]).

---
**`Glue/EndgameCanon3.lean`** (100–150 lines).
`endgame_handOff''`: the statement of `endgame_handOff'` with `T := Cells.A15.table`, `totS := Cells.totS`,
`K₀ := hairK` (§5.4), the new premises `hE02`, `hSpec`, `hMH`, `hNT` (those not already inside `hMod`), and the
inner antecedent `Cells.TrajObligation …` **replaced by** `FluxObligation …`. Proof: obtain `τm`, `P` exactly as
`endgame_handOff'` does; under the antecedents `(hFl, hL, hIm, hLO)`,
`hO := trajObligation_bsCanon_of_jet … (trajObligationJ_bsCanon_of_be … (trajObligationJB_bsCanon … hFl) hIm)`,
then apply the inner implication of `endgame_handOff'`. (`hIm` is used twice.) When `fluxTraj_bsCanon` (§4)
exists, `EndgameCanon4` drops `FluxObligation` and adds `FluxShellNum`, `ChartNum`.

### 3.3 Sizes

| Unit | File | Lines |
|---|---|---|
| (ii) | `Traj/RepSlice.lean` | 200–300 |
| (iii) | `Traj/ModState.lean` | 250–350 |
| (iv) | `Traj/EnergyRate.lean` | ≈ 200 |
| (vi-a) | `Traj/AlphaODE.lean`, `Traj/TrajCont.lean` | 150 + 300–450 |
| (v) | flux, §4 | 3.2–5.2k (data 1.2–2k, `K₀`/`K₂` 1.3–2k, rest 0.7–1.2k) |
| (i) | `Traj/BeBoxInduction.lean` (+ A1, A2: 350–550) | 300–450 |
| — | `Traj/TrajInit.lean`, `Traj/TrajCanon.lean`, `Glue/EndgameCanon3.lean` | 150 + 300 + 130 |
| **without flux analysis** | (compiles to `endgame_handOff''`) | **2.3–3.2k** |
| **with flux and sharp chart** | | **7.4–11.3k hand + 1.5–3k generated** |

The audit's 5–7.5k did not count the Lean proofs of `K₀^OR ≤ K̄₀` and of the `K₂^OR` product bound
(F:lem:flux (a), (b)); they are not in the tree (`K0OR`, `K2OR` only occur on the right side of `ei_hair`) [read].

## 4. (C) `FluxTraj`

### 4.1 Statement (new leaf file `Flux2/FluxTraj.lean`; `Flux2/Flux2.lean` stays, marked deprecated in its header only if it is rebuilt anyway — it has no importers)

```
/-- **Per-trajectory flux data** (Lemma F:lem:data (b), (c) and Lemma F:lem:flux (a), (b) for ONE trajectory).
`w τ` is the tip remainder at time `τ` as a function on ℝ (for `bsCanon`: the U-1 slice `wSl D α uC τ`);
`(a, b)` are the graph-equation modulation parameters (`b = −b_frame`). No quantifier over states. -/
structure FluxTraj (S : Shrinker) (D : Step3.SlowData) (FC : Flux2Consts) (τ₁ τ' : ℝ)
    (α a b : ℝ → ℝ) (w : ℝ → ℝ → ℝ) : Prop where
  k0_le : ∀ τ ∈ Icc τ₁ τ', EIS.K0OR S D (α τ) (a τ) (b τ) (w τ) ≤ FC.K0bar
  k2_le : ∀ τ ∈ Icc τ₁ τ', |EIS.K2OR S D (α τ) (a τ) (b τ) (w τ)| ≤
      (FC.Dpt + (U1P.NOR (w τ) 4 + FC.a3 * U1P.NOR (w τ) 3)) *
        (FC.Xpt + (FC.x3 * U1P.NOR (w τ) 3 + FC.d110 * FC.N2bar * U1P.s2OR (w τ)))
  win_N3 : ∀ σ τ : ℝ, τ₁ ≤ σ → σ ≤ τ → τ ≤ τ' → ∫ u in σ..τ, U1P.NOR (w u) 3 ^ 2 ≤ FC.n3c + FC.n3s * (τ - σ)
  win_N4 : ∀ σ τ : ℝ, τ₁ ≤ σ → σ ≤ τ → τ ≤ τ' → ∫ u in σ..τ, U1P.NOR (w u) 4 ^ 2 ≤ FC.n4c + FC.n4s * (τ - σ)
  win_s2 : ∀ σ τ : ℝ, τ₁ ≤ σ → σ ≤ τ → τ ≤ τ' → ∫ u in σ..τ, U1P.s2OR (w u) ^ 2 ≤ FC.sig2c + FC.sig2s * (τ - σ)
```
In the same file, copies of the four lemmas with `hF : FluxTraj S D FC τ₁ τ' α a b w` in place of
`hN : NumFlux2 S D FC` (call sites `hN.win_N3 hs σ τ …` ↦ `hF.win_N3 σ τ …`, `hN.k0_le hs τ hτ` ↦ `hF.k0_le τ hτ`):
`abs_k2_le_split_traj`, `phi2_win_le_traj`, `flux2_I3p_traj`, `trajHyp_flux_fields_traj`. `Flux2Standing`,
`Flux2Arith`, `flux2Standing_of_U1c`, `phi2_continuousOn` are imported from `Flux2.Flux2` unchanged. ≈ 200 lines.
Do not import `Flux2.Flux2`'s `NumFlux2` into any hypothesis.

### 4.2 Why it is true for the real trajectory

Assumptions available on `[τ₁, σ]` in `FluxObligation`: `MemOthers` (so B2′ incl. `E^A_j ≤ 2Ê_j`; F1 = (BΦ);
F2 `|a|, |b| ≤ 10⁻⁶`; B1(c) `|α| ≤ 2.5e-4`, `|w| ≤ ½`), `Be0` and `MemB2.s1` (`|g| ≤ S^V_0`, `|g′| ≤ S^V_1/σ_min`):
these are exactly the standing hypotheses of `flux2_lemma_v44.tex:65` and the hypotheses of Lemma F:lem:data
(`:71–75`: S(A) bootstrap level `β_A = 2`, and (BΦ)). No B1(a,b) is used (`:87`).

- `win_N3`, `win_N4`: F:lem:data (b). `D^k g = z^A_k∘Y − D^k d − χ_k` on the shell (A6 `shellChart_bsCanon`,
  `k ≤ 4`); Minkowski in `L²(S×I)`; change of variable `y = Y(σ)` (`1 + ρ_c`); `εω ≥ 28·y_max⁻⁵` on `Y(S)` and
  (BΦ) = `MemF1` for `z^A_3, z^A_4`; `E^A_k ≤ 2Ê_k` for `k ≤ 2`; `d` tables; then `N_l² ≤ W(57)·M_l²`
  (`n3c = W57·m3c`: `1.3403048e-18 × 1.5795854e-5 = 2.11713e-23` ✓ [calc]).
- `win_s2`: F:lem:data (c): Agmon `s₂² ≤ ⅓M₂² + 2M₂M₃` is compiled (`U1cConcl.agmon`), then
  `2M₂M₃ ≤ M̄₂(λ_s + M₃²/λ_s)`, `λ_s = 1` (`sig2c = M̄₂·m3c = 1.99455e-8` ✓ [calc]).
- `k0_le`: F:lem:flux (a): `K₀^OR ≤ Σ κ⁽⁰⁾_l N̄_l² + K₀^nl + K₀^w` from the pointwise data (a) `N_l ≤ N̄_l`,
  `l ≤ 2`, the identity F:lem:def and the coefficient sups on `OR` under the standing boxes.
- `k2_le`: F:lem:flux (b): Cauchy–Schwarz `|K₂| ≤ ‖D₂v‖_W ‖X₂‖_W` with `‖D₂v‖_W ≤ 𝔇_pt + N₄ + 𝔞₃N₃`,
  `‖X₂‖_W ≤ 𝔛_pt + x₃N₃ + d₁₁₀N̄₂s₂` (Table F:tab:X; `N_l ≤ N̄_l` inside `𝔇_pt`, `𝔛_pt`).

The counterexample to `NumFlux2` (a time-independent oscillating `w`) does not satisfy (BΦ) or the `E^A` bounds;
it is not a trajectory of the flow under the members.

Constants: the certificate used the 4·N₂^ref constants (`Ê = (1.2115e-6, 1.04522e-4, 5.834e-2)`,
`C0 = (1.66341e-4, 116.35923)`, `C1 = (7.68394e-8, 0.260599875)`). The members give `2K₀.Eh`, `2(K₀.C0 k + K₀.C1 k·T)`.
With `hairK` (§5.4): `Eh ≤ Ê_ref4` ✓, `C0 1 = 1.6626e-4 ≤ 1.66341e-4` ✓, `C1 1 = 5.52694e-8 ≤ 7.68394e-8` ✓,
`C0 2 = 116.3593` (**above** by 5.9e-7), `C1 2 = 0.2605999` (**above** by 9.4e-8) → §4.4 node PF1.

### 4.3 Producer units

| Unit | File | Statement | Lines |
|---|---|---|---|
| F0 | `Flux2/FluxTraj.lean` | §4.1 | ≈ 200 |
| F1 | `Flux2/ConstsR.lean` | `flux2Consts_hairR` (re-chosen literals, §4.4) + `flux2Arith_hairR` by `norm_num` | ≈ 180 |
| F2 | `Traj/FluxShellNum.lean` (generated) | `structure FluxShellNum (S) (D) (B : Finset ℝ) : Prop`: sups over `x ∈ [57, 60]` and the standing boxes of the coefficient functions of `X₀`, `X₂`, `D₂v` (`κ⁽⁰⁾_l`, `ϰ₂`, `d_•`, `d^a_•`, `d^b_•`, `A₀, A₁`, `c̄`, `c̄₁`, `z_i`, `𝔞_i`, `ω_W`, `W(57)`); source `flux2_coef.json`; `@cert` tags | 250–400 |
| F3 | `Traj/FluxDataPt.lean` | `fluxPt : … → ∀ τ ∈ Icc τ₁ σ, ∀ l ≤ 2, MOR (wSl … τ) l ≤ Mbar l ∧ NOR (wSl … τ) l ≤ Nbar l` | 400–700 |
| F4 | `Traj/FluxDataWin.lean` | `fluxWin : … → win_N3 ∧ win_N4 ∧ win_s2` | 800–1300 |
| F5 | `Traj/FluxK0.lean` | `k0_of_pt : FluxShellNum → (pointwise `N̄`) → boxes → K0OR … ≤ FC.K0bar` (one time, any regular `w` smooth on `[57,60]`) | 600–900 |
| F6 | `Traj/FluxK2.lean` | `k2_of_pt : … → |K2OR …| ≤ (Dpt + N₄ + a₃N₃)(Xpt + x₃N₃ + d₁₁₀N̄₂s₂)` | 700–1100 |
| F7 | `Traj/FluxCanon.lean` | `fluxObligation_bsCanon : ChartNum → FluxShellNum → … → FluxObligation …` | ≈ 150 |

F5, F6 are one-time statements about a function `w` with pointwise boxes **and the three numbers
`N_l(w) ≤ N̄_l`** as hypotheses; they do not depend on the chart block and can be written at once. They need the
closed forms of `deriv (cAt …)`, `deriv (NlowAt …)`, `deriv (W ζ v)` on `(57, 60)`, which exist
(`Flux2/U1cKGuarded.lean`: `zOR`, `orMainSmooth`, `orNlowSmooth`, `orK2Smooth`, `NlowD`, `cutoffDer`).
F3, F4 need A6.

### 4.4 Exact-rational pre-check nodes (gate PF, Python, before F1–F6)

- **PF1 (windows).** Replay `flux2_data.py`'s `m3c, m3s, m4c, m4s` in the form Lean will prove (Minkowski with
  the fixed weights `θ_i` of `flux2_data.json`, `σ_min = 54.75`, `y_max = 57.76`, `1 + ρ_c`, the `hairK`
  literals `2(C0 k + C1 k T)`, `2·Eh`, the `d` tables at `|α| ≤ 2.5e-4`, the shell chart literals), then
  `n = W57·m`. Requirement: `≤` the literals of `flux2Consts_hairR`.
- **PF2.** `Σ κ⁽⁰⁾_l N̄_l² + K₀^nl + K₀^w ≤ K0bar`, `𝔇_pt ≤ Dpt`, `𝔛_pt ≤ Xpt` with 6-digit outward
  `FluxShellNum` literals.
- **PF3 (`Flux2Arith` at the re-chosen constants).** Current state [calc, `tools/flux_arith_room.py`]:
  `2Cp ≤ twoC` has room 3.39e-5; the six window literals can be inflated uniformly by at most **3.98e-5**;
  `n4c` carries 89 % of `C″`, `n3c` 11 %, `sig2c` 1e-12; `Sp ≤ s` has room ×9.8e6; `s ≤ F₀ − μK̄₀ − με_I K₂^pt`
  has room 5.8e-6 but `s` is free downward. **Proposal for `flux2Consts_hairR`:** window literals
  `n3c, n3s, n4c, n4s, sig2c, sig2s` = certified value × (1 + 1e-5), 6 digits up; `N̄_l`, `K0bar`, `Dpt`, `Xpt`,
  `K2pt` = certified × (1 + 1e-4); `s := 1.0e-21`; `Cpp`, `Spp`, `Cp`, `Sp` recomputed. Check: `2·Cp ≤ 5.304e-26`.
- **PF4.** `1.312192e-33 ≤ 1.32e-33` and `Sp ≤ s − 1.32e-33` ✓ [calc].
- If PF1 needs more than 3.98e-5: stop and report (the only fixed number is `A15.table.twoC`, inside the kernel
  table check; it cannot move).

Risks for (v): size; the level-4 chart (A4); the K₀ integration-by-parts identity (`flux2_forms.json`
`level0_moved/pairs/stuck`) has no written Lean-shaped derivation — do a sympy flux identity first (pattern of
`EI2` `T8_level2_identity`). `k0_le`'s truth for the real trajectory rests on the paper's (a); it is no longer
asserted for arbitrary `w`.

## 5. (D) Lean edits from the re-tune and from D6

### 5.1 Check of `LITERAL_TABLE.md` against the tree [calc, `tools/check_literals.py`, output `tools/check_literals_out.json`]

Every old literal of the table was searched by mantissa in all `.lean` files (so `4.8735e-6`, `4.8735·10⁻⁶`,
`48735/10^10` are all caught). Result: **the code occurrences listed in the table are complete for the literals
it lists** (the only unlisted hits are comments: `BSMembers.lean:64, 65, 265`, `Glue/InitGapInst.lean:22`,
`LemmaU/Closure.lean:13`, `K6/LemmaD.lean:11, 89, 119`, and two unrelated numbers in `EIS/ConstS.lean:255`,
`EIS/NumW.lean:149`, `C1/Gamma0Data.lean:569` — do not touch those).

### 5.2 What the table misses

1. **`SAProof/Leaf.lean:48–70`** — the rational `score_le` witnesses depend on `Ehdisp 2`. With `0.0567904`:
   `S0_Ehdisp_le` still holds; `S1_Ehdisp_le` and `S1_2Ehdisp_le` **fail** (`Y ≤ y²` short by 2.46e-5)
   [calc, `tools/check_leaf_scores.py`]. New witnesses (12 digits, exact check passes):
   - `S1_Ehdisp_le`: `y := 104460337107 / 20000000000000`, bound `12954561899 / 125000000000` (= 0.103636495…);
   - `S1_2Ehdisp_le`: `y := 104460337107 / 10000000000000`, bound `73282068529 / 500000000000` (= 0.146564137… < 0.148, ×1.0098).
   `SA_leaf_holds` uses them through `linarith` against `0.6`, `0.52`, `0.148`: still true.
2. **`SAProof/LeafBox.lean:24, 33, 42`** — besides the output witnesses the table lists, each `rsup_le_of` call
   has `Ab :=` (lines 33, 42: `1.043606673398617513881e-4`, `5.678573186973525089707e-2`; line 24's `Ab` is
   the table's "LeafCore example" number) and the square-root witness `w :=` (`1.0931…e-3`, `1.0215…e-2`,
   `2.3829…e-1`). All change. Do not hand-edit: regenerate with a **copy** of
   `writeup/lean_wp/WP23a/tools/{leaf_witness.py, gen_leaf.py, gen_leaf_lean.py}` (set `N2sup` to the new values,
   change the assert `≤ 0.056789` to `≤ 0.0567904`, `C1₁` to `5.52694e-8`).
3. `LemmaU/Closure.lean:44` are **lower** bounds (`4.8735e-6 ≤ K.Bh 0`, …; `Bfine_le_two_Bh`). They stay true
   for the new `B̂`; leave them unchanged.
4. `C0₂ ≤ 116.3593`, `C1₂ ≤ 0.2605999` (`LeafBox.lean:127–146`) are on the `4·N2ref` box and do not move ✓.
5. **Blast radius** (not in the report) [calc, `tools/rdeps.py`]:

| File | importers | heavy modules hit |
|---|---|---|
| `SA/Consts.lean` | 225 | `C1Main`, `FlowIend`, `SymInst` |
| `SA/Statement.lean` | 222 | same three |
| `SAProof/LeafCore.lean` (line 59 is an `example`) | 198 | same three |
| `K6/NumericsK6.lean` / `K6/LemmaD.lean` | 143 / 110 | none |
| `LemmaU/B3bcStrict.lean`, `Spec.lean`, `Glue/BootstrapInst.lean` | 39, 38, 42 (all `Glue`/`Traj`/`Far`) | none |
| `SAProof/LeafBox.lean`, `SAProof/Leaf.lean` | 7, 6 | none |
| `BSMembers.lean` (comment lines 64, 65, 265) | 411 | all three — **do not edit, not even comments** |

### 5.3 The edit list (mechanical)

**Batch E-A (in place; one rebuild of 46 light modules — 38 `Glue`, 4 `LemmaU`, 2 `Traj`, `Far.SlopeEqInst`, `Zone3.Assemble` [calc] — no heavy module). Apply before any new `Traj`/`TipRay`
module is compiled.**

| File:line | Edit |
|---|---|
| `Glue/BootstrapInst.lean:139–144` | `bsC'`: `.b1c => 0.9`, `.f2 => 0.5`, `.b2core => 0.6`, `.b3bc => 0.52` (`.b2E j => K.Eh j` unchanged); docstrings `:134–138`, `:299–300`. `bs_gap` proof (`norm_num`) unchanged. |
| `LemmaU/B3bcStrict.lean:260, 296, 331, 359` | `hBh`/`hB*` literals → `4.92217e-6`, `5.64998e-4`, `0.370787` |
| `LemmaU/B3bcStrict.lean:261, 263, 265` | `S_le_crude`: conclusion `S1U Bc ≤ 0.204196`; `m := 5.27354e-5`; `m := 0.014474` (`S0U Bc ≤ 0.0128` kept) |
| `LemmaU/B3bcStrict.lean:270, 297, 360` | `hBf`/`hB*` literals → `4.87165e-6`, `2.62614e-4`, `0.02582` (`S_le_fine` witnesses `3.58e-5`, `2.6058e-3` and conclusions kept: smaller hypotheses) |
| `LemmaU/B3bcStrict.lean:327–352` | `b3bc_strict_crude`: ratio `0.51 → 0.52` at `:340` (three occurrences in the conclusion) and `:350` (`r := 0.52`); docstring `:325`. Nodes [calc]: `hc0 0.0353 + 0.0128 ≤ 0.078`; `hc1 p·0.0353 + 0.204196 = 0.2404 ≤ 0.2704`; `hf0 0.06 + 0.0128 ≤ 0.078`; `hf1 p·0.06 + 0.204196 = 0.265672 ≤ 0.2704`; `hc2/hf2 0.0128 ≤ 0.0832`. |
| `LemmaU/B3bcStrict.lean:355–378` | `qB3bc_le_048`: conclusion `Glue.qB3bc B τ ≤ 0.48` (was `≤ Glue.bsC' K .b3bc`, which was `0.48` by `rfl`); body unchanged. Add `qB3bc_le_052` from `b3bc_strict_crude` (copy of the last 8 lines, no `hBf`, `hEf`). |
| `LemmaU/Spec.lean:286` | `hBh` literals → new `B̂` |
| `LemmaU/Spec.lean:287–294` | conclusion stays `≤ Glue.bsC' K .b3bc`; finish with `(qB3bc_le_048 …).trans (by show (0.48 : ℝ) ≤ 0.52; norm_num)`. Optional second lemma `b3bc_improve_of_uCrude'` from `qB3bc_le_052` without `hUf`. |
| `LemmaU/Spec.lean:50–52`, `LemmaU/Closure.lean:35–37` | `BhFine`, `Bfine` → `4.87165e-6`, `2.62614e-4`, `0.02582` (both; `Zone3/Assemble` consumes `Bfine`, `Spec` produces `BhFine`) |
| comments | `B3bcStrict:16, 19, 20, 258, 268`, `Spec:47`, `Closure:13` (same files, free) |

After E-A, in `b3bc_strict_048` the calls `hc1`, `hf1` use `S1 crude ≤ 0.204196`: `p·0.0353 + 0.204196 = 0.2404 ≤
0.48·0.52 = 0.2496` ✓ (×1.038, as the report says).

**Batch E-B (new files; no rebuild of anything existing).**

| New file | Content |
|---|---|
| `SA/ConstsR.lean` | `N2_0R := 0.071470642948610723`, `N2_1R := 0.3301399719288424`, `N2_2R := 5.0625469789651517`, `N2supR`, `EhdispR := ![1.2004e-6, 1.0442e-4, 0.0567904]`; `@cert file=s1spec/step3nl_v4c_lemmaU_bhat101/out/lemmaU_bhat101_cert.json key=facts.N2sup.*`, `facts.Ehat.*` |
| `SA/LeafR.lean` | `SA_leaf_statementR` = `SA_leaf_statement` with `N2supR`, `EhdispR`, `C1₁ ≤ 5.52694e-8` (items 2, 5 verbatim) |
| `SAProof/LeafBoxR.lean` | generated (item 2 of §5.2): `eh_box_supR` with witnesses `1.200304741791982613664e-6`, `1.044131233530296298465e-4`, `5.679037841708414094632e-2`; `C0_0_supR … C1_1_supR`; re-export `C0_2_ref4`, `C1_2_ref4` |
| `SAProof/LeafR.lean` | `S0_EhdispR_le` (old witnesses), `S1_EhdispR_le`, `S1_2EhdispR_le` (new witnesses, §5.2), `SA_leaf_holdsR` |

The old `N2sup`, `Ehdisp`, `SA_leaf_holds`, `LeafCore.lean:59`, `K6/NumericsK6.lean`, `K6/LemmaD.lean` are left
as they are. They remain true closed arithmetic about the old supersolution; `K6/LemmaD` is the WP-K6 prototype
and has no consumer outside `K6/` [read]. Record this in GAPS as "stale, superseded by the `…R` declarations".
The table's rows for `SA/Consts:324–332`, `SA/Statement:166, 184`, `LeafBox`, `LeafCore:59`, `NumericsK6:54, 74,
90, 91`, `LemmaD:95, 112, 113` are thereby **not applied in place**.

**Alternative E-B′ (in place, if the lead prefers one name per constant):** apply all table rows plus §5.2
items 1–2, and `K6/LemmaD.lean:95` (`k1`), `:112–113`. Cost: one rebuild of ≈ 370 modules including the three
heavy ones (8–11 GB each). Do it in the same batch as E-A or not at all.

### 5.4 Instantiation (new leaf `Glue/HairConsts.lean`, ≈ 200 lines)

```
/-- the certified constants of the bootstrap (re-tune bhat101). `alphaBar`, `Lbar`, `twoC` are overwritten by
`Cells.bsConsts`. -/
def hairK : BSConsts where
  alphaBar := fun _ => 0      Lbar := fun _ => 0      twoC := (Cells.AEq.twoC : ℝ)
  Eh := fun j => match j with | 0 => 1.2004e-6 | 1 => 1.0442e-4 | _ => 0.0567904
  Bh := fun j => match j with | 0 => 4.92217e-6 | 1 => 5.64998e-4 | _ => 0.370787
  C0 := fun k => match k with | 0 => 1.1328e-6 | 1 => 1.6626e-4 | _ => 116.3593
  C1 := fun k => match k with | 0 => 1.5226e-9 | 1 => 5.52694e-8 | _ => 0.2605999
theorem hairK_Eh_pos : ∀ j : Fin 3, 0 < hairK.Eh j
theorem hairK_K6 : ∀ j < 3, H2thr j + H2fthr j ≤ 2 * hairK.Eh j
theorem hairK_C0 : 0 ≤ hairK.C0 1 ∧ 0 ≤ hairK.C0 2
theorem hairK_Bh : hairK.Bh 0 ≤ 4.92217e-6 ∧ hairK.Bh 1 ≤ 5.64998e-4 ∧ hairK.Bh 2 ≤ 0.370787
theorem lbarPeak_A15 : LbarPeak Cells.A15.table          -- from tableCheck_A15; `Glue/GS2Boot.lean:79–86` gives the route
```
`T := Cells.A15.table` (hand-off gives `|α₁| ≤ 1.5e-4`), `totS := Cells.totS` (`JointScaling Cells.totS` is a
theorem; `CellsCert Cells.totS Cells.A15.table` stays a premise, Cert3).
`C0 1`, `C1 1` are the `N2supR` leaf values (below the flux certificate's inputs, §4.2). [check: the F1 part of
`late_open`/`SA_F1_holds` must produce `≤ C0of N2 HOdat k + C1of … T ≤ hairK.C0 k + hairK.C1 k T`; at `k = 1`
this is `C0_1_supR`, `C1_1_supR`; at `k = 2` `C0_2_ref4`, `C1_2_ref4`.]
`lbarPeak_A15` is ≈ 100 lines and may be left as the existing premise `hLP` if it resists.
`NumU`: `def NumUHair : Prop` generated from `lemmaU_bhat101_cert.json` `numU_literals.values` (233 literals) by
the Lemma U package M10; it is not used by anything in this design. Until M10 exists keep `NumU` a parameter.

## 6. (E) Parallel plan

Constraint: one `lake` process at a time (≈ 3 GB, 20–30 s per light module). Agents write in parallel; compiles go
through one queue (the `lq.sh` lock of the earlier sessions). No two agents write the same file; every unit above
is one or more **new** files except batch E-A.

**Wave 0 — sequential, before anything else compiles** (≈ 1 h wall).
E-A (one Sonnet agent; the three `LemmaU` files and `BootstrapInst`), then one rebuild of the ≈ 45 importers
(`Glue.*`, `Traj.*`; `Glue/TipEnergy` alone is ≈ 450 s). Nothing else may hold the queue meanwhile. Writing for
wave 1 can start during the rebuild.

**Wave 1 — six writers in parallel, disjoint files** (compile queue shared).

| Agent | Model | Files | Depends on |
|---|---|---|---|
| W1 | Opus | `TipRay/Gen.lean`, `TipRay/Crude.lean` (A1, A2) | E-A built |
| W2 | Opus | `Traj/RepSlice.lean` → `Traj/ModState.lean` → `Traj/EnergyRate.lean` (ii, iii, iv; one chain, one agent) | E-A built |
| W3 | Opus | `Traj/TrajCont.lean`, then `Traj/AlphaODE.lean` (writes against the statement of `modBoundsR2_wSl`, compiles after W2's (iii)) | — / W2 |
| W4 | Opus | `Flux2/FluxTraj.lean`, `Traj/TrajInit.lean`, `Traj/BeBoxInduction.lean` (generic part `trajObligationJ_of_be`) | — |
| W5 | Sonnet | E-B (`SA/ConstsR`, `SA/LeafR`, `SAProof/LeafBoxR`, `SAProof/LeafR`), `Glue/HairConsts.lean` | — |
| W6 | Opus (+ Fable statement review of A5) | gate A0 (Python), `TipRay/Transport.lean` (A3) | — |
| W7 | Sonnet/Opus | gate PF (Python, §4.4), then `Flux2/ConstsR.lean` (F1), `Traj/FluxShellNum.lean` (F2) | — |

**Wave 2** (after W1, W2, W3, W4 compile): one Opus agent: `BeBoxInduction` `bsCanon` part, `Traj/TrajCanon.lean`,
`Glue/EndgameCanon3.lean`. **Milestone M-A: `endgame_handOff''` compiled** with inner antecedents
`FluxObligation`, `launch`, `improve`, `late_open`. In parallel: W6 continues with A4, A5 (after gate A0 passes
and the A5 statement review); two Opus agents on `Traj/FluxK0.lean` and `Traj/FluxK2.lean` (F5, F6; after gate PF
and F2).

**Wave 3**: A6; then `FluxDataPt`, `FluxDataWin` (F3, F4; one agent each, disjoint files); then `FluxCanon` (F7)
and `EndgameCanon4`. **Milestone M-B: `TrajObligation` discharged** (modulo `improve`, by design D1). A6's
`rampChartC_bsCanon`/`coreChartT_bsCanon` then serve the `SAHypT` producers (audit step 3).

Reviews (Fable, read-only, short): statements of `TrajObligationJB`, `FluxObligation`, `FluxTraj` before wave 2;
`ChartNum` and `FluxShellNum` field lists before A6/F3; one review at M-A.

File-conflict check: the only existing files touched after wave 0 are none. `Flux2/Flux2.lean`,
`Traj/JetInduction.lean`, `Traj/StateBoxes.lean`, `Traj/PairingsD2a.lean`, `Traj/JoinE02.lean`,
`Glue/TipRayCompare.lean`, `Glue/EndgameCanon2.lean` are imported, not edited.

## 7. Risks and things not verified here

1. **A4 level 3–4 expression size** (high). Gate A0 decides. Fallback for the shell: bound the shell chart terms
   by a crude-but-small route (an arm premise at the 1e-9 level instead of the certified 1e-36), which the flux
   tolerance (3.98e-5) permits; the ramp/core have no such fallback.
2. **Flux windows vs `twoC`** (medium): total room 3.98e-5; PF1 must confirm the Lean-shaped replay fits.
3. **`improve` is now a premise of the `TrajObligation` producer** (accepted, D1). If `improve` is later
   restated, `trajObligationJ_of_be` only needs `bsQ .b2core ≤ r` with `r + 1e-3 < 1` on windows where `BS` holds.
4. `totS` continuity (medium): possible non-constant denominators.
5. [check] items in the text: `ModNum` contents vs the new premises; `A15.table.ac/twoC = AEq.*` by `rfl`;
   `700 ≤ Ymax τ` lemma for `MemOthers` windows; the α-level of `chart4_shell.py`; `ArmRampS` coverage for
   `tip_ray_first_ramp`; `SA_F1_holds` against `hairK.C0/C1`.
6. Not checked: the proofs of the listed existing lemmas (statements only); that `U1X_holds` can be called with
   `𝒪 := OMod` exactly as `U1_holds` is in `contOn_jetQ_bsOfMod` (same hypotheses by reading the two statements);
   `k0_le` beyond the paper's argument; the truth of `ChartNum` at the Lean-shaped boxes (gate A0).
7. The re-tune report's claim that all existing `Zone3`/`H6` proofs survive the lowered `Bfine` "by monotonicity"
   was not re-derived here; the E-A rebuild will show it.

## 8. Tools (`tools/`)

- `check_literals.py` (+ `check_literals_out.json`) — `LITERAL_TABLE.md` vs every `.lean` file, mantissa search.
- `check_leaf_scores.py` — exact-rational check of the `score_le` witnesses of `SAProof/Leaf.lean` at old/new
  `Ehdisp`; prints new witnesses.
- `rdeps.py` — reverse import closure sizes (which modules rebuild if a file is edited).
- `flux_arith_room.py` — exact replay of `Flux2Arith` at `flux2Consts_hair` and the room for re-chosen literals.
