# SCOPE_FAR_ENERGY.md — producers for `Zone3M1Hyp.far_cover` and `.energy` (2026-12-07, read-only scoping)

Tags: **V** = verified by reading source; **D** = inferred (re-check before relying). No Lean was run.

## 0. Headline
1. **STATEMENT DEFECT (V for the source facts, D for the maths): `far_cover` is false as stated.**
   It quantifies over *every* `θ` of the closed curve, but the ray graph `S.rayPt y (B.h (τ,y))` describes only
   the arm `x > 0` (`DefsChart.lean:132–136`: "Only the arm `x > 0` is stated; the other arm is its mirror image").
   `SymAbout` is `γ(s, θtip − θ) = conj γ(s, θtip + θ)` (`U1/Defs.lean:66`), `rayDir = e^{iθ∞}` is not real
   (the `b`-terms in `Far/RayGraphEq.lean` use `rayDir.im`). A mirror-arm point at rescaled distance `|Γ| ∈ [130, ~700]`
   is `conj(rayPt y h)`, which is not on the ray graph, so it must satisfy the `Kfar` disjunct
   `|κ_phys| = |κ_Γ|/λ ≤ Kfar`; since `κ_Γ(y) → κ_{S₁}(y) ≠ 0` and `λ → 0`, no fixed `Kfar` works.
   **Fix (baseline statement change, needs lead/Opus review):** add a mirror disjunct
   `(∃ y ∈ Icc Y₀ Y₁, conj (c θ) = S.rayPt y (h y) ∧ |curv c θ| ≤ Cray / y)` to `M1.FarCover.cover`
   (`M1Regions.lean:47`), `Zone3.Zone3M1Hyp.far_cover` (`Zone3/Assemble.lean:423`) and the antecedent of
   `endgame_handOff` (`EndgameCanon.lean:288–295`). `far_phys` needs ~15 more lines (`‖conj z‖ = ‖z‖`, so the
   bound `|Γ| ≤ 1.5y + 65` is unchanged). `energy` has no such defect.
2. No new fixed-number certificate is needed (D): all constants are free (§3), so every non-certified bound
   (sup of `k`, `k′`, `ψ̂₃″`, `ĥ₂″` on compacts, `inf ρ` on `[0,60]`) comes from compactness.
3. Nothing is a genuine mathematical gap once (1) is fixed. Unformalised pieces: length decrease of CDF
   (paper [P]), far-family coverage at `t > t₁` beyond `700λ₁` (paper "as in v3.2 (H5)" [H]), curvature of a B4
   graph arc, curvature on the ray chart, the tip-region `L²` curvature bound. Estimate ≈ 3.2k lines (2.5k–5k).

## 1. Definitions and consumers (a)
* `EnergyRegions` (`M1Regions.lean:144`, V):
  `∃ a b, a ≤ b ∧ b ≤ a + 2π ∧ ∫_a^b κ² |c′| ≤ Etip/ℓ ∧ (∀ θ ∈ Icc b (a+2π), |κ θ| ≤ Crest/ℓ + Kfar) ∧ ∫_0^{2π} |c′| ≤ L₁`
  (physical slice `c0 = γ(t(τ),·)`, `ℓ = λ(τ)`).
* `Zone3M1Hyp` (`Zone3/Assemble.lean:420–428`, V): fields `gs2` (produced: `regOpenGS2_bsCanon_table`),
  `far_cover`, `energy` — exactly the forms quoted in `endgame_handOff`.
* `hairclipConsts Cray Kfar` (`M1Assemble.lean:36`, V): `abar = 1e-6, Cp = 1e-6/(¼−1e-6), Θ = 6.782, ℓ = 20.53,
  ρtip = 13.2, R = 130, Cfar = 3·Cray, Kfar`.
* Consumers (V): `far_cover` → `buildM1Inputs_of_BS` field `far.cover` (`Assemble.lean:456`) → `FarCover` →
  `M1.far_phys` (`M1Regions.lean:69`) → `TrappedCoreL.far`. `energy` → `M1Inputs.energy` → `energy_of_regions`
  (`M1Regions.lean:150`) → `TrappedCoreL.energy` (`M1Assemble.lean:114–118`). Both enter via
  `Zone3.m1Inputs_of_BS` = `M1.endgame_of_BS ∘ buildM1Inputs_of_BS` (`Assemble.lean:463–486`).

## 2. The paper's argument and ingredients (b, c)
Sources: `s1spec/writeup/lemmaU/bulk/fix27_texts_v44/continuation_v44.tex` §3 table (l.57–68), proof of
Prop. C:prop:global (l.85–95, regions (i)/(ii)), §5.3 (l.103–109); `WP11_REPORT.md` items 4–5 (V).
* Region (i) tip, `x ≤ 16.25`: `∫κ_Γ² ds_Γ` bounded by `‖w̃‖_ρ, ‖w̃″‖_ρ` (B1, `Λ ≤ L+2C′`); only `L²`.
* Intermediate/core/zones I–II: pointwise `|κ_Γ| ≤ C/y` via `(f, y f_y) → κ` (B2′ `|yf_y| ≤ 0.52` on `[28,60]`,
  B3U(b) `|yf_y| ≤ 0.52` on `y ≥ 56, r < 253λ₁`).
* Zone III and beyond: B4 `|h_xx| ≤ K` per member ⇒ `|κ_phys| ≤ K/L ≤ 0.3/(50λ₁)` (cone 0.18/50, far 0.3/113).
  Coverage of `r ≥ 150λ₁` "by the far family as in v3.2 (H5)" — **[H], no argument in the paper for t > t₁**.
* Length: "CDF decreases length, `L(t) ≤ L(t₁)`" [P] (l.85).
* The mirror arm is never discussed for the far field (all statements "arc by arc", one arm + symmetry).

Ingredient table:
| Ingredient | Status |
|---|---|
| Members on `modDom τ₁ (durOf τ₁ τm)` | `bsCanon_members'` (`Glue/BootstrapCanon2.lean`), used in `EndgameCanon.lean:241` — V |
| `Λ ≤ (5.3085e-8)²` at every τ | `hK : LbarPeakK` + member B1(b), as in `mem_BmodM_of_mem` — V |
| regular representative of `wAt` | `exists_regular_wAt` (EIReg = C⁴ on (−1,61)) — V (used in EndgameCanon) |
| tip-chart points have `‖Γ‖ ≤ 65` | computation inside `anchor_le_65` (`Assemble.lean:100`), only for `x₀ ∈ [0,60]`; generalise — V/missing |
| tip→ray link on `x ∈ [34.25,60]` | `tip_to_ray`, `tip_ray_key` (`Glue/TipRayCompare.lean:305,399`), stated at `Ymax = 700` — V; general-τ form missing |
| `ArmCoreS` (`rayY(Γx) ≈ x − yShift` on [28,60]) | already a premise of `endgame_handOff` — V |
| zone-III points lie on member arcs at `t(σ)` | `zone3Cover_bsCanon` (`Glue/Zone3CoverLate.lean:734`) — V |
| arcs overlapping at `t₁` keep overlapping | `H6.meet_and_mem_of_handoff_overlap` (`H6/EndFace.lean:610`) — V (needs `Horizon … ā ≤ 2.14e-7`; reuse the `coneFam'/farFam'` unit trick of Zone3CoverLate — D) |
| open–closed arc membership along a path | `mem_arc_of_preconnected'` (`Zone3CoverLate.lean:64`) — V |
| curvature reparam / graph / rotation-scaling | `Gauge.curv_reparam`, `curv_graph`, `curv_affine` (`Gauge/Reparam.lean:65,114`, `Gauge/Scale.lean:31`), `M1.curv_rescale` — V |
| graph function of an arc | `Gauge.graphFn_spec`, `dx_one_graphFn` (`Gauge/Gauge.lean:218,245`) — V |
| curvature of a normal graph over `S₁` | `GraphOpReparam.lean` ("curvature, then the two arclength derivatives") — D, check |
| ray-chart C² regularity at general τ | `contOn_ϑ_bsOfMod`, `U1dVConcl` (`Θ_smooth`) used in Zone3CoverLate — D |
| curvature of a B4 graph arc ≤ K/L | **missing** |
| `|κ_Γ(ϑ(y))| ≤ |fD y|/y` on the ray chart | **missing** |
| far arcs cover `(ϑ(τ,Ymax), θend]` at `t(τ)` | **missing** (the [H] step) |
| `θend` in its own arc at `t(τ)` | **missing** (easy: `γ(t,θend)` real, tangent there imaginary ⇒ `ξ_C = 0`) |
| curvature/speed symmetry under `SymAbout` | **missing** (small) |
| length decrease `∫|γ_θ(t)| ≤ ∫|γ_θ(t₁)|` | **missing**; nothing in tree (grep for length monotonicity: none) — V |
| a-priori far-field curvature bound for the flow | **not needed**: B4 (`OApriori`, a member) supplies it — V |

## 3. Constants (d)
V: `{Etip Crest Cray Kfar L₁ : ℝ}` are implicit universally quantified arguments of `endgame_handOff`, with only
`0 ≤ Etip, Crest, Cray, Kfar` (no condition on `L₁`). `EndgameConclusionL` (`EndgameCore.lean:94–126`) reads only
`k.abar, k.Cp, k.Θ, k.ℓ, k.ρtip` — never `Cfar`, `Kfar`, `R`. So any values that make the antecedents true may be
chosen; they may depend on `S, D, γ, P₁` (all fixed before `τm, P` are produced), not on `τ`.
Paper values: `K_far = 0.3/(50λ₁)` (`EndgameCore.lean:51`, continuation l.94); `C_ray`, `C_rest`, `E_tip`: "finite
geometric constants, not certified" (continuation l.142); `L₁ = L(t₁)`.
Planned choice (D): `Cray = 0.52`, `Kfar = 0.006/λ₁` (≥ 0.0036/λ₁ cone, 0.00266/λ₁ far), `Crest = 0.52/28`,
`Etip` = compactness constant of M9, `L₁ = ∫_0^{2π}|∂_θγ(t₁,·)|`.

## 4. Plan (e) — light modules, dependency order
All under `lean/CWFlow/Hairclip/` (new dir `FarEnergy/`), importing only `CWFlow.Hairclip.*` (which already pull
`CWFlow.Curve.Arclength` for `IsCDF`; nothing new from `CWFlow.Curve.*` / `CWFlow.HairclipGlue.*`). No `…Hyp`
structure; every premise is a member, a flow fact, a hand-off fact or an existing fixed-number predicate.

**M0 — statement fix (baseline, Opus review; ~40 lines diff).** Mirror disjunct in `FarCover.cover`,
`Zone3M1Hyp.far_cover`, `endgame_handOff`; `far_phys` gets a third case. Rebuilds light M1/Zone3/Glue chain only.

**M1 `FarEnergy/Sym.lean` (~120).**
`abs_curv_reflect (hγ : IsCDF I γ) (hs : SymAbout I γ θ₀) (ht : t ∈ I) θ : |curv γt (θ₀-θ)| = |curv γt (θ₀+θ)| ∧ ‖deriv γt (θ₀-θ)‖ = ‖deriv γt (θ₀+θ)‖`;
`farEnd_real … (he : θend = θ₀ + π ∨ θend = θ₀ - π) : (γ (t,θend)).im = 0 ∧ (deriv γt θend).re = 0`.

**M2 `FarEnergy/ArcCurv.lean` (~300).** Curvature on a graph arc:
`curv_le_of_arc (hγ : IsCDF I γ) (hsub : Icc t₁ t ⊆ I) (hJ : GraphArc γ C t₁ t um up) (hA : HypA C.X ((t-t₁)/C.L^4) K K (graphFn γ C t₁ um up)) : ∀ u ∈ Icc (um t) (up t), |curv (fun θ => γ (t,θ)) u| ≤ K / C.L`
(+ corollary `B4 … t → … ≤ 0.0036/λ₁` for both families). Uses `graphFn_spec`, `curv_reparam`, `curv_graph`, `curv_affine`.

**M3 `FarEnergy/RayCurv.lean` (~250).** For `B = bsCanon …`, members at τ:
`∀ y ∈ Ioo yG0 (B.Ymax τ), |curv ((B.P τ).curve γ) (B.ϑ (τ,y))| ≤ |B.fD τ y| / y`; hence `≤ 0.52/y` on
`[28,60]` (B2′.f1) and on `{56 ≤ y, λy < rChi λ₁}` (B3U(b)). Needs ray-chart C² at τ (provider: D, see table).

**M4 `FarEnergy/EndArc.lean` (~150).** `θend ∈ Icc (um t) (up t)` for the far member centred at `θend`, any
`t ∈ [t₁, t(τ)]`: `mem_arc_of_preconnected'` on the time path with `Φ ≡ θend`; `ξ_C(γ(s,θend)) = 0` by M1.

**M5 `FarEnergy/FarChain.lean` (~350).** Union of far arcs at `t` is an interval:
`∀ θ ∈ uIcc θa θend, ∃ θc ∈ farCentres ϑ₁ θend, ∃ C um up, IsMemberCyl … θc (113 λ₁) 2 C ∧ GraphArc γ C t₁ t um up ∧ HypA … ∧ θ ∈ Icc (um t) (up t)`
whenever `θa` lies on some far arc at `t`. Proof: centres `m` near `c` satisfy `θm ∈ A_c(t₁)`, `ξ_m(γ(t₁,θm)) = 0`,
so `meet_and_mem_of_handoff_overlap` gives `A_c(t) ∩ A_m(t) ≠ ∅`; a family of intervals over a connected index
set with locally-meeting members has preconnected union. Premises: `H5` (hand-off), `MemB4`, F2+FrameLaw horizon.

**M6 `FarEnergy/RayToFar.lean` (~150).** `B.ϑ (τ, B.Ymax τ)` lies on a far arc at `t(τ)` (far centre `ϑ₁ 490`):
extract the far case of `zone3Cover_late_of` (if its internal lemma is private, restate; D).

**M7 `FarEnergy/ParamCover.lean` (~300).** Parameter bookkeeping at τ (both signs of `θend − θ₀`, via
`HandOffWith.far_end` and the `GRayWith` direction conjunct): every `θ ∈ uIcc θ₀ θend` is `θ(x)`, `x ∈ [0,60]`, or
`ϑ(τ,y)`, `y ∈ [z₆₀, Ymax]` with `28 ≤ z₆₀ ≤ 60`, or in `uIcc (ϑ(τ,Ymax)) θend`; and `‖Ψ x (u x)‖ ≤ 65` on
`[-60,60]` (generalised `anchor_le_65`). Needs a general-`Ymax` form of `tip_to_ray`.

**M8 `FarEnergy/FarCoverProd.lean` (~250).** Producer of the (fixed) `far_cover` for `bsCanon` with
`Cray = 0.52`, any `Kfar ≥ 0.0036/λ₁`: M7 splits; `|Γ| ≥ 130` excludes the tip chart and forces `y ≥ 43`; ray part
M3 or (`λy ≥ rChi λ₁`) `zone3Cover_bsCanon` + M2; beyond `Ymax` M6+M5+M4+M2; mirror arm M1; periodicity.

**M9a `FarEnergy/LengthPt.lean` (~200) + M9b `FarEnergy/LengthDecr.lean` (~250).**
`length_antitone (hγ : IsCDF I γ) (hsub : Icc s t ⊆ I) (hst : s ≤ t) : ∫ θ in 0..2π, ‖deriv (γ(t,·)) θ‖ ≤ ∫ θ in 0..2π, ‖deriv (γ(s,·)) θ‖`
from `IsCDF.vel`: `∂_t|γ_θ| = κ·κ_ss·|γ_θ|`-type identity (M9a), differentiation under the integral and periodic
integration by parts `∫ κ (κ_s)_θ = −∫ κ_s² |γ_θ| ≤ 0` (M9b). Trajectory fact, proved — not a certificate.

**M10a `FarEnergy/GraphCurvBound.lean` (~200).** On `|x| ≤ 60`, `|k u| ≤ ½`, `|u′| ≤ 1`:
`|curv (fun x => S.Psi x (u x)) x| ≤ C_S (1 + |u″ x|)` and `‖d/dx Ψ(x,u x)‖ ≤ 3`, `C_S` from compactness of `k, k′`.
**M10b `FarEnergy/TipL2.lean` (~350).** Uniform `∫_{θ₀}^{θ(60)} κ_Γ² |Γ′| ≤ Etip₀` from: `Λ ≤ (5.3085e-8)²`
(`∫_0^{xχ0} ρ w″² ≤ Λ/ε`, `ρ ≥ ρ_min > 0` by compactness), `ValidityBox.strip` on `[xχ0, xχ1]`, `MemB2.s1` on
`[34.25,60]`, `u = w + αψ̂₃ + α²ĥ₂` (`|α| ≤ 2.5e-4`, compactness for `ψ̂₃″, ĥ₂″`), regular representative
(`exists_regular_wAt`, `eq_gsU`), change of variables `x ↦ θ(x)` + `curv_reparam`.

**M11 `FarEnergy/EnergyProd.lean` (~200).** `EnergyRegions (γ(t(τ),·)) (λ τ) (2·Etip₀) (0.52/28) Kfar L₁`
with `[a,b] = [2θ₀ − θ(60), θ(60)]` (orientation-swapped if `θend < θ₀`): tip integral = `2×` M10b by M1, rescaling
`∫κ_phys²|c′| = λ⁻¹∫κ_Γ²|Γ′|`; rest pointwise via M7/M3/M2/M5/M6/M4 and M1; length via M9 with
`L₁ = length(γ(t₁))` (needs `[t₁, t(τ)] ⊆ Iend`, from `hin`/`flowIend_of_maxCDF`).

**M12 `Glue/EndgameFarEnergy.lean` (~150).** `endgame_handOff'`: `endgame_handOff` with the two antecedents
discharged (constants chosen inside, existential over them in the conclusion or fixed as above).

Total ≈ 40 + 120 + 300 + 250 + 150 + 350 + 150 + 300 + 250 + 450 + 550 + 200 + 150 ≈ **3.26k lines**
(range 2.5k–5k; risk concentrated in M5, M10b, M9).

## 5. Unverified / risks
* D: `GraphOpReparam.lean` contents (normal-graph curvature formula) — not opened.
* D: provider of C² ray-chart regularity at general τ (`U1dVConcl.Θ_smooth`, `contOn_ϑ_bsOfMod`) and of the
  identity `slopeD = y·deriv slopeOf` off `τ₁` (only `slope_diff_τ₁` seen).
* D: whether `zone3Cover_late_of`'s far-490 case is extractable without re-proof (M6).
* D: `normRhoSq`/`wTilde` integrate over a range containing `[0, xχ0]` with `χ ≡ 1` there (M10b).
* D: θ-orientation facts (`GRayWith` last conjunct) suffice for M7 without new chart lemmas.
* The mirror-arm defect (§0.1) should be confirmed by the lead before M0 is applied.
