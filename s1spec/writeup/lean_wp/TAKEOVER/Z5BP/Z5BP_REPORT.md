# Z5BP report: unit Z5b, (A4) `mirror_statement` PROVED

Dec 9, 2026. New file only: `lean/CWFlow/Hairclip/Zone3V2/Mirror.lean` (362 lines, sha256 d24466d8f4b45432…; copy `Mirror_final.lean`).
Compiled with `lq_hc.sh`: rc=0, 0 warnings (`final_Mirror.log`). `Statements.lean` unchanged (sha 3a0ccfcb… = ZV2B post). No commits.
Token scan clean (no sorry/admit/axiom/native_decide/implemented_by/maxHeartbeats). Imports: `Zone3V2.Statements` + two Mathlib files
(`Analysis.Calculus.Deriv.Star`, `Analysis.Calculus.IteratedDeriv.Lemmas`) - light.

## Results
- `mirror_holds : mirror_statement` (statement as written; IsCDF premise is not even used, only `t₁ ∈ I`, `Icc t₁ t ⊆ I`).
- Q5: `refl_of_symAbout` (U1.SymAbout θ₀ ⇒ reflection about c = θ₀), `refl_of_symAbout_end` (IsCDF periodicity + `θend = θ₀ + π ∨ θend = θ₀ - π`,
  the exact form of `HandOffWith.far_end.1` ⇒ reflection about c = θend). Corollaries `mirror_symAbout`, `mirror_end` (the three transports at those c).
- Guards (all `[propext, Classical.choice, Quot.sound]`): mirror_holds, mirror_end, mirror_symAbout.

## Route (matches R_ZS §1.3)
- `ReflAbout I γ c := ∀ s ∈ I, ∀ φ, γ(s, 2c−φ) = conj γ(s, φ)` (the statement's premise).
- `deriv_refl`: c′(2c−θ) = −conj c′(θ) (deriv_comp_const_sub + deriv.star, no differentiability needed); `isMemberCyl_mirror`: the member cylinder at
  2c−θ′ is `Cyl.mirror` of the one at θ′ (`Cyl.mirror_mirror` involution).
- `xi_mirror_conj`/`eta_mirror_conj`: ξ′(conj z) = −ξ(z), η′ = η. `graphArc_mirror`: arc [um, up] over D ⇒ arc [2c−up, 2c−um] over `Cyl.mirror D`.
- `graphFn_mirror`: h′(τ, x) = h(τ, −x) on [0,T]×[−X,X] (via `Gauge.graphFn_spec` uniqueness).
- `iteratedDerivWithin_negRel`/`NegRel`: ∂ₓᵏ h′(τ,x) = (−1)ᵏ ∂ₓᵏ h(τ,−x) for k ≥ 1 at EVERY x (off the closed base both sides are 0 via
  non-UniqueDiffWithinAt) - so MemberDev's [−1,1] needs no `1 ≤ X`.
- Transfers: abs, abs of differences, integrals of squares over (−a, a) (`integral_comp_neg`); `NegRel.hypA`, `NegRel.hypI`, `oData_mirror`,
  `oHandOff_mirror`, `oApriori_mirror`, `memberDev_mirror`.

## Notes
- `Cyl.mirror` lives in namespace `Zone3V2` (not `Gauge.Cyl`), so dot notation `D.mirror` does not work; write `Cyl.mirror D`. Simp lemmas
  `Cyl.mirror_X/L/z0/e` (rfl) added.
- Not reviewed. No statement change needed.
