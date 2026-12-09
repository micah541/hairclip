# Z4P log (unit Z4, ufineStrip2_statement)

- Dec 9: read R_ZS/REVIEW_ZS.md (1.5, Z4), Z0/Z0_REVIEW.md §3, ZS/ZS_REPORT.md, ZV2B/ZV2B_REPORT.md,
  Statements.lean (v2b), H6/Defs.lean (UFineStrip), BSMembers.lean, Defs2Families.lean, Gauge/Defs.lean,
  HandOff.lean (IsCharts), DefsChart.lean (IsRayChart), Shrinker.lean, Glue/Zone3CoverLate.lean.
- Planned the proof: time map -> arc identification -> window Sobolev -> pointwise/L2 conversion.
- STOP at step 2 (arc identification for t > t1): not derivable from the premises (see Z4P_REPORT.md).
  The premise that is missing is the one Glue.zone3Cover_late_of / cover_core already take:
  hϑc : ContinuousOn (fun p => B.ϑ p) (regionV B.τ₁ τ' yG0 B.Ymax).
- No Lean file written, nothing compiled, no python run (no number was at issue).

## Round 2 (coordinator approved v2c, Dec 9)
- StatementsC.lean: `ufineStrip2c_statement` (v2b + hϑc after PathData), `ufineStrip2c_of_v2b`. rc=0.
- AssembleC.lean: `memB4_closure_v2c` (takes the v2c Z4 hypothesis, + hϑc). rc=0.
- Z4Discharge.lean: `hϑc_bsCanon` (σ>τ₁: Glue.contOn_ϑ_bsOfMod; σ=τ₁: single slice, ray chart C¹). rc=0 after 1 fix.
- Z4Arc.lean: `axis_τ₁` (PathData form of axis_angle_handOff), `arc_in_chart` (cover_core pattern with
  y₁=y_c + interval/IVT argument: every point of J(t(τ)) is ϑ(τ,y), y∈[14,Ymax]). Hand-off ray coordinate on J in
  (112,568)λ₁ (crude |ξ|+|η| ≤ 187.62λ₁), chart ends ≤14.00001λ₁ / ≥699.99999λ₁. rc=0 after 3 fixes.
- Z4Reg.lean: `ray_jets` (h C³ at interior y; y h″ = z₁+pU, y² h‴ = z₂−z₁+(p²−p)U). rc=0.
- Z4Win.lean: `PsiU_ext_ge`, `win_energy_ext`, `win_sob_ext` (extended window [s_ρ−ln(150/145), s_ρ+ℓ₁]). rc=0.
- Z4Jet.lean: `jets_base` (FC.frame_jets on a nbhd, rewritten to within-base derivatives), `jets_bounds`
  (sign-free: |G′|≤s_S, |G″|≤(1+s_S²)^{3/2}λ|g″|, |G‴|≤(1+s_S²)²λ²(|g‴|+3(|u|+s_S)g″²), D²≤1+u²). rc=0.
- Z4L2.lean: `l2_mink`, `int_inv4_le`, `int_zlog_le`, `ywin_bound`. rc=0.
- Z4Core.lean: `nWin_scale`, `psi_pt`, `pt_jets`, `l2_change` (integral_image_eq_integral_abs_deriv_smul on the
  measurable set P = base ∩ X⁻¹[Y_a,Y_b]), `fin_alg`, `strip_core`. First version hit the 200000-heartbeat limit
  (per declaration) -> split into lemmas; rc=0.
- Z4Glue.lean: `slice_contDiff` (graphGauge; t₁=t' via arcExtend + graphFn_zero), `xi_cylPt`, `cyl_ray_coords`,
  `U1At_exp`, `log_in_win`, `ray_window`. rc=0.
- Z4Main.lean: `time_pick`, `geom_slice`, `window_slice`, `slice_main`, **`ufineStrip2c_holds`**. rc=0.
- Z4Closure.lean: `memB4_closure_v2c_Z4` (closure with Z4 discharged; conditional on Z5 cone/far only).
- Numbers: no new literal; all new numeric facts are exact Lean (norm_num/linarith) or reuse N2/N3
  (`wminExt_le_WU`, `strip_numbers`); no python pre-check needed beyond those of ZS.
