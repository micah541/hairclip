# Z4P report: Z4 — v2b not derivable (round 1); v2c PROVED (round 2)

(Round 1 text below; round 2 at the end.)

# Round 1: `ufineStrip2_statement` (Z4) — STOPPED, not provable from its premises as typed

Dec 9, 2026. No Lean file written, nothing compiled, nothing edited. Only this report and LOG.md.

## The gap (arc identification at times after t1)

The conclusion is about **every** B4 graph arc `J(t) = [um t, up t]` of a cone member, at every `t ∈ [t1, t(τ')]`.
The input `UFine` is about the **chosen** ray chart `B.ϑ(τ, ·)`, `B.h(τ, ·)` at `τ` with `t(τ) = t`. To use one for the
other, every strip point of `J(t)` must be a point of the chart arc `R(τ) = B.ϑ(τ, [14, Ymax τ])`.

The review's simplification (R_ZS 1.5: cone-base points have hand-off ray coordinate in [146.514, 533.486], so `J(t)`
contains neither end of `R(τ)`) is correct but only gives "`J(t) ⊂ R(τ)` **or** `J(t) ∩ R(τ) = ∅`" (two parameter
intervals). Excluding the disjoint case needs one point of `J(t) ∩ R(τ)`, i.e. a continuity argument in `τ`
starting from `J(t1) ∋ θc = ϑ₁(y_c) = B.ϑ(τ₁, y_c)`.

None of the premises ties `B.ϑ(τ, ·)` at different `τ` together:
- `PathData.reg` gives `MemReg` (`IsCharts`) separately at each `τ`; `PathData.theta1` is at `τ₁` only;
- `StripReg` gives regularity in `s` at each fixed `τ`; `UFine`, `MemB4`, `H5`, `AxisAngles` say nothing about it.

Uniqueness of the ray chart at a fixed `τ` would also do (charts would then coincide with a continuous family). It
needs shrinker numerics: two admissible charts starting at different tip-arc points force a tip-arc point with
`rayY ≥ Ymax ≥ 700`. That is excluded only by `Num.TipS` (`rayY ≤ 184` on the tip arc; `Glue/RegClosedRay`
`sec_unique`/`arm_rayY_lt`). `S` is an arbitrary `Shrinker` here, with no numeric premise. So the chart at `τ > τ₁`
may be another admissible arc, disjoint from `J(t)`. Then the conclusion is about an arc on which no premise gives
better than B4's `(¼, 0.18, 0.18)`. That is weaker than `(0.163, 0.051, 0.0589)`.

I did not construct a formal counterexample, because it would need an actual flow with two admissible chart arcs. The
claim is: no derivation from these premises exists by the route of Z0 §3.2 / R_ZS 1.5, and I see no other route.

## The fix (one premise; already the standard one in the repo)

`Glue.zone3Cover_late_of` and `Glue.cover_core` (Zone3CoverLate.lean:371, :530) solve exactly this step. They take

```lean
(hϑc : ContinuousOn (fun p : ℝ × ℝ => B.ϑ p) (regionV B.τ₁ τ' yG0 B.Ymax))
```

`Glue.contOn_ϑ_bsOfMod` (Zone3CoverLate.lean:625) already discharges it for `bsOfMod`/`bsCanon`, from
`Num.TipS`, `SigmaTipBox`, `SymAbout`, the modulation solution clause and `a ≤ ¼`. The consumer
`memB4_closure_v2` is used in the same glue as `zone3Cover_late_of`, so the feed costs nothing new.

Recommended v2c (new definition, e.g. `ufineStrip2c_statement`; Statements.lean not edited): the v2b text plus `hϑc`
after `PathData`. With it the arc-identification step works as follows:
- `Φ(τ) = B.ϑ(τ, λ₁ y_c / λ(τ))` is continuous, and `Φ(τ₁) = θc`;
- `Glue.mem_arc_of_preconnected'` with `Glue.eta_cone` (C0 deviation, |η| ≤ 37.6135λ₁; from (F2) via `frame_bounds`,
  `horizon_shift`, so no Horizon premise) and `xi_le_of_ray` gives `Φ(τ) ∈ J(t(τ))`;
- the review's end-point bounds then give `J(t) ⊂ R(τ)`.

This is the cover_core pattern with `y₁ = y_c` (base offset 0). No uniqueness or shrinker numerics are needed.

## Other checks while reading (no further defects found)
- The time map is fine: `t(·)` is continuous and increasing (FrameLaw, `t' = λ⁴`).
- The `R(τ)` endpoints have hand-off ray coordinates of about 14 and 700 (λ decreasing under (F2), drift
  ≤ 1e-5), so they lie outside the cone base.
- `253/1.5 ≤ 168.67`, so the second StripReg window is inside UFine's centre range.
- The `L²` conjunct integrates an indicator of `stripPart`. If it is not integrable, its value is the junk 0, which
  is still a valid bound.

## Needs a decision (main session / Micah)
Approve the v2c premise `hϑc` (new statement; `memB4_closure_v2` would take the v2c hypothesis). Then Z4 can be
proved. Estimate: 1.5–3k lines (arc identification ~300, extended windows + Sobolev ~500, pointwise conversion ~400,
L² conversion ~600, glue). The numbers N2/N3 are already proved in Strip.lean.


---

# Round 2 (coordinator approved v2c, Dec 9): **`ufineStrip2c_statement` PROVED**

All new files in `lean/CWFlow/Hairclip/Zone3V2/` (untracked; no existing file edited, nothing committed):

| file | content |
|---|---|
| StatementsC.lean | `ufineStrip2c_statement` = v2b + `hϑc : ContinuousOn B.ϑ (regionV B.τ₁ τ' yG0 B.Ymax)` after PathData; `ufineStrip2c_of_v2b` |
| AssembleC.lean | `memB4_closure_v2c` (v2c Z4 hypothesis, + `hϑc`) |
| Z4Discharge.lean | `hϑc_bsCanon`: `hϑc` for `bsCanon` from the standard bsCanon glue premises + `BS σ` (σ>τ₁: `Glue.contOn_ϑ_bsOfMod`; σ=τ₁: single slice) |
| Z4Arc.lean | `axis_τ₁`, `arc_in_chart` (every point of J(t(τ)) is ϑ(τ,y), y∈[14,Ymax τ]) |
| Z4Reg.lean | `ray_jets` (h C³; y h″ = z₁+pU; y²h‴ = z₂−z₁+(p²−p)U) |
| Z4Win.lean | `PsiU_ext_ge`, `win_energy_ext`, `win_sob_ext` (extended windows, `wminExt`, S0X/S1X) |
| Z4Jet.lean | `jets_base`, `jets_bounds` (sign-free frame-change bounds; uses Z0P's `FC.frame_jets`) |
| Z4L2.lean | Mathlib-only L² tools: `l2_mink`, `int_inv4_le`, `int_zlog_le`, `ywin_bound` |
| Z4Core.lean | `nWin_scale`, `psi_pt`, `pt_jets`, `l2_change`, `fin_alg`, `strip_core` |
| Z4Glue.lean | `slice_contDiff`, `xi_cylPt`, `cyl_ray_coords`, `U1At_exp`, `log_in_win`, `ray_window` |
| Z4Main.lean | `time_pick`, `geom_slice`, `window_slice`, `slice_main`, **`Z4.ufineStrip2c_holds : ufineStrip2c_statement`** |
| Z4Closure.lean | `memB4_closure_v2c_Z4`: the B4 closure conditional only on Z5 cone/far |

Route (as approved): time map by IVT; arc identification on the cover_core pattern (Φ(τ)=ϑ(τ,λ₁y_c/λ(τ)),
`mem_arc_of_preconnected'`, `eta_cone`, `xi_le_of_ray`), then interval/IVT: J(t) ⊂ ϑ(τ,[14,Ymax]) because points
of J have hand-off ray coordinate in (112,568)λ₁ and the chart ends ≤14.00001λ₁, ≥699.99999λ₁; affine relation
cylinder↔ray (rotation c+is = conj(rayDir)·e, scale 50κ); `|s| ≤ AX_cone|c|` from AxisAngles at y_c; pointwise
jets on a base neighbourhood; windows ρ=150λ₁ (strip part r≤(253/1.5)λ₁) and ρ=(253/1.5)λ₁; L² by the 1-D change of
variables on the measurable set P = base ∩ X⁻¹[145.99999κ, 252.00001κ] (no interval structure needed), y-split at
(253/1.5)κ, Minkowski, `nWin` scaling κ^{-3/2}; final numbers from `strip_numbers` (N3). No new literals; all new
numeric facts are exact Lean arithmetic, so no new python pre-check (N2/N3 pre-checks of ZS apply).

Checks: final in-order rebuild of all 12 files rc=0 (logs `final/final_*.log`); token scan (sorry/admit/axiom/
native_decide/implemented_by/maxHeartbeats) 0 hits; axiom guards `[propext, Classical.choice, Quot.sound]` on
`hϑc_bsCanon`, `arc_in_chart`, `ray_jets`, `win_sob_ext`, `jets_bounds`, `jets_base`, `ywin_bound`, `strip_core`,
`ray_window`, `slice_contDiff`, `cyl_ray_coords`, `ufineStrip2c_holds`, `memB4_closure_v2c`, `memB4_closure_v2c_Z4`.
Remaining warnings: 2 unused-variable linter hints (Z4Jet `hF`, Z4L2 `ha0`). Hashes: `SOURCES_SHA256.txt`.

Notes for review/glue:
* `hϑc_bsCanon` takes exactly the premises of `Glue.zone3Cover_bsCanon` (Num.TipS, SigmaTipBox, SymAbout, modulation
  solution clause, `BS σ`); the τ-window is `[τ₁, σ]` with `σ < τmod`.
* Z4 uses only the cone half of H5 and of B4, and `AxisAngles` only on [300,380].
* Statement unchanged otherwise; v2b `ufineStrip2_statement` remains unproved (and, per round 1, not derivable).
