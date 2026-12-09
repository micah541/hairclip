# Z5AP report: unit Z5a, cone regime — `h6GeomCone_v2_statement` PROVED

Dec 9, 2026. Repo `/mnt/c/Users/micahw/hairclip`, untracked dir `lean/CWFlow/Hairclip/Zone3V2/`. New files only; no
commit; `Statements.lean` unchanged (sha 3a0ccfcb… = ZV2B post).

**Result:** `Zone3V2/ConeThm.lean`: `theorem h6GeomCone_v2_holds : h6GeomCone_v2_statement` (the v2b statement, as
typed). The axiom guard (`#guard_msgs`) checks `[propext, Classical.choice, Quot.sound]`. The token scan of the 13 new
files finds no sorry, admit, axiom, native_decide, implemented_by or maxHeartbeats. No `decide`.

**No v2c statement or `hϑc` premise was needed.** The cone regime never uses the ray chart at times after t₁:
- the strip and the member regions are plane sets, cut by the linear hand-off ray coordinate `Yh`;
- the member arcs meet `J_C` from a common t₁ chart point (`ϑ₁(300)`, `ϑ₁(380)`, `ϑ₁(420)`).

The premises `U1.SymAbout` and `θend = θ₀ ± π` are unused. So are `0 ≤ sS, kS, nS`; the bounds hold anyway.

## Files (compile order; each rc=0, logs `final_*.log`)
| file | content |
|---|---|
| ConeT1 | `Yh`, `dCyl s` (axis s·rayDir; `ξ = sλ₁Yh`), `axis_sign` (one orientation sign for all centres, via the IVT on `rayY(γ_θ)≠0`), `unit_bounds`, `chart_mem_arc` |
| ConeDev | `memberDev_cone'/far'` (devC/devF from (F2) via the shifted families, no Horizon), `member_C0`, `member_h_le`, `meet_of_overlap_H` (fork of `meet_and_mem_of_handoff_overlap` with a height premise instead of Horizon) |
| ConeLocal | `pt_on_arc`, `arc_pt`, `slope_tq`, `slice_smooth`, `slice_lip`, `curv_local` (local frame change of curvature via `FC.frame_jets`/`curv_id`) |
| ConeCover | `posE_on_arc`, `cover_mem`, `covered` (point of J_C with \|Yh−y_m\| ≤ regHalf lies on J_M with \|x_M\| ≤ 1) |
| ConePoint | `ang_mul`, `arctan_lip`, `slope_transfer`, `abs_g2_le`, `drift_real`, `deriv_lip`, `deriv_cs` |
| ConeMember | `member_point`: slope ≤ tan(arctan 0.08+d₁+m₂Δ), L_C\|k\| ≤ (1+s₀²)^{3/2}m₂ᶜ+(L_C/L_M)(d₂+n₃√Δ). The end-face drift (EndFace §4 had only the numbers) is written out: p′, p_e, Δx ≤ d₀·0.16/0.9742 |
| ConePiece | `segment_L2` (frameChange_holds on one x-interval, β=π/6), `member_n` (Minkowski n₃+d₃), `piece_scale`, `add_le_tanAdd`, `iDW_Icc_sub` |
| ConeCase | `MemberHyp`, `memberCase`, `memberSegment` |
| ConeL2 | `exists_memberCyl`, `chart_xi_bound`, `l2_split`, `strip_lo/hi` |
| ConeMk | `mkMemberHyp` (meet from the common t₁ chart point) |
| ConeMain | numbers (`sCov_eq`, `kCov_eq`, `sCov_ge`, `kCov_ge`, `K3_ge`), `Ed_abs`, `hY_of`, `psi_eq` |
| ConeFinal | `TauData`, `cone_pt` (case split Yh<252 strip / ≤340 m300 / ≤420 m380 / far 490), `psiProps`, `seg3/38/49`, `branch_pos/neg` (both orientation signs), `cone_l2` |
| ConeThm | setup (three members) and the theorem; t = t₁ case from C's own (H5) data |

## Numbers
- The exact pre-check `z5a_pre.py` (Fractions, nice 19, address space capped at 800 MB) gives 43/43 PASS; output in `z5a_pre.json`.
- Covering uses `Cover.regions_cuts` and `cone_base_hi` exactly as stated (N4). Lean derives some quantities differently from the gate; the gate's numbers are not used:
  - Piece lengths come from the slope of ψ (48.5 ≥ 50·0.97). The x-lengths are 90.7, 82.5 and 115 (x₄₂₀ ≥ 0.7), against 100, 85 and 115.
  - Drift: Δx ≤ 3.73e-4 (cone) and 1.53e-4 (far). The angle drift is ≤ 1.12e-5 against dAng 1.6e-5. The curvature drift is n₃√Δ ≤ 8e-5 against dCurv.
  - Tightest margin: x₄₂₀ ≥ 0.7, which gives 115 ≤ lenC490 = 115 with equality. The true bound is 0.72998 (113.5).
- The member at the far centre ϑ₁(490) is a member of `farCentres` (left endpoint). No `hfar` premise is needed.

## Findings
1. None blocking for the cone part. The end-face drift of H6 step 4/5 is now proved, not only numerically sized.
2. `meet_and_mem_of_handoff_overlap` and `memberDev_cone/far` require `Horizon` (ā ≤ 2.14e-7). Here they are bypassed:
   - the meet lemma is a fork with a height premise;
   - the member deviations use the `coneFam'`/`farFam'` shift.
   The far part (Z5 far) can reuse `ConeDev`/`ConeCase`/`ConeMk`.
3. Not used by the cone part: `UFineStrip`'s nonnegativity premises, symmetry, and the far-end premise.

## Records
- LOG.md;
- z5a_pre.py/json;
- final_*.log (in-order rebuild: 13 files, rc=0; only 6 unused-variable lint warnings; 3165 lines);
- SOURCES_SHA256.txt.
