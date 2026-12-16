# LU_Z3D: producer of `Glue.ZoneIIIData` (Dec 12 2026) — log

## 0. Unit plan (sizes = Lean lines, estimates)
Fields of `ZoneIIIData (bsCanon …) σ` (`Glue/EndgameCanon5.lean:60`): seg3, box_out, boxIII, ramp, intIII.

| unit | content | size | status |
|---|---|---|---|
| Z3D-0 | gate G1: exact (Fraction) Lean-shaped arithmetic of the reductions below; gate G2: route check of the open fields at the CURRENT repo literals (padded Spec box/rampN2, devC/devF = D5A R1, nIIIneed from N2supR2) from the D5A arb outputs | py ~150 | this session |
| Z3D-1 `Z3D/Z1Ident.lean` | `|sDer 1 (vA τ) (log y)| ≤ |fD τ y| + p|U(α,y)|` for `y ∈ [14, Ymax τ]`, **no smoothness premise** (case split on differentiability; non-differentiable ⇒ deriv = 0) | 60–100 | this session |
| Z3D-2 `Z3D/Seg.lean` | `seg3` from `boxIII` (+ Lemma dU inputs, λ ≤ λ₁): zone-III part of `box_seg` | 80–120 | this session |
| Z3D-3 `Z3D/BoxOut.lean` | `box_out` from member B3U(b,c) (λy < 253λ₁) + a **new smaller open premise** `boxOutIII`: `|f| ≤ 2/5, |fD| ≤ 9/10` on `y ∈ [350,700]`, `λy ≥ 253λ₁` (700-box b0 0.2276, b1 0.5423 gives ×1.76/×1.66) | 80–140 | this session |
| Z3D-4 `Z3D/Reduce.lean` | `ZoneIIICore` (boxIII, boxOutIII, ramp, intIII) and `zoneIIIData_bsCanon_of_core` (hZ-shaped: ∀ τm P, ModPath → … → ZoneIIIData) | 100–200 | this session |
| U2 member selection (4 members incl. far 650.25 centre) | D5A U2 | 400–800 | open |
| U3 deviations at members (memberDev_cone'/far') | D5A U3 | 150–300 | open |
| U4 t₁ slope ψ₀ (H3 windows + chained far) | D5A U4 | 400–700 | open |
| U5 cyl→ray pointwise b0/b1/bz → `boxIII` (room b0 only 1.7e-5 rel at R1!), 700-box → `boxOutIII` | D5A U5 | 800–1400 | open |
| U6 piece L² (A_P + ‖B‖_{L²(W)})² | D5A U6 | 800–1300 | open |
| U7 `intIII` by R6 (room ×1.33/×1.31/×1.084) | D5A U7 | 300–600 | open |
| U8 `ramp` k ≤ 2 whole pieces; k = 3 frame jets order 4 + time change (room N²₃ only 2.3e-5 rel at R1, minus 3.1e-6 horizon) | D5A U8 | 600–1000 | open |
| U9 Lemma R | D5A U9 | 1.5–3k | open |
| U0b exact rational replay of U5–U8 numerics (Lean-shaped tan/atan/log/pow bounds) | py 300–500 | open, **required before U5–U8 proofs** |

Order this session: Z3D-0 → Z3D-1 → Z3D-2 → Z3D-3 → Z3D-4.

## 1. Gate (Z3D-0), Dec 12
- `gate/z3d_gate.py` → `gate/out/z3d_gate.json`, `out/z3d_gate.log`. Python -I, nice 19, <50 MB, <1 s.
- **G1 (exact Fraction, every Lean literal of Box.lean): 21/21 PASS.** Thinnest: `p·U700 ≤ 0.1651` path, Z1 of boxOutIII `0.9 + 0.1651 ≤ 1.166` (×1.095); `350 ≤ 1.202³²` (×1.03).
- **G2 (route rooms of the open fields at the CURRENT repo literals; arb values from D5A gate outputs, NOT an exact Lean-shaped replay): 12/12 PASS**, but thin:
  - boxIII b0 room **1.74e-5** rel (0.10032 is unchanged by the u_export pad), b1 7.7e-4, bz 8.3e-4 (route R1 = repo devC/devF, chain 1/4-cell scan);
  - ramp N²₀..₂ 5.5e-4 / 7.2e-4 / 7.1e-4; **N²₃ 2.3e-5** (and needs Lemma R; horizon costs 3.1e-6);
  - boxOutIII (new literals 2/5, 9/10) vs chain 700-box: ×1.76 / ×1.66 (route R0);
  - intIII via R6: ×1.335 / ×1.309 / ×1.084.
  - Consequence: U5 (boxIII b0) and U8 (N²₃) need Lean bounds within ~1e-5 relative of the chain formulas; an exact Lean-shaped replay (U0b) is required before those proofs.

## 2. Lean, Dec 12
- `Z3D/Box.lean` (rc=0, 95 s, no messages, 3 guards std): `z1A_abs_le` (no smoothness premise), `seg3_of_boxIII`,
  `boxOutIII_input` (def), `abs_Uprof_le700`, `boxOut_pt`, `boxOut_of_parts`.
- `Z3D/Reduce.lean` (rc=0, 30 s, no messages, 3 guards std): `ZoneIIICore`, `zoneIIIData_of_core`,
  `zoneIIIData_bsCanon_of_core`, `endgame_handOff₇` (= `endgame_handOff₆` with `hZ` → `hZc : … → ZoneIIICore`;
  signature generated from EndgameCanon6 text, only the hZ block replaced).
- Both compiled one at a time via lq_hc.sh. No edits to tracked files.

## 3. Status at hand-back (Dec 12)
- Fields DONE as theorems from smaller inputs: `seg3` (from boxIII), `box_out` (from B3U(b,c) + new `boxOutIII_input`).
- `endgame_handOff₇` (Z3D/Reduce.lean): `hZ` replaced by `hZc : … → Z3D.ZoneIIICore` (boxIII, boxOutIII, ramp, intIII); no new premise.
- OPEN: boxIII, boxOutIII, ramp, intIII (D5A U2–U9 + U0b). Recommended next: U0b exact replay first (decides whether
  b0 (room 1.7e-5) and N²₃ (2.3e-5) need a pad + Lemma U consumer recheck), then U2–U4, U9, U5–U8.
- Neither new file is in an aggregator. (REPORT.md not written: the agent harness forbids report files; the report was
  returned to the caller.)

## 4. D5A Wave 1 (`U0b`, `Z3D/Arith`, `Z3D/Member`, `Z3D/T1Slope`)
- **`U0b` (`TAKEOVER/LU_U0B/tools/u0b_replay.py`):** exact `Fraction`/`isqrt` replay (`EXIT_CODE=0`, `8.83 s`). Confirmed Route `R1` (`H6.devC`, `H6.devF`, `H6.cone_C0_dev`, `H6.far_C0_dev`) passes all 13 `boxIII`/`boxOutIII`/`ramp`/`intIII` checks with zero Lemma O edits and zero `LemmaU/Spec` padding when using `tanAdd_sharp` + `ell1_ge_sharp` (`0.4054651`) + continuous `(H3)` windows (`N=8`, `+1.95e-4` rel room on `boxIII.b0`, `+3.84e-5` on `ramp.N2_3`, `+8.36%` on `intIII`).
- **`CWFlow/Hairclip/Z3D/Arith.lean`** (`30s`, `EXIT_CODE=0`, 0 warnings, 7 std axiom guards): `tanAdd_sharp`, `arctan_add_lt_pi_div_two`, `tanAdd_mono`, `ell1_ge_sharp`, `log_le_of_taylor`, `rpow_pExp_cert_rat`, `Uprof_cert_rat`, `sob_H3_le`, `p52`, `p52_nonneg`, `p52_le`, `rpow14_le`.
- **`CWFlow/Hairclip/Z3D/Member.lean`** (`85s`, `EXIT_CODE=0`, 0 warnings, 6 std axiom guards): `theta1_300_cone`, `theta1_380_cone`, `theta1_490_far`, `theta1_65025_far`, `axis_*_le`, `Yh_sub_phys`, `MemberCovProps`, `MemberCovAt`, `covered_at_t1`, `member_cov_of_piece`, `cov_cone300`, `cov_cone380`, `cov_far490`, `cov_far65025`.
- **`CWFlow/Hairclip/Z3D/T1Slope.lean`** (`225s`, `EXIT_CODE=0`, 0 warnings, 6 std axiom guards): `S0H3`, `S1H3`, `B_v_τ₁_eq`, `t1_H3_bounds`, `F0_3796875_le`, `curv_graph_inv_eq`, `abs_curv_rayChart_eq`, `rayChart_f_contDiffOn`, `t1_ray_curv_far`, `t1_far_angle_le`, `t1_far_fD_le`.

## 5. D5A Wave 2 Part 1 (`U5`: `Z3D/Point.lean`)
- **`CWFlow/Hairclip/Z3D/Point.lean`** (`55s`, `EXIT_CODE=0`, lowest_commit=`9315MB`, 0 warnings, 3 std axiom guards, 0 forbidden tokens): `tan_sub_le`, `Uprof_sub_le`, `curv_ratio_sub_le`, `ray_tq_eq`, `t_eq_t1_iff`, `abs_curv_on_arc`, `z3_point_cone`, `zoneIIIBox_of_bs` (`LemmaU.zoneIIIBox_input B σ`), `boxOutIII_of_bs` (`Z3D.boxOutIII_input B σ`).

## 6. D5A Wave 2 Part 2a (`U6`: `Z3D/L2Piece.lean`)
- **`CWFlow/Hairclip/Z3D/L2Piece.lean`** (`EXIT_CODE=0`, `rc=0`, lowest_commit=`12081MB`, 0 warnings, 6 std axiom guards, 0 forbidden tokens): `piece_uniform_cov`, `slice_smooth_le` (both `ta < tb` and `ta = tb` via `Gauge.arcExtend`), `f_contDiffOn_of_smooth`, `h_contDiffOn_of_smooth`, `sDer_U1At_eq`, `sDer_U1At_abs_le`, `sDer_f_identities`, `sDer_v_eq_sub`, `piece_l2_k0`, `piece_l2_k1`, `piece_g3_l2` (via `Zone3V2.FC.frame_change_core` + `Cone.member_n` + private modular helpers), `piece_l2_k2`, `piece_l2_k2_const` (via `Zone3V2.Z4.l2_mink`).

## 7. D5A Wave 2 Part 2b (`U7`: `Z3D/IntIII.lean`)
- **`CWFlow/Hairclip/Z3D/IntIII.lean`** (`EXIT_CODE=0`, `rc=0`, `60s`, lowest_commit=`11469MB`, 0 warnings, 6 std axiom guards, 0 forbidden tokens): `nIIIneed_ge_0`/`1`/`2` (`0.07144`, `0.3270`, `3.0443`), `vA_l2_of_v_l2` (`+2.5e-5` via `LemmaU.lemma_dU`), `far_t1_match`, `far_t1_angle_over_700` (split with `far_over_700_x_diff_le`, `far_over_700_df_lip`), `far_t1_angle_at_u'`, `far_point_sharp` + sub-caps (`490`, `600.5`, `700`), certified rational `Uprof`/`log_le_of_taylor`/`p32`/`k012_A_numeric`/`k012_B_numeric`, `clip_cone_k012`, `clip_far_k012`, `intIII_of_bs` (`∫_{cIII}^{ln 700} (v^A_k)² ≤ LN.nIIIneed k` via 2-case clip `r_lo ≤ 331.5` vs `331.5 < r_lo`).

## 8. D5A Wave 3 Part 1 (`U9`: `Z3D/LemmaR.lean`)
- **`CWFlow/Hairclip/Z3D/LemmaR.lean`** (`EXIT_CODE=0`, `rc=0`, `165s`, lowest_commit=`12850MB`, 0 warnings, 4 std axiom guards, 0 forbidden tokens across `Z3D/{Arith,Member,T1Slope,Point,L2Piece,IntIII,LemmaR}.lean`): generalized `nu0R`/`fPolyR`/`slice_bound_R` for free `κ_R = K`, `lemmaR_E3_and_D5` (`E₃(t) ≤ C_* t` and `∫₀ᵗ ∫ ζ_E⁴ g₅² ≤ (C_θ / (2 θ a_min)) t`), `yq_ibp_bound` + `lemmaR_g4_l2` (time-averaged `L²` `g₄` bound via `Y_q` IBP + time Cauchy-Schwarz), `lemmaR_h4_of_g4` (space-time Minkowski), exact kernel-checked polynomial certificates `coneR_Cstar_poly` (`468.673`), `coneR_Ctheta_poly` (`1034.383`), and `coneR_R4_le` (`0.366035` at `t ≤ 1.6001e-7`, `w = 3/25`, `θ = 7/20`, `δ = 3/20`, `κ_R = 23/125`), and exports `lemmaR_h4_cone` + `member_h4_cone`.

## 9. D5A Wave 3 Part 2 (`U8`: `Z3D/Ramp.lean`)
- **`CWFlow/Hairclip/Z3D/Ramp.lean`** (`EXIT_CODE=0`, `rc=0`, `time=215s`, lowest_commit=`11493MB`, 0 warnings, 2 std axiom guards `[propext, Classical.choice, Quot.sound]` on `rampNorms_k012_of_bs` and `rampNorms_of_bs`, `HITS: 0` forbidden tokens across `Z3D/{Arith,Member,T1Slope,Point,L2Piece,IntIII,LemmaR,Ramp}.lean`): 4th-order frame-change jet identity and `L²` transfer (`frame_jets_4`, `g4_bound`, `frame_change_g4_l2`), single-piece `k = 3` cone transfer (`sDer_f_three`, `piece_g4_l2_of_cyl`, `piece_l2_k3_of_cyl`), moving-strip time-integrated `L²` bound via `Zone3V2.Z4.l2_mink` + `LemmaR.member_h4_cone` + `integral_comp_mul_deriv''` (`ramp_k3_piece_continuousOn`, `piece_time_k3`), sharp Piece 1/2 rational bounds and Taylor `log` bounds (`ramp_k012_numeric`, `ramp_k3_numeric`), exporting `rampNorms_k012_of_bs` and `rampNorms_of_bs` (`LemmaU.rampNorms_input B σ`).

## 10. D5A Wave 3 Part 3 (`U10`: `Z3D/Core.lean`)
- **`CWFlow/Hairclip/Z3D/Core.lean`** (`EXIT_CODE=0`, `rc=0`, `time=30s`, lowest_commit=`11847MB`, 0 warnings, 3 std axiom guards `[propext, Classical.choice, Quot.sound]` on `Z3D.zoneIIICore_of_bs`, `Z3D.zoneIIICore_bsCanon`, and `Glue.endgame_handOff₈`, 0 code forbidden tokens across all 11 files in `Z3D/{Box,Reduce,Arith,Member,T1Slope,Point,L2Piece,IntIII,LemmaR,Ramp,Core}.lean`): combines `zoneIIIBox_of_bs`, `boxOutIII_of_bs`, `rampNorms_of_bs`, and `intIII_of_bs` to discharge `Z3D.ZoneIIICore B σ` (`Z3D.zoneIIICore_of_bs`), specializes to `bsCanon` along any modulation solution (`Z3D.zoneIIICore_bsCanon`, handling both `σ = τ₁` and `τ₁ < σ`), and completely discharges the sole remaining open analysis premise `hZc` of `endgame_handOff₇` (`Glue.endgame_handOff₈`).


