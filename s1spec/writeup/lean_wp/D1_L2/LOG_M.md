# LOG_M (fork M: main assembly level 2)
2026-11-28T00:54:54-08:00 start
- 00:58 PW2Ytil m1 rc=0 (generated tools/m_gen_ytil.py from PW1Ytil; YaL 684.88806856386, Y1L 858.13333727923, Y2L 8036.3070959966).
- 00:59 PW2Split m1 rc=0 (cp2 from tree model bc's; lemmaL_app2 on z2,z3,z4).
- 01:05 PW2Rate m2 rc=0 (tools/m_gen_rate.py + m_rate_head/tail.lean; rate_pt2/mid2/out2, rateLow_piece k, BR_cont, rate_ramp2, rate_rampLow).

## PAUSED (2026-11-28T01:04:22-08:00, coordinator STOP: D3 finding, outer_L2.py:100 4**p factor, kappa nodes ~7.9% low)
Compiled (rc=0, guards std axioms, lints 0), snapshot snap/M/ + SHA256SUMS:
- 3a729e4d2c89cbbc7a680ee53766f4c64c05bebf5a510e8008d0aa3aab1d575b  PW2Rate.lean
- 28692f32be7d81d952c0190b4e75a3adfacb2e805b9a76e0ff2b8e94b4cb1e01  PW2Split.lean
- 2910d560d5e8ecdab0187ed1ec14511658ebdf6c1589eafb2d54144fa7557768  PW2Ytil.lean
- PW2Ytil (Ỹ₂; YaL 684.88806856386 / Y1L 858.13333727923 / Y2L 8036.3070959966), PW2Split (cp2 per piece from tree bc's, lemmaL_app2 on z2,z3,z4,
  cont_fY2, cont_fK2), PW2Rate (rate_pt2, rate_mid2, rateLow_piece k, rate_out2, BR_cont, rate_ramp2 → Fq22, rate_rampLow → Fq20/Fq21).
Pre-check: NOT started (no Nums2 numbers checked yet; no b/c1/c2/d3 consts JSON existed).
Remains: PW2Asm (fCL/fCS piecewise eqOn + split, piece_base2 with W2=W2f, W3=W3f, Ws≤Wsf, piece_Y2 with A2/Uk, inflow_le2, rampCS2_eq 2 3,
  rampC3_eq, XA2_eq, piece_Q2, cut_zero2), PW2Main (Nums2, g_base/g_Y/g_L/g_rate/g_diss/g_out, cross term via crossSpec2_EA + KX2_le/KX1_le'
  absorbing the ramp pieces e28·Gh22·IW[2,14,28], G21·e28·IW[1,14,28]), tools/m_precheck.py, PW2Final (phase 2). cp2 values must be confirmed by the pre-check.
Note: kappa fix would change only Nums2 kap fields / D3 constants; the files above do not depend on kappa.

## RESUMED (2026-11-28T07:51:47-08:00): ROUTE_OUT2 option 1 approved; export L2c (68 fields). Continue PW2Asm, PW2Main, m_precheck, then phase 2.
- 08:0x PW2Asm m2 rc=0 (fCL/fCS eqOn+split, piece_base2, piece_Y2, XA2_eq, fT4_mid, rampCS23_eq, rampC3_eq, inflow_le2, piece_Q2, cut_zero2).
- PW2Main m1 queued (Nums2, Reg2, wf_core/seg/out, g_base2, g_Y2, g_L2).
- tools/m_precheck.py -> out/m_precheck.json: all present nodes PASS (exact rationals from fork JSONs; c2 order [Y3,Y2,U]).
  Tight: q0 3.3e-13, q1 3.9e-13, r0 2.5e-12, r1 2.2e-12, YaL 2.7e-12, Y1L 4.7e-12, fw 4.2e-13, c0/c1 core 1.0e-9; budgets >= 1.8e-4.
  Missing: zones (50,60), (250,350) from C1/C2 (out/c1_zone.json, c2_zone.json), D3 k0..k2, dl.
- PW2Main m3 rc=0 (Nums2, Reg2, wf_core/seg/out, g_base2, g_Y2, g_L2), PW2Main2 m3 rc=0: **pw2_of_specs : SumSpec2 → BaseSpec2 ×3 → L4Spec2 → S33Spec
  → (integrability of the two unit densities) → Reg2 → CutRampSpec2 → CutOutSpec2 k0 k1 k2 dl → Nums2 → NumD1 → NumD1L2 → SAHypT → Asm2.PW2 B τ' N2 (Asm2.src2 B)**
  (axioms std). Cross term via Asm2.crossSpec2_EA; ramp pieces absorbed by KX2_le, KX1_le' (ramp parts of e28·Gh22·E2, G21·e28·E1 unspent).
  Snapshot snap/M/ (6 files). Phase 1 complete; phase 2 (PW2Final) waits for B, C2, D1, D2, D3 READY + zone constants.
## PHASE 2 NEEDS (for PW2Final; pw2_of_specs takes all unit constants as parameters)
- B: `sumSpec2_holds : SumSpec2`; `baseSpec2_C/S/O : BaseSpec2 14 60 / 60 350 / 350 700 YC0X YC1X YC2X YC3X UX W2X W3X WsX` with YC*, U as defs (out/b_consts.json values).
- C1 (READY): l4Spec2_holds, L4_int2, region lemmas.
- C2: `s33Spec_holds : S33Spec LS2 LS3 LSU fw2 of2`, integrability of `Θ(LS2 z₂²+LS3 z₃²+LSU z₄²)` on [lo,hi], region bounds of LS2/LS3/LSU on
  (lo,ln50), (ln50,ln60) [rise], (ln60,ln250), (ln250,ln350) [halves], (ln350,hi); and the F3 link on (ln250,ln350):
  `YC3S + (LY3 s + LS3 s) ≤ Yz2 (PW1.tz s)` (with B's YC3S, C1's LY3) — needed for Reg2.m (then Yz2 ≤ 5663.15 ≤ Y2L).
- D1: `cutRampSpec2_holds : CutRampSpec2`.  D2: `PhiSpec` + `∀ SAHypT, Src2 B τ' (src2 B)`.  D3: `cutOutSpec2_holds : CutOutSpec2 k0 k1 k2 dl`
  (defs) with k0 ≤ kap20, k1 ≤ kap21, k2 + of1 + of2 + Y2L·supRho ≤ kap22, O budget 2aO − UO − UuO − cp2 7 − dl·aO ≥ 0.
- A (READY): levelBound2Spec_holds, forcing2Spec_holds.
- PW2Reg m2 rc=0: S33 region lemmas (LS_core/rise/seg/out exact or crude; LS_mid crude), **S33_int** (integrability of C2's density, via C2.dens_eq),
  **link_M** (F3 link on (250,350): YC3S + LY3 + LS3 ≤ Yz2(tz s) from 4 coefficient hyps; side-b weight wB ≤ wBz, wB1 ≤ wB1z, KG2 ≤ Kg) — R2 owed item done,
  **reg2_of** (Reg2 from numeric hyps). Pre-checks tools/m_zone.py (out/m_zone.json), tools/m_link.py (out/m_link.json): all pass
  (Y core 4.75e-13, Y seg 1.6e-12, link A_a 3.1e-9 abs, B_a 9.3e-9, C_a 2.2e-12, A_b 5.9e-10; Y[50,60] 7.7%, Y O 13.6%, dR 1.5e-3).
- 2026-11-28T08:44:29-08:00 m_precheck with D3 constants (out/d3_gen.json): ALL Nums2 nodes PASS: k0 room 7.0e-4, k1 8.4e-4, k2 1.6e-2, O budget 3.06e-4 abs.
- 2026-11-28T08:51:54-08:00 waiting for B, D2 READY (A, C1, C2, D1, D3 READY). Next: PW2Num.lean (Nums2 instance by norm_num, etap ≤ 15/8/0.6931471803 trick), PW2Final.
- PW2NumB m2 rc=0 (15 exact B evals = out/b_consts.json), PW2NumC m1 rc=0 (27 exact C1/C2/D3 evals, etap symbolic), PW2Num m4 rc=0
  (nums2 + 40 numeric lemmas: norm_num + nlinarith with 0 < etap ≤ 15/8/0.6931471803 from Real.log_two_gt_d9; √(HF·HS) ≤ 3.615e-10),
  PW2Final m3 rc=0.
## READY (fork M)
- **`PW2.M.SA_level_atT_2 : NumD1.NumD1 → NumD1L2.NumD1L2 → SA_level_atT SAlit 2`** (SAD1/PW2Final.lean), via `Asm2.SA_level_atT_2_of_PW2`
  with `Asm2.A.levelBound2Spec_holds`, `Asm2.A.forcing2Spec_holds`, `Asm2.S.src2_Src2_all`, and
  **`PW2.M.pw2_holds : NumD1 → NumD1L2 → SAHypT S D B τ' N2 → Asm2.PW2 B τ' N2 (Asm2.src2 B)`** = pw2_of_specs with B (sumSpec2_holds, baseSpec2_C/S/O),
  C1 (l4Spec2_holds, L4_int2), C2 (s33Spec_holds) + M's S33_int, reg2_of (+ link_M), D1 cutRampSpec2_holds, D3 cutOutSpec2_holds, nums2.
  Axioms [propext, Classical.choice, Quot.sound] (guards on pw2_holds, SA_level_atT_2, nums2, pw2_of_specs, ...; 36 guards in M's 11 files).
- Files (snap/M/SHA256SUMS, each = sha of its last rc=0 compile): PW2Ytil 2910d560, PW2Split 28692f32, PW2Rate 3a729e4d, PW2Asm e95a9462,
  PW2Main e1405684, PW2Main2 2523c8b7, PW2Reg 69636632, PW2NumB 7f1e0987, PW2NumC 2f233128, PW2Num 85147dd2, PW2Final 39e7e78c; 2522 lines.
  Generators/pre-checks: tools/m_gen_{ytil,rate,numB,numC,num}.py, m_precheck.py, m_zone.py, m_link.py; out/m_precheck.json, m_zone.json, m_link.json.
- Tightest rooms (exact, d9 ln 2): q0 3.3e-13, q1 3.9e-13, fw 4.2e-13 (C1.fw + C2.fw ≤ footw2), Ỹ core 4.75e-13 (YC3C+LY3C+S3C ≤ YaL = q_2_x Y_C, A-2),
  Ỹ seg 1.6e-12, r1 [28,40] 2.2e-12, r0 ramp 2.5e-12, c0/c1 core 1.0e-9; F3 link coefficients A_a 3.1e-9, B_a 9.3e-9, C_a 2.2e-12, A_b 5.9e-10 (abs);
  budgets: d0 1.8e-4, dC 1.0e-3, dS 2.7e-4, dR 1.5e-3, O 3.1e-4 abs; k0 7.0e-4, k1 8.4e-4, k2 1.6e-2 (rel).
- Lemma P(i) point terms: at 28 in D1 (Bd2_l28_nonpos), at 350 in D3 (cQ2_out_le). Cross term: crossSpec2_EA, ramp pieces absorbed (KX2_le, KX1_le').
- Checks: int_lint 0, int_plus_lint 0, token scan 0 (no sorry/axiom/native_decide/implemented_by/maxHeartbeats/admit/macro), no bare import Mathlib,
  closure heavy=[] (3097 MB); numerics_table --strict SAD1 149 OK / 0 FAIL (M adds no @cert tags); git: no tracked file modified; no lean.exe running.
  Pre-existing SAD1 hashes: all verify except NumD1L2/Basis/Comps (regenerated from L2c by the coordinator, not by M). No statement-layer file edited by M.
- Open: no lake build / aggregator / commit; review owed; unit-wise numbers rest on the unpinned exports L2c + addendum.
