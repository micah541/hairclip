# LOG_C1 (fork C1: L4Spec2)
2026-11-28T00:59:12-08:00 start. Pre-check tools/c1_pre.py -> out/c1_consts.json, logs/c1_pre_run1.log: ALL OK (Lean densities = chain alloc + O foot to <= 2.5e-14 rel, Lean >= chain; zone [250,350] 5 points; fw, of).
- PW2L4Gen.lean run c1 rc=0 (sha eb24088b...): l4_X (identity part of the localised L4 bound), l4_cls (class CS, y = z2 or z3), alloc_am (AM-GM, no z4 Young). 3 guards std.
- PW2L4Defs.lean run c1 rc=1 (unfold K22/K32 in one constructor branch; abs rewrite order), run c2 rc=0 (sha 86168e52...): defs ma/mb/e/K/Bq/Aq, LY2, LY3, LU = 0, fw, of; region lemmas L4_core/L4_seg/L4_out (= LY2C.., exact), L4_mix_Y3 (cos²·LY3a + sin²·LY3b, no q), L4_mix_Y2 (exact), L4_mix_Y2_le (crude), L4_half_eq (H1, H2 inside K22, K32), positivity. 6 guards std. Warnings: unused simp args only.

## PAUSED (coordinator STOP, D3 finding outer_L2.py 4**p factor)
- Compiled (rc=0, snap/ + snap/SHA256SUMS_C1.txt): SAD1/PW2L4Gen.lean eb24088b4f7dfc0de232b5d7daa3bbefb018bb3e280c99d13b4acf59ceed8098,
  SAD1/PW2L4Defs.lean 86168e52b9536d53117bc13b6e10a446cb46a341c0111fe5e94ce9d153ef6a62. No lean.exe of mine running.
- Pre-check (tools/c1_pre.py, logs/c1_pre_run1.log, out/c1_consts.json): ALL OK. Lean densities = chain alloc (+ O foot with Lean muL4) to <= 2.5e-14 rel, Lean >= chain,
  core/seg/O and zone [250,350] at t = 1/7, 1/3, 1/2, 4/5, 9/10. Values (d9 ln 2 upper): LY2C 107.15884044758, LY3C 225.54893825164, LY2S 150.22612207034,
  LY3S 294.67061521478, LY2O 878.66255604999, LY3O 1714.5910441632; fw = cf(W2C/2 + 5 W3C) <= 1052.5357185047 (pair r1/ln2 exact in json); of = 4.3038528782636e-10 (exact rational in json).
  The L4 part is unaffected by the outer_L2 4**p issue (no kappa/outer-tree number used); of feeds kap22 (M's check).
- Remaining: PW2L4.lean (pieces: l4_X per piece with PW1.phi1/phi2, hk1_bound/hk2_bound, k11..k22, PW1.foot1/foot2 reused; integrability for W2f, W3f
  (measurable step fns, |W2f| <= 6, |W3f| <= 200); alloc_eq ring identity; the two foot sums R2_1/(2e21)+R2_1/(2e31) <= fw·Jf, R2_2/(2e22)+R2_2/(2e32) <= of·N2 2),
  then PW2L4Main: l4Spec2_holds : L4Spec2 LY2 LY3 LU fw of (+ integrability lemma for M), guards, lints, numerics_table, READY.

## RESUMED (2026-11-28T07:52:50-08:00)
- R_OUT2 option 1 approved (export L2c). PW2L4Gen/PW2L4Defs hashes = snap (eb24088b, 86168e52). c1_pre rerun (logs/c1_pre_run2.log): ALL OK, out/c1_consts.json byte-identical.
- PW2L4.lean run c1 rc=0 (d99b6c28): meas/abs W2f (<=6), W3f (<=200), ii_W2/ii_W3, piece_X, piece_ii2, piece_iiM.
- PW2L4Main.lean run c1 rc=1 (no goals after field_simp; simp no progress), c2 rc=0 (f76c560e, 90 s): int_lin8, alloc_eq2, cls_eq2, foot_sum1/2, chain_alloc, L4_int2, l4Spec2_holds.

## READY
- **`C1.l4Spec2_holds : L4Spec2 LY2 LY3 LU fw of`** (SAD1/PW2L4Main.lean; namespace CWFlow.Hairclip.Step3.SA.D1.PW2.C1). Hypotheses only those of the spec (SAHypT, NumD1 (for foot2's HF), NumD1L2 unused, τ₁<τ', τ∈Icc).
- `C1.L4_int2`: ∀ SAHypT, τ₁<τ', τ∈Icc → IntervalIntegrable (Θ(LY2 z₂² + LY3 z₃² + LU z₄²)) on [ln14, ln700].
- Defs (PW2L4Defs.lean): ma21 = (13/25)/W2C, mb21 = 5(13/25)/W2C, e21 = 2cf(1/2)/W2C; ma31, mb31, e31 = 2cf(1/20)/W3C (same with W3C); ma22 = Z1o/W2O, mb22 = 5Z1o/W2O, e22 = Z1o·muL4_2; ma32, mb32, e32 = Z1o·muL4_3;
  K_rp = 3ma/2 + mb/2 + e/2; Bq_p = 1/(2mb_2p) + 1/(2mb_3p); Aq_p = 3/(2ma_2p) + 3/(2ma_3p);
  LY2 = χ₁W2f²K21 + g₁²M1f²Bq1 + χ₂W2f²K22 + g₂²M1f²Bq2; LY3 = χ₁W3f²K31 + χ₁M1f²Aq1 + χ₂W3f²K32 + χ₂M1f²Aq2; LU = 0;
  fw = cf(W2C/(4·(1/2)) + W3C/(4·(1/20))) ≤ 1052.5357185047 (d9); of = Z1o·HFl/(2muL4_2) + Z1o·HFl/(2muL4_3) = 4.3038528782636e-10 (exact rational in out/c1_consts.json).
- Region lemmas for M: L4_core (s<ln60: LY2 = LY2C ≤ 107.15884044758, LY3 = LY3C ≤ 225.54893825164), L4_seg ([ln60,ln250]: LY2S ≤ 150.22612207034, LY3S ≤ 294.67061521478),
  L4_out (s≥ln350: LY2O = 878.66255604999, LY3O = 1714.5910441632), L4_mix_Y3 ((ln250,ln350): LY3 = χ₁LY3a + χ₂LY3b, no q term), L4_mix_Y2 (exact), L4_mix_Y2_le (crude: W2S²(K21+K22) + (5+Qmax)²(61/100)²(Bq1+Bq2)),
  L4_half_eq (halves H1, H2 inside K22, K32), positivity lemmas, abs_thd_le (2|θ′| ≤ Qmax = π(15/8)/ln(7/5)). Values: d9 upper (1/ln2 ≤ 1/0.6931471803); exact pairs r0 + r1/ln2 in out/c1_consts.json.
- Pre-check: c1_pre.py ALL OK (Lean = chain alloc + O foot to ≤ 2.5e-14 rel, Lean ≥ chain; zone [250,350] 5 points); no inequality of C1 is tight (all are identities/AM–GM; numeric checks belong to M).
- Files + sha256 (snap/SHA256SUMS_C1.txt): PW2L4Gen eb24088b…, PW2L4Defs 86168e52…, PW2L4 d99b6c28…, PW2L4Main f76c560e…; 707 lines; 15 #guard_msgs, all [propext, Classical.choice, Quot.sound].
- Lints: int_lint 0, int_plus_lint 0, token scan 0, no bare import Mathlib, import closure heavy=[] (2958 MB). numerics_table --strict SAD1: 149 OK / 0 FAIL / 0 UNREADABLE (C1 adds no @cert tag; literal HFl reused from PW1).
- Notes for M: fw + C2's S33 foot ≤ Asm2.footw2 = 3119.42…; of + C2's of + D3 k2 (+ others) ≤ kap22. Imports PW1L4/PW1L4Main (uncommitted level-1 files). No lake build, no commit; no lean.exe of mine left.
