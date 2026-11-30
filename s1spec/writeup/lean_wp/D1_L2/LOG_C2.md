# LOG_C2 (fork C2: S33Spec)
2026-11-28T00:54:55-08:00 start
## Pre-check (exact rationals) — tools/c2_pre.py → out/c2_consts.json, logs/c2_pre_run1.log: ALL OK
- Lean formulas = chain alloc_arb S33 block + outer foot (H3)–(H6) (l2tree.py:190–259, 320–331); constants P1 (core ref: mu33=5WsC/(13/25),
  mu23=WsC/(13/25), d34=d24=(ac/10)/WsC², foot D=1/20, gr=5WsC, dl=(ac/100)/WsC², cfS=(13/25)(15/8)/ln2), P2 (O ref: mu33=5WsO/Z1, mu23=WsO/Z1,
  d34=(aO/10)/WsO², dlF=aO/100/WsO², c3, c2, mu from PW2Spec).
- footw: S33 2066.88591912768 + L4 1052.53571850472 = 3119.4216376324 ≤ node footw2 3119.4216376337 (d9 ln2 lower; abs room 1.3e-9, rel 4e-13).
- outer foot: S33 9.90202365723e-8 + L4 4.30385e-10 = node outer_foot_N2 to rel −3.4e-13.
- WsC ≤ W33 (room 4.5e-13); WsS ≤ 8.0014218296859 (2.8e-13); WsO − WsS ≤ 6.8055271469067 (1.03e-12); KG ≤ Kg 0.093380108272694 (2.5e-15); dlF·WsO² = aO/100.
## Proof design (not yet written in Lean)
- Pieces φ_i = Th·χ_i·w_i, w₁ = WsC + (WsS−WsC)·sstep(t5060) (C¹, = Wsf below 350), w₂ = wB for tz ≤ 1, WsO after (continuous, kinks at tz = 4/5, 1;
  FTC off a countable set: Mathlib `integral_eq_of_hasDerivAt_off_countable_of_le`, DivergenceTheorem import, closure 2744 MB, light).
- Identity: 2∫φ|z₂|z₃² = −∫A z₂|z₂|z₃ + (1/3)∫F′|z₂|³ − ∫φ z₂|z₂|z₄, F = K0·rem1·χw = WsC·K0·(η_in²)′ (P₁) resp. WsO·K0·(η_out²)′ (P₂);
  |A| ≤ √φ_χ √Th g, g = (5√χ+q)w + √χ|w′|; |F₁′| ≤ 2WsC·K0·C_η on the ramp (→ W33·C_η/3), |F₂′| ≤ WsO√HS√Th on O (NumOuter2.HS, 1−S=(1−t)³(1+3t+6t²)).
- X bound = l4_gen part (PW1L4Gen), feet via PW1.foot1/foot2; allocation as alloc (μ AM-GM, δ Young). Needs lemma d/du(u|u|) = 2|u| (not in repo).
## PAUSED (coordinator STOP, D3 finding: outer_L2.py:100 4**p factor, kappa ~7.9% low)
- No Lean file written or compiled by C2 (no SAD1/PW2S33*); no lean.exe started; no edits to any existing file.
- Done: pre-check above (tools/c2_pre.py, out/c2_consts.json). Remaining: PW2S33Gen (u|u| derivative, identity, X bound, allocation), PW2S33Defs
  (w₁, w₂, wd, LS2/LS3/LSU, fw, of, region + zone lemmas, link facts), PW2S33Piece (P₁, P₂ under SAHypT), PW2S33 (s33Spec_holds), lints, READY.

## RESUMED (2026-11-28T07:52:00-08:00)
- coordinator: ROUTE_OUT2 option 1 approved; export now step3nl_v4c_d1export_L2c; NumD1L2* regenerated.
- Literals used (HS 3.9099510203431e-9, C_eta 1.5835312516429e1, HF, F3 row g, PW2Spec mu's) unchanged in the L2c regeneration; c2_pre.py rerun: ALL OK.
- Compile runs (tools/compile.sh / tools/c2_chain.sh; logs/raw_PW2S33*_<run>.log): Gen c2a-c2c rc=1 (simp/ring closers), c2d rc=0, e rc=0 (kc*kb form);
  Defs e,f rc=1 (Wsf_le linarith, simp), g rc=0; Cut g,h rc=1 (field_simp closers, rw), i rc=0; Piece i-k rc=1 (Df unfold, abs rw order,
  nnI in section, fun_prop on consts), l rc=0; PW2S33 l rc=1 (fun_prop), m rc=0. Final pass F (dependency order, 5/5 rc=0, sha start = end).
## READY
Files (SAD1/, namespace CWFlow.Hairclip.Step3.SA.D1.PW2.C2; 1324 lines; snapshot snap/C2/ + SHA256SUMS):
- PW2S33Gen.lean b65add5c… : hasDerivAt_mul_abs, hasDerivAt_abs_cube, **s33_gen** (generic localised S33 bound, FTC off a countable set).
- PW2S33Defs.lean ce61a6e7… : w1, wd1, w2 (= wB for tz ≤ 1, WsO after), wd2, E2, cc, ss, qq, gs1, gs2, constants, **LS2, LS3, LSU, fw, of**;
  link facts **WsS_le : WsS ≤ 8.0014218296859**, **dW_le : WsO − WsS ≤ 6.8055271469067**, KG2_le : KG2 ≤ 0.093380108272694 (F3 Kg),
  WsC_le_W33; Wsf_le (Wsf ≤ χ₁w₁ + χ₂w₂), w2_eq, hasDerivAt_w2, positivity, LS*_nonneg.
- PW2S33Cut.lean db6a6684… : F1/F2 (cutoff parts), F1_eq/F2_eq, Fd1_le (ramp, C_eta), Fd2_le (outer, HS), hA1/hA2.
- PW2S33Piece.lean 3fc486c7… : alloc1, alloc2, pieceX, cub1, cub2, N2_nonneg, gs bounds.
- PW2S33.lean bd7e14a7… : **s33Spec_holds : S33Spec LS2 LS3 LSU fw of** (hyps: exactly those of S33Spec; uses NumD1 (HF via foot2), NumD1L2 (C_eta, HS)).
Definitions (exact; = chain alloc_arb S33 block + O-foot (H3)-(H6), pre-check out/c2_consts.json):
  LS3 = KG1 gs1² + KQ1 cc²M² + KG2 gs2² + KQ2 ss²M² + cHs3/2·muHs3·ss²(M/Z1)²;  LS2 = KR1(5cc+qq)²M² + KR2(5ss+qq)²M² + cHs2/2·muHs2(ss+qq/5)²(M/Z1)²;
  LSU = KU1 cc²w1² + KU2 ss²w2²  (M = PW1.M1f, cc = |cos θ|, ss = |sin θ|, qq = 2|θ′|, g_i = (5√χ_i+q)w_i + √χ_i|w_i′|);
  KG1 = 3/(4μ33c)+1/(4μ23c)+cfS·D/grc, KQ1 = 3μ33c/4+9/(16δ34c), KR1 = μ23c/4+1/(16δ34c), KU1 = 2δ34c+dlS; same with o and KG2 += Z1μg/4, KU2 = 2δ34o+dlF.
  fw = cfS·grc/(4D) + cfS²/(4dlS) (cfS = (13/25)(15/8)/ln2) = 2066.88591912768 (d9 lo ln2); fw + C1.fw ≤ footw2 room 1.3e-9 abs.
  of = Z1/4·HF/μg + (Z1/2)²HF/(4dlF) + cHs3/2·HS/μ3 + cHs2/2·HS/μ2 + WsO/6·Z1·√(HF·HS) ≈ 9.90202365723e-8; + C1.of = node outer_foot_N2 to 3.4e-13 rel.
  On side b of [250,350] the z3² density = KG2·gs2² + (KQ2 + cHs3/2·μ3/Z1²)χ₂M² (+ P1 part), gs2 uses wB, wB1 exactly (M's F3 link).
  On O: LSU contains dlF·WsO² = aO/100 (the S33 outer-foot reserve) — M must charge it to the O reserve, not the base budget.
Checks: 5/5 rc=0, 17 guards std axioms, int_lint 0, int_plus_lint 0, token scan 0, heavy=[] (≤ 2973 MB); numerics_table --strict SAD1 149 OK / 0 FAIL
  (C2 files add no @cert tags); no tracked file modified; no existing file edited. Warnings only linter (unused simp args/section vars).
Open: no region/zone lemmas in F3 form for M (M unfolds LS3 directly); no review.
