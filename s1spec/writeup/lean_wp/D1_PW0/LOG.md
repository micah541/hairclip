# D1_PW0 log: PW0 at level 0 (G2 fixes F-1, F-2, F-3, F-6)
2026-11-27T08:37:20-08:00 start. New Lean files only in Hairclip/SAD1/ and SAProof/. Compile via lean_bridge/tools/lq.sh <file> 4000.

## Compiles
- 08:48 SAProof/LemmaLPw.lean run 1: rc=0, 0 messages, sha 1820db76 (lemmaL_flux, lemmaL_piece, lemmaL_interp_pw: G2 F-1). logs/raw_LemmaLPw_1.log
- 09:00 SAD1/PW0Gen.lean run 1 rc=1 (Ι notation, guard wrapping) ; run 2 rc=0 sha 98fc7884 (hasDerivAt_integral01, iteratedDeriv_one_two_of, hasDerivAt_iteratedDeriv_of_Icc, abs_integral01_le).
- 09:00 SAD1/PW0Coef.lean run 1 rc=1 (continuity names, positivity, nlinarith timeouts -> explicit triangle chains); run 2 rc=0 (1 unused-var warning); run 3 rc=0 clean. (Vk jets, abs_V1_le [fD box incl. y>Ymax case], A2/A1/A0 jets, A0 by differentiation under int_0^1, coef_bounds = chain's Ab/At formulas.)
- 09:07 SAD1/PW0Base.lean runs 1-2 rc=1 (nlinarith timeouts); run 3 rc=0 sha 5f5bc279 (CZ_split, CZ_base, base_pt: chain YC formulas).
- 09:07 tools/pw0_numbers.py (exact fractions, Lean formulas): ALL checks pass (YC1C=83.70465698252394 <= Ya room 1.8e-13 rel; Ghat_ramp room 1.4e-12; Ghat_core room 1.5e-12; ramp budget room 1.9e-4; retained core/seg 8e-4; zones x2.8..x2e4 (crude, plus core plateau 1.5e-12); 14 comps entries room 3e-14..2e-13; kappa00/01 room 1.0e-9). out/pw0_numbers.json.
- 09:07 SAD1/PW0Num.lean (generated, tools/gen_pw0num.py) run 1-2 rc=1 (generator: comma list, def order); run 3 rc=0 (all checks by norm_num, 20 s).
- 09:21 SAD1/PW0Ytil.lean run 1 rc=1 (Pi.sub_apply; linarith atoms); run 2 rc=0 sha 8537ead8 (Ytil with plateaus Ya/Y1/Y2 (F-2, F-4), rises, crude bounds; Th = eps*Xi, Th', Th'' identities; lemmaLK_le).
- 09:21 SAD1/PW0Ramp.lean runs 1-3 rc=1 (name clash t2, nlinarith timeouts, field_simp); run 4 rc=0 sha 1bf17393 (CZ_decomp base+cut, ramp/outer basis identities, core_cut, ramp_q_pt, ramp_m3_pt, ramp_top_pt, ramp_young_pt, out_01_pt, out_11_pt).
- 09:26 SAD1/PW0Pt.lean run 1 rc=1 (literal unification 5/100 vs 1/20, 0.11 vs 11/100); run 2 rc=0 sha 9534bc60 (box_mono, U_le from NumUprof, zbox, base_core/seg/out, amin_*, cutR, cutO).
- 09:28 SAD1/PW0Int.lean run 1 rc=1 (namespace, Pi beta, int_lint 2 hits); run 2 rc=0 sha 78a6fe1d, 2 unused-variable warnings (Qs, bQ, cQ, Qs_int, ibp_half, Gr/Grd with HasDerivAt and ends).
- 09:32 SAD1/PW0Piece.lean runs 1-2 rc=1 (implicit constants, mul_comm); run 3 rc=0 sha 2da15d38 (piece_mid, piece_out with T2 sups).
- 09:33 SAD1/PW0PieceR.lean run 1 rc=0 sha 9c485075 (piece_ramp: base + IBP pair(0,1) m<=2 + (0,2) Young + m=3 data + top route J).
- 09:35 SAD1/PW0Rate.lean run 1 rc=1 (Pi-form integrand), run 2 rc=0 sha dc9c0036 (rate_pt, Ghat_mono, epsF_le, rate_mid). SAD1/PW0Rate2.lean run 1 rc=0 sha 404a6f78 (rate_out with Y2*sup_rho, rate_ramp -> Fq).
- 09:40 SAD1/PW0Split.lean run 1 rc=1 (split rewrite); run 2 rc=0 sha 306f5d20 (Pp, cp, Pp_mono, cp_pos, split8, split6, lemmaL_app = lemmaL_interp_pw with 8 pieces).

## Route constants used (G2 F-4 records)
- Ytilde (PW0Ytil.Yt): Ya = 83.704656982539 on [14,40] (the literal inside NumRamp0.q_0_0; G2 F-2), quintic rise S(t1),
  t1 = (s - ln40)/ln(50/40), to Y1 = 85.630858328634 on [50,175], rise S(t2), t2 = (s - ln175)/ln(250/175), to
  Y2 = 121.01244111945 on [250,700] (no chi partition on [250,350]; G2 F-6). Crude rise bounds |S'| <= 15/8, |S''| <= 6
  (S2 = 10/sqrt3 <= 6), ln(yb/ya) >= 1 - ya/yb.
- Young parameter of Lemma L(ii) (PW0Split.cp; G2 F-1): ramp 3/2*a_r (a_r = (1+(1/20)^2)^-2), core 11/20*a_c,
  segments 262089/500000*a_s (a_s = (1+(3/20)^2)^-2), O 774999/500000*a_o (a_o = (1+(1/2)^2)^-2).
- Base Young d = a_min/10 per region (core data on [14,60] with d = a_c/10; ramp dissipation floor a_r).
- Ramp class (0,2) Young: delta = 0.3034 (Asm0Src.delta02), Ky = (4 a_r delta)^-1; budget (3/2+delta)a_r + 2a_c/10 <= 2a_r (room 1.9e-4 rel).
- Outer AM-GM point mu = 6369051672525773*2^-52 = 1.4142135623730951 (outer_L2.json res.0.classes[0].mu).
- Gh00 = 4347.6556357949 (original literal of Asm0Main; G2 F-3 NOT needed: Ghat_core(Ya) <= Gh00 with room 1.5e-12 rel, exact).
- Exact Lean values (tools/pw0_numbers.py, = norm_num in PW0Num): YC_core = (39.05106800094879, 83.70465698252394),
  YC_seg = (40.95777741216464, 85.63085832854959), YC_O = (60.21135241311029, 108.24056827724014).

## Compiles (cont.)
- 09:45 SAD1/PW0Final.lean run 1 rc=1 (Fin coercion in EA/XA, inn hypothesis, nlinarith timeouts in budgets -> explicit ring identities); run 2 rc=0 sha 996ad08b, 35 s: **pw0_holds, SA_level_atT_0** (guards std axioms).

## Final checks (2026-11-27T09:45:24-08:00)
- 15 new files (14 SAD1/PW0*.lean + SAProof/LemmaLPw.lean), 3447 lines; every file's current sha = sha at its last rc=0 compile (dependency order respected).
- int_lint 0, int_plus_lint 0, token scan 0 (sorry/axiom/native_decide/implemented_by/maxHeartbeats/admit), no bare import Mathlib, light closures (heavy=[], <= 2938 MB); 42 #guard_msgs all [propext, Classical.choice, Quot.sound].
- numerics_table --strict --lean-dir SAD1: 81 OK, 0 FAIL, 0 UNREADABLE (logs/numerics_table_SAD1.log; new files carry no @cert tags: literals are NumD1 field / comps / d1_tree literals, checked by norm_num).
- Pre-existing files: Asm0* = D1_ASM/snap hashes; find -newer .t0 lists only the 15 new files. No lake build, no commit, no lean.exe left. Python <= 82 MB, nice 19.
- snap/ + snap/SHA256SUMS; tools/ + out/ in SHA256SUMS.
- Warnings left (non-blocking): unused section variables (ca, da, Th_ramp, fz2_mid), one unused simp argument (PW0Final:68).

## Final report
1. PW0 is PROVED: PW0.pw0_holds : NumD1 -> SAHypT S D B tau' N2 -> Asm0.PW0 B tau' N2 (Asm0.src0 B) (SAD1/PW0Final.lean); hence PW0.SA_level_atT_0 : NumD1.NumD1 -> SA_level_atT SAlit 0 via Asm0Lit.SA_level_atT_0_of_PW0. Hypotheses: exactly NumD1 (+ SAHypT inside PW0). Targets unchanged.
2. G2 F-1: SAProof/LemmaLPw.lean (lemmaL_flux, lemmaL_piece, lemmaL_interp_pw: piecewise-constant c on a partition); used with 8 pieces, c = 3/2 a_r, 11/20 a_c, 262089/500000 a_s, 774999/500000 a_o.
3. F-2: Ytilde = 83.704656982539 on [14,40]; YC_core[1] (Lean exact, chain formula term for term) = 83.70465698252394 <= literal (room 1.8e-13 rel); Ghat_ramp(Ya) <= 2258.9502367863 (1.4e-12); Ghat_core(Ya) <= Gh00; [40,50] zone with Ya (x2.8). F-3 not needed (original Gh00 kept). F-6: no chi on [250,350].
4. delta = 0.3034 re-proved: (3/2+delta)a_r + 2a_c/10 <= 2a_r (room 1.9e-4 rel). Retained >= 1.249 a_c core/segments (8e-4). kappa00, kappa01 <= SAlit (1.0e-9) with mu = 6369051672525773*2^-52.
5. Also proved: A_i^(r) jets incl. A0 by differentiation under int_0^1, |V_s| <= M1 from the fD box (covers y > Ymax), base classification, ramp IBP (no point term), route J top pair, m=3 data, (0,2) Young, outer T2, all 14 comps entries true <= literal, 7 crude zones.
6. No node failed; no deficit. Step 3 / (D1) not closed: level 1 and the SAHypT-internal hypotheses (slope, chart, hjw, ...) remain as before.
7. Records: lean_wp/D1_PW0/ (LOG.md, logs/, snap/ + SHA256SUMS, tools/ incl. pw0_numbers.py exact-rational kill check, out/).
