# UNITM_M3 log (unit M: F-2 wiring, M3 E0/E2 hair, bridge/sub, ContSet)

2026-11-29 14:20:06 PST start. Read RM4 (R_UNITM_M6b), M6b report, RM1b (R_UNITM_S1b), S1b report, R_WP20, WP20R report.
Plan: T1 Exports2.lean (exports on ModHyp2); T2 replay gate then M3; T3 bridge/sub/ContSet; T4 R-2.
2026-11-29 14:20:50 T1 done: ModM/Exports2.lean rc=0 (modBounds2_holds, modBoundsR2_2_holds, modFine2_holds on ModHyp2 via toModHyp).
2026-11-29 14:24:06 T2a done: ModM/E02Block.lean rc=0: ModHairNum, ebox_of, modHyp2_of_E02, modHyp_of_E02 (F-1b), E02_hair_block_statement + E02_hair_block_of_mod (F-1a, conditional on E0/E2_mod_hair), E02S aliases E0_nl', E0_nl_hair', E2_nl'.
2026-11-29 14:30:24 T2 design. E2_mod route (Lean-shaped, every term = a term of rhsE2mod, no new numeric node):
  pMod = -b g0 -2ab chiH2 - a f1 - b f2 + a chiA1 + b chiB1 (FromHyp.pMod_eq);
  (i) lead -y1<f1,G>-y2<f2,G> <= MODE2 A^2 (NumSpectral.q2lead; y = M^-1 l, det from GramMem.out.o_det);
  (ii) (a-y1,b-y2): NF12 |d| Dq, |d| <= modFine.2 (E2RM + PHIAB*NF12 in FE2);
  (iii) beta: (BTx+BTc)(N3E2+2al NH2R)Dq (ModBounds); (iv) |(a,b)|(u0pr+wprt)Dq, chiA1 = -al gA + rA + dA,
  ||rA|| <= RA2 al^2 (NumE0N.ra2), |dA| <= (1+CA0)|w~| + CA1|chi w'| pointwise (NumE0T.drift), ||chi w'|| <= W1X
  (NlHyp.chiw1_le); B similarly with 1/ag <= 1/AG_MIN <= CB1; (v) forcing Fn Dq.
  Only numeric facts used: 1/AG_MIN <= CB1 (norm_num at e02C), 0 < kDetlo (norm_num at modC). Gate: nothing to replay for E2.
2026-11-29 14:34:34 M3Lemmas.lean rc=0 (a1_diff, b1_diff, nrm calculus). Gate note: E02Arith conj 1 uses N3P/H33 but NEEDE (ModArith Nc*) uses N3Pi/kIshi; a Lean E0 route through NumSpectral.proj123 (N3P) must be replayed against PI3 directly (not via NEEDE) -> gate item G-E0-1.
2026-11-29 14:37:09 E2Mod.lean part 1 rc=0: chiA0/chiB0, ga_gA/gB/chiA0/chiB0, dAB_pt, chiAB_norm. Next: E2_mod_hair main theorem.
2026-11-29 14:40:11 **E2_mod_hair PROVED** (E2Mod.lean rc=0, guard std). Next: E0 gate G-E0-1 (N3P vs N3Pi in LOOPC/HOB/H12AB/H12B/Nc*).
2026-11-29 14:41:24 Gate G-E0 (tools/gate_e0.py -> out/gate_e0.json, exact Fractions on the Lean literals): ALL PASS, both
  with N3Pi and with N3P (= NumSpectral.proj123): LOOPC 1.92e-2, HOB 4.12e-3, H12AB/H12B 1.92e-2, NEEDE 4.46e-4,
  FNEED vs f572 6.58e-2, PI3 direct 0.150 (rel. rooms, N3P route). So the E0 proof may use proj123 directly.
  NOT gated: the term map of the E-loop w-parts and dlead (see successor plan item 1) -- E0 proof NOT started.
2026-11-29 14:41:24 Lints 0/0 (4 files), forbidden scan clean, numerics_table --strict ModM 148 OK 0 FAIL. Snapshot snap/ + SHA256SUMS.
  Only new files under Hairclip/: Exports2, E02Block, M3Lemmas, E2Mod. Stopping (context budget).

## Successor plan
1. E0_mod_hair (M3 core). Design first, then a second gate:
   a. Write a new generated variant of Assemble.rest_U_2 (beta row) in which the alpha-lead of the E-loop is kept exact:
      beta = Lin2 + la2 - ischur*(a*e02^al + b*e12^al) - (H20,H21 cols, alpha part) - beta*EH22^al + R',
      e_kj^al := the alpha*<gA,f_j>, -alpha*<gB,f_j>, 2alpha<chi h2,f_j> leads; R' collects E w-parts
      (Pq1 W1, Pq0 al A, ISq S1, ISqk al S0)*x, Psi2-la2, H(s), H(f).
      Gate: |R'| <= BETA0_dlead*A + QB*Qs + BTs + BETAF*Fn (+ small al*A part to be budgeted against Nc1); replay exactly
      with the chain constants (UNITM_G0 tools) BEFORE writing Lean. If R' needs an al*A coefficient not in Nc*, STOP.
   b. Pieces (Lean-shaped, all inputs exist): pMod_eq; -beta<g0,v> with proj123 (N3P, gate passed); rank-one
      symmetrisation for ischur<v,u3><g0,v> (NumSpectral.u3res, XU3; choose t^2 = N3E2/EPS1); OFFD_thm for beta_12;
      NlPair la2 (mI2); NumModE0.qfull with c13 = ischur*v.gA clipped into [c13lo,c13hi] + ex13/ex23 CS term (Ylead,
      exn, lamY); a,b split y + d (modFine.2, as E2Mod); chiA1 = -al gA + rA + dA (E2Mod.dAB_pt, ra2/rb2) -> H3, H5;
      hat h2 and E33 -> HOB; H20/H21 columns -> H12AB/H12B; forcing collection -> FNEED <= f572;
      final: Pi3T + (N_route(al) - 25) al <= PI3 via Nneed_step-type monotonicity (c1,c2 >= 0).
   c. Then E02_hair_block_of_mod E0_mod_hair E2_mod_hair gives E02_hair_block_statement unconditionally.
2. bridgeM_statement, subM_statement (U1P Join/U1D w_eq at fixed P), ContSet instance for BmodM incl. closedness of
   CoreBoxes on slabs (task 3) -- not started.
3. R-2 strip derivation from NumModFF.kapR + f3c1, then ModHyp on NumModFF (task 4) -- not started.
4. Records: aggregator import of Exports2/E02Block/M3Lemmas/E2Mod (+M6/M6b) into an All*.lean + lake build (Micah's go);
   review of the new statements (E02_hair_block_statement, ModHairNum, modHyp2_of_E02, exports on ModHyp2, E2_mod_hair).
