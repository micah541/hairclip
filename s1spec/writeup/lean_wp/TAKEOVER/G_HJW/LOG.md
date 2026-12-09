# G_HJW log (Dec 9, 2026)

- Read LU_SCOPE §2.4; Lean SAD1/HypT.lean:49-52 (`hjw_int`, `hjw`), SA/Consts.lean (J0..J4, s0..s4, kappaJ, Jm, sm, c1W),
  SA/Defs.lean:123 (`Window`), DefsEnergy.lean:142 (`VSq`); consumers SAD1/Asm0Time.lean (`hjw_tr`, `hjw_tr_e`), Asm0Lit.
- Chain: closure.py:211 `unconditional()`, unc.py (`Phi`, `lk_v4`), rhs_iv.py:232-311 (`rhs_pn`, NEW branch), tail_cert.py
  (mode s: lo(H) >= 2 certified, tail_cert_log.txt PASS); fix13_v37chain/t2_A/rigor/hjw_rep.py (kappa_J), STATEMENTS.tex Lemma 4.
- Input hashes: rate table 0f2abffb... = manifest v39; closure.py, constants.py, constants_v4.json etc. = manifest v39;
  rhs_iv/unc/bb/ival = rate-table args.inputs (not separately in v39). All asserted in tools/gate_unc.py.
- tools/gate_unc.py (monkeypatched Oracle.rate / unc.Phi recorders, nothing written next to pinned files, no __pycache__):
  147.8 s, peak RSS 73 MB; **reproduces the stored `unc` block exactly** (json equality). out/unc_cells.json.
- tools/hjw_arith.py: Lean-shaped window arithmetic, arb 200 bit, Lean literals as exact rationals. out/hjw_arith.json.
- tools/gate_uniform.py (option U, one theta/delta cell alpha<=1.6e-4, Lambda<=max Ly_hi): 3194 leaves, r1 0.013871430,
  Phi 8.39986e-17; peak 73 MB. tools/hjw_arith_U.py -> out/hjw_arith_U.json.
- Lean checks: Cells/TotS.lean:609-631 totS_H / totS_L / totS_NEG separate defs, totS_eq rfl; E02S neg0 = (1/32-PI3)A^2+(1/9)B^2,
  neg2 = D4^2/2 (= unc.nk); EIS L0/L2 + E02S forcE0/forcE2 = L_list; eiC MU1/MU2/C1W = verifier strings; Table A15 barrier
  (LbarL/abarL, tail kappa*sqrt(ell)), twoC 5.304e-26, LF/N within 1e-12 below verifier.
