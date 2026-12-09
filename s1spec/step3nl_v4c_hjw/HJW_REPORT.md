# step3nl_v4c_hjw: certified export for `SAHypT.hjw` (Dec 9, 2026)

**Status: done; NOT pinned yet** (pin in the next manifest). Spec: `writeup/lean_wp/TAKEOVER/G_HJW/G_HJW_REPORT.md` §4.
Decision (main session): **option U is primary** (one θ/δ cell for the whole march). The per-cell export is stored as the fallback.
Labels: [cert] means arb/B&B outward, or exact rationals. [est] means a float report only.

## Run
- Script: `hjw_stage.py OUTDIR`, run as `PYTHONHASHSEED=0 python3 -B tools/watchdog.py python3 -B hjw_stage.py out`.
  - The watchdog runs it under nice 19 and polls RSS every 0.5 s, with a limit of 800 MB.
  - Peak RSS was 75 MB. Each run takes 165 s (replay 148 s, option-U B&B 17 s).
- Outputs, written only into `out/`:
  - `hjw_export.json` (sha256 3282c0f6…);
  - `hjw_stage.log`;
  - `timing.json` (timing only).
- **Double run** (`out_run2/`, `tools/double_run_check.py`): the log is byte-identical. The export is byte-identical except for the
  OUTDIR argument `args.argv[1]`; timing is kept in `timing.json`.
- Nothing pinned was modified.
  - The verifier is imported read-only (`-B`, `dont_write_bytecode`), and no `__pycache__` was created.
  - The Lean repo was only read: HEAD 2e66bc2, and the 4 Lean files read have no uncommitted changes.

## Records (`args` block in hjw_export.json)
- The block records argv, env (= run_v4c.sh production env, TAG=hjw), the Python version, and sha256 for every input and every loaded
  `/home/claude` module.
- Asserted:
  - the rate table 0f2abffb… against manifest v39;
  - all 12 rate-table `args.inputs` hashes, with closure.py, constants.py and the constants JSONs also against manifest v39;
  - every input path that appears in the manifest.
- **Unpinned inputs** (listed in `pin_status`): `runs/P/tail_cert_log.txt` (dfa9dc17…), `verifier/tail_cert.py`, the 4 Lean files
  (Consts, Table, EIS/Const, Cells/Defs), the gate prototype JSONs (used only for an equality report), and this stage's own scripts.

## Results
1. **Replay** [cert]: `closure.unconditional()` reproduces the stored `unc` block of the rate table exactly (JSON equality, asserted).
2. **Per-cell export** [cert, B&B = `bb.bound_cell`, θ = 0.05, δ = 0.2, L dropped]:
   - There are 10 cells. r1 runs from 1.386950909e-2 (cell 0) to −9.645759737e-4 (cell 9), and Φ from 8.399862488e-17 to 4.569418569e-18.
   - κ = (32, 1, 8) in every cell. Leaf counts run from 3188 to 2613.
   - Each cell also stores aup, hi = Ly_hi, D, r1_lb, q*, and l_k as exact rationals.
3. **Tail** [cert]:
   - δ_t = 0.2, r1* ≤ −2.67665966e-3 (≤ 0), Φ(a*) ≤ 2.398583036e-18, 2569 leaves;
   - a* = 3.6845925283608938e-5 and anchor hi = 2.8356286606946663e-15;
   - ρ, √L_F and F0 are carried over.
4. **Option U** [cert, new B&B]: α ≤ 1.6e-4 and Λ ≤ 2.8180157518940013e-15 give r1 ≤ 1.387143031e-2 (3194 leaves, lb 0.0133716) and
   Φ(1.6e-4) ≤ 8.399862488e-17. These are bit-identical to the gate prototype values (r1 = 0.01387143030298739, Φ = 8.399862487652332e-17).
5. **tail_cert mode s** [cert, structural]:
   - The pinned-run log has H = (2, 5), L = (0, 1), NEG = (2, 2), so lo(H) ≥ 2 holds, and it reads PASS.
   - An in-memory rerun of `tail_cert.run('s')` gives the same result in base mode **and** in θ = 0.05 / δ = 0.2 / drop-L mode.
6. **Φ in exact rationals** [cert]:
   - Φ = Σ l_k²/(4δ n_k), with l_k computed from `rhs_iv.L_list` (the verifier's single list) using Fractions. The constants are the
     exact decimals that arb was given.
   - The verifier's float Φ is ≥ the exact value at the decimal α it evaluated (asserted for all 12).
   - **Finding (records, negligible):** `unc.Phi` evaluates at the decimal `str(alpha_up)`, while the B&B cell uses the double, which is up
     to 1 ulp larger. At the double, the float Φ falls below the exact value by up to 1.1e-16 relative in 3 cases (cell 0, cell 5, option U).
     The exported Φ literals are therefore outward roundings (10 significant digits, up) of the exact value at max(decimal, double, Lean
     literal), so they are valid for Lean.
7. **Literals and tags** [cert]:
   - Directions: r1, Φ and r1* round up (10 significant digits); aup, hi, a* and anchor hi round down (17 significant digits, the
     Table.lean style); D is the exact double.
   - Each literal is checked exactly against its raw value.
   - There are 48 ready-made `@cert` tags (`cells.k.*`, `tail.*`, `optionU.*`). `numerics_table.py` reads them as 48 OK, 0 FAIL, 0 unreadable.
8. **Lean-shaped hjw arithmetic** [cert, exact rationals]:
   - Inputs are the Lean literals: SA/Consts J0, J1, J2, J4, s0, s1, s2, s4, κ_J and c1W; Table A15 twoC, D_k, L0_k, N, ρ and L_F;
     EIS MU1/MU2; μ = 2/25 and ε_I = 3e-5.
   - The exported literals are used as given. F0 is the verifier double. λ_V1 = 202448/363003 (rational, for AM-GM).
   - Lean has no J3 or s3, so m ranges over {0, 1, 2, 4}.
   - The cover check (max(L0_k, L0_{k+1}) + 2C′ ≤ hi_k on every step, and ≤ LU for option U) holds [cert].

| route | X′ | room on constants J_m(1+κ_J), m = 0/1/2/4 | room on slopes s_m |
|---|---|---|---|
| **U_L1** (option U; ½Λ(t₀) ≤ ½(max(LU, N) + 2C′)) | 2.978948e-15 | ×1.31147 / 1.31146 / 1.31146 / 1.31147 | ×1.0000173 / 1.0000160 / 1.0000221 / 1.0000200 |
| U_L2 (option U; ½Λ(t₀) ≤ ½(N + 2C′), as in the gate) | 2.973716e-15 | ×1.31378 (all m) | same |
| cells_L1 (per-cell fallback) | 2.502966e-15 | ×1.56087 / 1.56086 / 1.56085 / 1.56087 | same |

   - The rooms are [cert] given the exact comparison; the printed ratios are rounded [est]. All constants also hold **without** the κ_J
     factor (J_m alone).
   - The slopes have room only from the literal round-up (1.6e-5 to 2.2e-5), as the gate said.
     - X_s = Φ*·L_F/N + F0 = 2.149036968417e-21, while the stored unc X_slope is 2.149036968281e-21.
     - This stage's X_s is higher by 6e-14 relative because Φ* is now the 10-digit up-rounded literal. It is still below s_m.
   - Primary is **U_L1**, the conservative shape (×1.311). U_L2 (×1.314) equals the gate's option-U number.

## Owed
- Pin in the next manifest: `out/hjw_export.json`, `hjw_stage.py`, `tools/*`. Also pin `runs/P/tail_cert_log.txt` and `verifier/tail_cert.py`
  (both still unpinned; R-2 of R_WP22S).
- Records erratum (optional): `unc.Phi` uses the decimal α, not the B&B double (finding 6). No number moves.
- Not done here: the independent `totS` evaluator for HJWCert/CellsCert (LU_SCOPE §6), and the Lean side (HJWCert statement, Φ closed
  form, time integration).
