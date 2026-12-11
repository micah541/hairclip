# u_export stage (tag v4c_uexport): report

Dec 9, 2026.
- **Spec:** `writeup/lean_wp/TAKEOVER/U_GATE/U_GATE_REPORT.md` §3–5, with the main-session decisions (a)–(e).
- **Status:** not pinned. Python only. No Lean file was compiled or edited. Nothing outside this directory was written.
- **Labels:** [cert] = arb with outward rounding, or exact fmpq with rational square-root witnesses. [est] = estimated.

## Verdict: PASS (kill criterion not triggered)

1. **Every exported value is on the right side of its literal.** 164 fields. Checked three ways:
   - in the export (assert);
   - in replay v2, from the printed ball and the raw value;
   - by numerics_table's own `read_raw` on all 164 `@cert` tags: 0 bad.
2. **Replay v2 (exact closure from the exported literals only): every node passes** [cert]. Details in §3.

## 1. Decisions as implemented

**(a) Zone-III minimal pad**
- Box: b0 = 0.10032, b1 = 0.42016, bz = 0.014306.
- N² = (8.289e-5, 0.10160, 1.35806, 25350).
- Each N²_k is at least the HEAD `rampN2` value.
- The pads are hypotheses of Prop. U. They are not certified here; D5a must produce them.

**(b) Merged Young at level 2, ε = 1/10**
- Columns 2 and 3 have 2 and 3 top steps.
- Budget at level 2 [cert, exact]: 3/2 + 5·(2/25)(9/10) + 1/10 = 49/25.
- **Reserve: 1/25 a_min.** Levels 0 and 1 keep slacks 17/50 and 13/50.
- The merged level is re-derived from its pieces. The unmerged re-derivation reproduces `run_levels` (regression assert).

**(c) Field-route Ĝ** [cert, 9 digits]:

| Ĝ₀₀ | Ĝ₁₀ | Ĝ₁₁ | Ĝ₂₀ | Ĝ₂₁ | Ĝ₂₂ |
|---|---|---|---|---|---|
| 51321.6889 | 4.93710231 | 33960.0394 | 27.9779538 | 458.488411 | **342768.35** |

- Enclosure of Ĝ₂₂: 342768.34993.
- (R2) threshold: 348341.8203. (R2) node room ×1.01626.
- Y_next₂ (merged) = 1320.22, room ×1.0088 against the old literal.

**(d) Z1R = 0.508289** [cert]
- It is ≥ b1 + pU₁(379.5) = 0.42016 + 0.0881284521 = 0.5082884521.
- **0.50787 is not outward-correct** at b1 = 0.42016 (room 0.99918), so it was not used.
- Z1R ≤ M₁ = 0.52 and Z1R ≤ 0.534.

**(e) Sweep grid and Φ**
- Grid: log-step 0.0025 with 800 y-cells. 2818 rational grid points, i.e. 4 lists of 2817 values (7 digits, outward), plus 4 tail fields.
- Φ_j is closed arithmetic from 4 forcing fields with witness square roots. The NumU Φ literals are not used.

## 2. The export (`out/u_export.json`)

**Fields: 164.** 140 are meaning fields [cert]; 24 are derived literals (closed arithmetic from field literals) [cert].

| group | count | contents |
|---|---|---|
| weight | 9 | |
| A-coef | 36 | sup \|a⁽ᵏ⁾\|, \|b⁽ᵏ⁾\|, base 0.15 and ramp 0.11; 10 digits |
| inner-ramp | 38 | see below |
| Ghat(arith) | 9 | Ĝ ×6, Y_next ×3 |
| launch | 41 | |
| mismatch | 3 | δU_j |
| forcing | 5 | |
| K3 | 15 | U₁ at the window ends |
| outer-ramp | 4 | Δ_j ×3, pU₁(379.5) |
| sweeps | 4 | tails ST_k; the lists themselves are under `sweeps/G/*` |

**Inner ramp (38 fields):**
- Scalars: L_max, R, C_η.
- Footw₁, footw₂ and W33, derived from the A-sup literals.
- **9 `Kraw_jk` and 11 `Kz_j_*` B&B fields, each with `comps`.** The comps are coefficient lists computed from the ramp A-sup **literals** × the exact tables, at 14 digits, with a `comps_sha256`. The B&B was rerun with these literal coefficients (tol 1e-5, gaps 7e-6 to 1.06e-5).
- K_jk ×10 = Kraw + the exact fold of the Kz fields (box sups 0.11 and 0.534).
- c33 and c223.
- All 10 K_jk, c33 and c223 keep their NumU literals [cert], rooms ×1.00096 to ×1.0016.

**Per-field record:** `arb_ball` (30 digits), `raw`, `lit` (exact decimal), `dir`, `room`, `method`, `lean_field`, and `cert_tag` in numerics_table format. Where the literal is finer than a double (Γ₁(Θ) = 4 + 5.4e-22), `raw` is stored as an exact decimal.

**Outer Δ_j at the pad** [cert] = (4.492953e-8, 6.791611e-6, 1.145914e-2). This is ×1.0014 / ×1.0014 / ×1.0019 below the NumU `outer_j` (informational).
- The ingredients K^o, Kz^o, CXI, footw_out and W33 are the gate's B&B enclosures, entering as arb. They are **not** separate fields yet. Lean's closed arithmetic over K^o still needs its own fields (open).

**Also in the export:** `args` (argv, python, flint, prec, PYTHONHASHSEED), the sha256 of every input, and the repo blobs.
- Input hashes: manifest_v39 pins are asserted by the frozen gate. bhat101 cert 348425e4 and the frozen U_GATE tools are asserted. divform_L012.json is recorded as UNPINNED.
- Repo HEAD 8043db9: the 10 Lean files read are clean, with `git hash-object` = HEAD blob.

## 3. Replay v2 at the exported literals (`out/replay_v2.json`) [cert, exact]

| check | value | room |
|---|---|---|
| (K2) min B̂/𝔅 | at [168.67, 185], level 0 | ×1.0100703 |
| late centre, levels 0 / 1 / 2 | | ×1.0976 / ×1.01168 / ×1.01147 |
| U-fine vs Lean BhFine, levels 0 / 1 / 2 | | ×1.0000022 / ×1.0000102 / ×1.00077 |
| (R2) | | ×1.01626 |
| (R<2) s₀, s₁ | > 0 | |
| θ(28) ≤ 3/5 | | |
| b-absorber factor | 73.0003 ≥ 71 | |
| (K3) window margins, min | M0 at [159, 168.67] | ×2.225 |
| M1z: S₁(2B̂) ≤ 0.534 | 0.2873504 | ×1.858 |
| M1z: S₁(2B̂) ≤ NumU 0.287351 | | ×1.000002 |
| level-2 budget reserve | 1/25 | exact |

- **Late centre, level 2, terms under the root** [cert]: launch 0.14101, ramp X 0.14088, inflow 0.07179, outer 0.01146, T223 4.5e-4, rs 1.8e-4, S33 7.5e-5, foot 7.5e-5. Total 0.36658, against B̂₂ = 0.370787.
- **Sweep sums:** the closed sums from the exported lists reproduce the export's per-y_c values.
- **Re-derived K_jk, c33, c223, Z1R** are all ≤ their literals.
- **Cross-check against the gate's arb `g_closure`:** agrees to 4.0e-12 relative.
- **Effect of the merged Ĝ₂₂.** It lowers rs, which raises U-fine level 2 from ×1.0007 (U_GATE run3) to ×1.00077. (K2) and U-fine levels 0 and 1 are unchanged from run3's minimal-pad values.

## 4. Other outputs

**`out/lean/NumUHair{Basis,Comps,Sweeps,}.lean`** (generated by `tools/gen_numu.py`; not compiled; not in the repo):
- the sweep profiles and `SweepList`/`SweepTail` over `WU`/`DU`/`phiU` of Defs2Far;
- the 20 comps lists;
- the grid and the 4 lists;
- `UHairTrue` + `NumUHair` (136 meaning fields with `@cert` docstrings, 4 list fields, 4 tail fields);
- the 24 derived literals as `def lit_*`.

Two things in the generated text still need a proof: that `uS` = `sstep` on [0, 1], and that the profiles match. The text is byte-identical over two generations.

**`out/Spec_lean.patch`** (not applied; `patch --dry-run` against the HEAD blob succeeds):
- `zoneIIIBox_input`: 0.41974 → 0.42016 and 0.014291 → 0.014306;
- `rampN2` → (8.289e-5, 0.1016, 1.35806, 25350);
- new `def Z1R := 0.508289`;
- new `def GhatU` (the 6 field-route Ĝ, Ĝ₂₂ = 342768.35).

The consumers A3Improve and A4Wire use the definition names only.

## 5. Records
- **Double run:** u_export run1 and run2 (497 s and 500 s, peak RSS 86 MB) are identical apart from argv. replay_v2 ×2 are identical apart from argv. gen_numu ×2 are byte-identical.
- **Run conditions:** nice 19; RSS watchdog `wd.py` polling every 0.5 s at 800 MB; one process at a time (`tools/run_all.sh`).
- **Files:** `SHA256SUMS`, `LOG.md`.
- **Unchanged inputs:** manifest_v39 (72bf1de5) and bhat101 (348425e4).
- **The gate's own rows inside the import:** 264 PASS, 6 FAIL, 1 FAIL-KNOWN, 2 CANNOT. The 6 FAIL are LU_GATE's H6/F-2 rows at the *old* BhFine (known, superseded); they are not used here.

## 6. Open / not covered
1. The pin stage (manifest v40) is not done.
2. Lean must still prove, for each comps entry, true coefficient ≤ literal. The Ĝ / Y_next / footw / W33 derivations must be redone in Lean from the A-sup fields.
3. The K^o ingredients of Δ_j need their own fields.
4. The zone-III pad and N² must be produced by D5a. R1 room is only 1.1e-4 to 8e-4 [est, U_GATE].
5. U-fine level 0 room is ×1.0000022. Lean witnesses need at least 15 digits.
6. `divform_L012.json` and `tables_exact.pkl` are taken as in U_GATE: matched, not re-derived.
