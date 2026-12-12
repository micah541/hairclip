# G-PU gate report (Dec 10, 2026): Prop. U per-cell closure in exact rationals from the Lean literals

**Verdict: PASS. 168/168 rows, 69/69 closure nodes, no FAIL.** All numbers below are exact rational comparisons [cert]. Every square root is replaced by a decimal witness r with r² ≥ x, checked exactly; √(ln 2) is taken from below via 0.6931471803 (Real.log_two_gt_d9). No arb is used in the closure. No repo file was edited, nothing was committed, and no Lean was emitted or compiled.

## 1. What was run
- Script: `tools/gpu_gate.py` (sha in `SHA256SUMS`).
  - Run under `tools/wd.py`: nice 19, real RSS polled every 0.5 s, killed above 800 MB.
  - Each run took 2.5 s with a peak of 53 MB.
  - Two runs are identical apart from argv (`out/gpu_gate_run{1,2}.json`); the `_cells.json` files are byte-identical.
- **Literal source: the Lean files**, not the export. These are the repo working tree sources (sha256 in the JSON `args.lean_sources`):
  - `LemmaU/Spec.lean`, asserted to be the patched version aeded4f6;
  - `NumUHair.lean` 39e4419f and `NumUHairSweeps.lean` aba76134;
  - `NumUOuter.lean` aef6786b and `QOuterDelta.lean` 1881bbab (both equal to the QHO record);
  - `Glue/HairConsts.lean` (hairK), `SA/Consts.lean` (abar, betabar), `Defs2Far.lean` (gU) and `HandOff.lean` (H2thr, H3thr).
- The closure is the frozen `u_exact.closure` (UX:61–137, hash asserted, the same code replay_v2 ran), fed the Lean literals. On top of it there is an **independent named-witness transcription** of UX:87–122 (`centre_named`). It agrees with the frozen code **exactly**: the same fmpq B_j for all 19 × 3.
- All 66 closure nodes that replay_v2 also has give identical values.

## 2. Literal checks (Lean vs u_export.json)
- **164/164 export fields** are present in Lean with the same direction and the same literal *exactly*. 140 are `NumUHair` fields and 24 are derived `def lit_*` (Ghat, K_jk, c33, c223, footw, W33, Ynext). In every case the certified ball lies on the correct side of the Lean literal.
- NumUHair has no literal field that is not in the export.
- The Lean constants equal the export `lean_constants`: hairK Eh/Bh/C0/C1, Spec.BhFine, SA.abar/betabar, gU = 361147, H2thr, H3thr.
- `Spec.GhatU` equals `NumUHair.lit_Ghat_jk` in all 6 entries.
- The K_jk fold (Kraw + Kz × sup literals), c223 and c33 = W33·C_η/3 + (2,2,2) were re-derived from the Lean literals; each is ≤ its `lit_*`.
- `QOuterDelta.DeltaOTrue_j_le` bounds equal the NumUHair `outer_j` literals (4.492953e-8, 6.791611e-6, 1.145914e-2).
- `zone3Pad[7]` = `Spec.Z1R` = 0.508289.
- **Sweeps.**
  - The Lean `uGrid` (2818 points) equals the export grid. It is strictly increasing, runs from 56 to uYN, and contains all 18 y_c.
  - The 4 lists (2817 values each) equal the export. They are ≥ 0 and **nonincreasing, with 0 increases in each list** (F-9).
  - The tails equal the export.
  - The closed sums (ln r ≤ (r − 1/r)/2, tail/4, divided by c⁻) reproduce the export per-y_c values to within 1e-14, outward.

## 3. Rooms (bound/value, exact; exponent-free decimals are floats of exact ratios)
**Side conditions**
| node | value | bound | room |
|---|---|---|---|
| (R<2) s₀ > 0 | 279667.35 | 0 | ok |
| (R<2) s₁ > 0 | 307231.05 | 0 | ok |
| b-absorber ≥ 71 | 73.00033 | 71 | ×1.02817 |
| (R2) (1−4ā)g ≥ Ĝ₂₂(1+g/56⁴)φ(28) | 361146.69 | 355368.37 | ×1.01626 |
| θ(28) ≤ 3/5 | 0.370102 | 0.6 | ×1.6212 |
| budget level 0: 3/2 + 2·(2/25) | 1.66 | 2 | ×1.2048 |
| budget level 1: 3/2 + 3·(2/25) | 1.74 | 2 | ×1.1494 |
| budget level 2: 3/2 + 5·(2/25)(9/10) + 1/10 | 1.96 | 2 | ×1.0204 |
| level-2 reserve 2 − used ≥ 1/25 | 1/25 | 1/25 | exactly equal (design) |

Note: s₂ = (1−4ā)g − Ĝ₂₂D28φ28 is **negative** (−183039). It is never used: the coupling divides only by s₀ and s₁, and level 2 is governed by (R2). PU-S must not state s₂ > 0.

**(K2): centreB_j(cell) ≤ B̂_j, 19 cells × 3 levels.** All pass. The minimum per level:
- level 0: ×1.0100703 at c168.67–185;
- level 1: ×1.0116835 at the late cell;
- level 2: ×1.0114708 at the late cell.

**U-fine: centreB_j ≤ B̂^fine_j.**
| cell | level 0 | level 1 | level 2 |
|---|---|---|---|
| c150_159 | ×1.00000216 | ×1.00001022 | ×1.00077478 |
| c159_168.67 | ×1.00001199 | ×1.01110730 | ×1.12287430 |
These are exactly the replay_v2 `ufine_room`.

Per-cell table: `out/gpu_gate_run1.json` `rooms_exact`. The X₂ `min` always takes branch a (J·E^k₂) in all 19 cells; Lean still needs the `min` with `min_le_left`.

## 4. Lean shape: sensitivity and the PUArith route
- **Witness digits.** The minimum rooms are unchanged to ≥ 1e-12 relative with witnesses at 18, 17, 16, 15 and 14 digits. U-fine level 0 with 14-digit witnesses is ×1.0000021577452. So **15-digit witnesses are enough with large margin**; the generator uses 18.
- **cellLit route** (the PUArith statement form `centreB j (cellLit c) ≤ B̂_j`). The cell data Σ_in, Σ_E, Σ_X, Σ_rs², S_X and Φ_j were rounded **up** to n significant decimals and the closure redone:
  - n = 15: rooms are identical to ≥ 1e-15 relative (U-fine level 0 ×1.000002157745309);
  - n = 12: U-fine level 0 ×1.0000021577453;
  - n = 9: U-fine level 0 ×1.0000021577365.
  - All of these PASS. The generator's data model uses n = 15 (`GEN.*` rows: 57 (K2) and 6 U-fine, all PASS).
- **`centreB_mono` [hand, structural].** For centreB as a function of the cell data (launch_j, Σ_in, Σ_E, Σ_X, Σ_rs², S_X, Φ_j ≥ 0), with every other input a fixed literal:
  - each data item enters through +, × by nonnegative literals, √, min, and (√tot + Φ)² with both terms ≥ 0;
  - the lower levels' B_k enter the coupling as D28φ28·B_k/s_k (k = 0, 1) and the b-term as b̄B₁/b_den, with s₀, s₁ > 0 and b_den = 2.4893e-4 > 0 fixed literals.
  - So true data ≤ cellLit data ⇒ centreB ≤. This is to be proved in Lean by `gcongr` along the transcription.
  - Caveat: if PU-S lets Ĝ, D28φ28 or Γ₁ vary (as true data rather than literals), monotonicity still holds as long as s₀, s₁, b_den stay positive, because larger data make the denominators smaller. That is then an extra positivity side condition.
- **Generator** `tools/gen_puarith.py` is prepared. In `--plan` mode it reports 19 cells, 8 global + 209 per-cell witnesses, 57 + 6 main lemmas, 10 side-lemma groups, ~2.4–3.6k lines.
  - Emission is **held**: `TAKEOVER/LU_PUS/` does not exist, so `PUForm` is not fixed. The script refuses `--emit` until `NAMES` is filled from PUForm.lean and the main session says go.
  - Data model: `out/gpu_gate_run1_cells.json`. It holds exact decimals: per-cell data, Φ, launch, every witness (radicand and r), the X₂ branch, B_j and rooms.

## 5. Not covered / notes
- (K3)/M1z (Lemma W window margins) are not part of G-PU and were not rerun.
- The Φ_j formula is replay_v2.py:98 (UMAX = 9/100, ā·1.0246, √(D28φ28·∫W e^{−2s}), c′_j e^{0.6}…). PU-S must transcribe that exact formula, or the gate must be rerun on PU-S's form.
- The budget column counts come from u_export `notes.budget` (merged Young at level 2, ε = 1/10).
- Records: `out/` is unpinned (pin stage P).

## 6. Lean (PUArith), Dec 10–11
**Status: all 7 new files compile, rc=0, under `lq_hc.sh` (1 thread, one at a time, autoImplicit=false).**
- No sorry, admit, axiom, native_decide, implemented_by, maxHeartbeats or set_option other than pp.parens.
- Every axiom guard gives `[propext, Classical.choice, Quot.sound]`.
- No existing file was edited and nothing was committed.
- Generated files: 0 warnings. PUArithCore: 10 unused-variable linter warnings.
- Snapshot: `snap/` with `SHA256SUMS`. Logs: `lean_logs/seq_*.log` and `core_try4.log`.

| file | lines | sha256 | content |
|---|---|---|---|
| `PUArithCore.lean` (hand) | 377 | 5b16c024… | `PUCert`, `PUCert.Valid L C`, `ULe`, `UNn`, **`centreB_le_cert`** |
| `PUArithLit.lean` (gen) | ~1050 | c47d459f… | literal lemmas, `unn_lit`, side conditions, Φ and launch bounds, `cellLit_*`, `uLit_*` |
| `PUArithCells1..4.lean` (gen) | 181–233 | e2c297b1… / 7e17dcfb… / f40b3e4d… / beb6cb9f… | `cert_*`, `valid_*`, `centreB_le_Bh_*`, `centreB_le_BhFine_*` |
| `PUArith.lean` (gen) | 86 | 8ca23869… | `centreB_le_Bh_all` (19 × 3), `centreB_le_BhFine_all` (2 × 3), guards |

### The certificate theorem
```lean
theorem centreB_le_cert (hUL : ULe U L) (hU : UNn U) (hC : C.Valid L) :
    centreB U 0 ≤ C.B 0 ∧ centreB U 1 ≤ C.B 1 ∧ centreB U 2 ≤ C.B 2
```
- **What the parts are.**
  - `ULe U L` says that every input centreB reads is ≤ the literal input L. That covers the 10 K_jk, footw₁,₂, c33, c223, L_max, R, Δ_j, δU_j, Ê_j, C0_k, C1_k, and the cell data (Σ_in, Σ_E, Σ_X, Σ_rs, S_X, launch_j, Φ_j).
  - `UNn U` says these inputs are ≥ 0.
  - `PUCert.Valid L C` is the list of local closed-arithmetic conditions: one upper value per UX intermediate, and one √-witness per square root (x ≤ r², r ≥ 0).
  - √(log 2) is bounded below via rl² ≤ 0.6931471803 < log 2 (`Real.log_two_gt_d9`). 1/log 2 ≤ 1/0.6931471803 the same way.
  - 𝒳₂ uses `min_le_left`; branch a is active everywhere.
- **It contains `centreB_mono`.** True data ≤ literal data implies 𝔅 ≤. M9 applies it with U = the true data and L = `uLit_c`. That needs `ULe` (true ≤ literal: QLink, sweeps, launch, Φ) and `UNn` (true ≥ 0).
- Fixed literals (`GhL`, `D28pL`, `Gam1L`) are not varied. `surp 0`, `surp 1` and `bden` are fixed positive literals, as PU-S fixed them.

### The per-cell theorems (generated)
- For each of the 19 centres there is `centreB_le_Bh_<c> : centreB uLit_<c> j ≤ hairK.Bh j` for j = 0, 1, 2, so 57 in all.
- For c150_159 and c159_16867o100 there is also `centreB_le_BhFine_<c> : … ≤ LemmaU.BhFine j`, so 6 more.
- **How they are proved.** `centreB_le_cert (ULe.refl _) unn_<c> valid_<c>` gives centreB ≤ cert.B, and `norm_num` closes cert.B ≤ B̂. Each `valid_<c>` is proved field by field by `norm_num` on decimals.
- **Certificate values.** Every UX intermediate is rounded up to 20 significant digits, and the √ witnesses have 18 digits. All were checked exactly in Python before emission, and again by Lean.
- **Rooms of the certificate route (exact).**
  - (K2) minimum ×1.0100703 at c168.67–185, level 0.
  - U-fine at c150_159: ×1.000002158 / ×1.000010221 / ×1.000774776.
  - U-fine at c159_168.67: ×1.0000120 / ×1.0111 / ×1.1229.
  - These are identical to the gate to ≥ 1e-12 relative.
- **`uLit_<c>`** is `⟨puLit, hairK.Eh, hairK.C0, hairK.C1, cellLit_<c>⟩`.
  - `cellLit_<c>` holds Σ_in, Σ_E, Σ_X, Σ_rs and S_X: the closed sweep sums of the Lean lists, rounded up to 15 digits. Each carries an `@cert` tag pointing to `out/gpu_gate_run1_cells.json inputs/sweep_exact_up25`, which holds the exact sum rounded up to 25 digits.
  - It also holds launch_j (present cells: c₂H₂ + c₃H₃ exactly; late: the UX:118 witness form) and Φ_j (15 digits).

### Side lemmas (PUArithLit)
- `babs_ge : 71 ≤ babs`.
- `R2_holds` (room ×1.01626).
- `theta28_le`.
- `budget_levels`: levels 0, 1, 2 and the level-2 reserve ≥ 1/25.
- `phi_le_<c>_<j> : PhiOf puLit y_c j ≤ Φ-literal`, for all 19 × 3, via `PhiOf_le_wit` and the witnesses √(D28φ28·∫We^{−2σ}) and √D28φ28.
- `launch_le_late_j : launchLate puLit hairK.Eh hairK.Bh j ≤ lit`.
- `launch_le_<c>_j : launchPresent QHair.c2_c QHair.c3_c j ≤ lit`.
- (R<2) is `surp_zero_pos` / `surp_one_pos`, already in PUForm.

### numerics_table
- On the 7 new files: 152 rows (76 tags), all OK, 0 FAIL, 0 UNREADABLE.
- The certificate file `out/gpu_gate_run1_cells.json` is not pinned; it belongs in stage P.

### What M9 still owes (not part of G-PU)
1. Each true sweep integral ≤ the closed sum of the lists, which ≤ the cellLit Σ literal (M6b; Abel lemma plus a closed-sum evaluation in Lean).
   - The 15-digit literals are certified here by Python only, through the @cert tags. In Lean the inequality closed sum ≤ literal still has to be proved (one sum over 2817 terms per y_c).
2. A centre → cell assignment: which cell covers ρ, plus monotonicity in y_c.
3. The true `PUConsts` ≤ `puLit` (from QLink / QLinkOuter), and the true launch/Φ ≤ cellLit (`launch_le_*`, `phi_le_*`, plus Launch.lean).
4. `UNn` of the true data.
