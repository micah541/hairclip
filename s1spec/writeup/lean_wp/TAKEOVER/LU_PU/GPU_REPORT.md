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
