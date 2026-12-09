# A1 report: sharp modulation sups and the `.b1c` IR row at 0.9 (Dec 9 2026)

**Status: DONE. Three new files, each compiled with `lq_hc.sh`, rc=0, no messages.**
- Token scan is clean: no sorry, admit, axiom, native_decide, implemented_by or maxHeartbeats.
- Every `#guard_msgs` axiom check gives `[propext, Classical.choice, Quot.sound]`.
- No existing file was edited, and nothing was committed.

| file (lean/CWFlow/Hairclip/Glue/) | lines | sha256 | compile time |
|---|---|---|---|
| ModSharpNum.lean | 170 | c30e1ea341c5d8dc… | 30 s |
| ModSharp.lean | 257 | d29c430e787596b8… | 45 s |
| ModSharpCanon.lean | 247 | eccf849dac8c693c… | 195 s |

## (1) Joint-sup lemma (ModSharpNum)
- **`ell_row`** is the generic lemma. It combines:
  - an AM-GM step on `2(A+B)W₁`;
  - a second AM-GM step on `L·A`;
  - `TipRay.quad_le_lam`.

  `cubic_mono` shows that F_n is monotone on [0, α₁].
- **`ab_sharp_num`**: the (a,b) right-hand side of `modBoundsR2_2` is ≤ 2.140390000000001e-7 (= SA.abar).
- **`beta_sharp_num`**: the β right-hand side is ≤ 2.354880000000001e-9 (= SA.betabar).
- The witnesses are exactly those of g_ell.json, and all side conditions are closed by `norm_num`.

## (2) `.b1c` row (ModSharpNum, ModSharp)
- **`sset0_num09`**, with t = 236/3125 and λ = 639930.
- **`sset1_num09`**, with t = 1167/50 and λ = 198830000.

  Both bound by (9e-4)² for 0 ≤ K ≤ 30300. RampSupNum.lean is untouched.
- **`b1c_ir_of_Lam`**: |w| and |wD1 w| are ≤ 9e-4 on [10.25, 16.25]. It uses the S0r/S1r sups and K_R16 ≤ 30300.

## (3) Consumer forms
**State level (ModSharp).**
- `abRHS` and `betaRHS` are definitionally equal to the `modBoundsR2_2` right-hand sides.
- `ell_of_Lam`, `abRHS_le` and `betaRHS_le` bound them on the ellipse.
- `modSharp_of_R2` concludes |β| ≤ β̄ and |a|, |b| ≤ ā.

**Representative form (ModSharp).** These take any regular w̄ that equals w(τ) on [-60, 60], at any τ including τ₁ (rule R1):
- `modSharp_rep`;
- `b1c_ir_rep`, the normalised qB1c row ≤ 0.9;
- `ab_window`, `modAB_input_of_rep`.

**Modulation-law glue (ModSharp), all proved:**
- **`deriv_law`**: a `HasDerivWithinAt (Ici a)` at an interior point gives `|deriv f − lt·f| = |β|`.
- **`lamt_DL`**: `|λ̃ + p/4| ≤ D_L` from `λ̃ = −LAMTabs`, using the exact double. The room is about 1e-18.
- **`alphaMod_of_law`**: the `∃ lt` clause of `SAHypT.alpha_mod`, with lt = λ̃.
- **`alphaMod_input_of_law`**.

**`bsCanon` level (ModSharpCanon).**
- `example`s check that `SAHypT.ab` has exactly the type `LemmaU.modAB_input`, and that `SAHypT.alpha_mod` has the `∃ lt` type.
- `qF2_le_of_ab` gives the `.f2` row ≤ 0.5.
- `b1c_ir_supR_rep` gives the clipped supR row ≤ 0.9.
- `bsCanon_ab_of_le` identifies (a, b)(τ) with (𝒜₀, 𝒜₁)(P τ).
- **`modSharp_bsCanon`** holds at one τ. Its premises are those of `Traj.modBoundsR2_wSl`, plus `NumEIW`, `LamOf ≤ peak²` and |α| ≤ α₁.
- **`b1c_ir_supR_bsCanon`**.
- **`modSharp_window_bsCanon`** proves `modAB_input`, the `alpha_mod` clause and qF2 ≤ 0.5 on [τ₁, σ]. Its premises are those of `alphaODE_wSl`, plus `lam_peak` and `alpha_le` on the window. The law is taken from the modulation solution clause.
- **`alphaMod_input_bsCanon`**: the same, plus smoothness of α.

## Limits and notes
- The window/canon statements need `U1ConclX` on [τ₁, σ], which `pathChart_bsCanon` provides only for τ₁ < σ.
  - At σ = τ₁, use the representative lemmas with the hand-off w̄.
  - The `alpha_mod` `Ioo` clause is vacuous there, and `lamt_DL` still provides lt.
  - Producing the `modBoundsR2_2` conclusion at τ₁ (a `ModHyp2` for the hand-off representative) is not part of A1.
- Premises still owed by consumers:
  - `lam_peak` (B1(b) + `lbarPeak_A15`);
  - `alpha_le` (B1(a) + H-3);
  - `MemOthers`/`Jet810` on the window;
  - `ModHairNum2`, `E02Num`, `NumSpectral`, `NumEIW`;
  - smoothness of α for `alphaMod_input`.
- Only the [10.25, 16.25] row of `.b1c` is covered. The other 11 rows are unit A2.
- Nothing false was found. Every G_ELL witness closed as recorded.
