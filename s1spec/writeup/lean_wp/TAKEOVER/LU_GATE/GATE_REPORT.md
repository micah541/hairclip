# Lemma U replay gate: report

**Scope.** Python only: no Lean or lake was run, nothing was committed, and no pinned file or constant was changed. Inputs: repo `fa9efc4` (cert5_lemmaU, the Lean literals) and this session's proof tree. Every input sha256 is asserted against `manifest_v39` (72bf1de5…), or against the hash stated in cert5's README. Two unpinned files are read and their hashes recorded: the paper text and ramp_U's old Y source. Arithmetic is python-flint 0.9.0 `arb` (128 bit, outward rounding) plus exact `fmpq`. sympy is used only to unpickle `tables_exact.pkl`, and every entry is converted to `fmpq` at once.

The same code was run twice (run6, run7: ~191 s each, peak RSS 82 MB, nice 19). The two output JSONs are **identical apart from `argv`**, which holds the output file name.

Result file: `out/gate_run6.json` (rows, notes, closure, the B&B log and the args block). Full row table: `out/rows_table.md`.

## 1. Result

**273 rows** (cert5's 272 rows plus U06x per-cell forcing and U18c literal-table consistency):

| status | count |
|---|---|
| PASS | **264** |
| FAIL | **6** |
| FAIL-KNOWN | 1 (L23) |
| CANNOT-RECOMPUTE | **2** |

* **Basis of the PASS rows.**
  * 219 rows are recomputed here from first principles or from pinned upstream data.
  * 54 rows (Σ_in, Σ_E and Σ_rs2 on 18 y_c values) adopt **cert5's** enclosures. A sup inside an x-integral with a moving argmax would need a new rigorous method. They are checked ≤ the NumU literal and ≤ the stored chain value.
* **All 44 cert5 UNVERIFIED rows are now decided.** 42 PASS and 2 are CANNOT-RECOMPUTE:
  * Ĝ (6), K (10), footw (2), c₃₃, c₂₂₃, Γ₁/κ̃/κ̃₂ (3), Y_next (3), N² (4), Z1 (3), ΔR (3), n_III (3), Ê (3): **PASS** against the paper decimal and the NumU 6-digit literal.
  * The rooms are smallest for Ê (×1.000002 to ×1.000009) and the zone-III values (×1.000005 to ×1.00006). Ĝ is ×1.00002 to ×1.0002, K ×1.0009 to ×1.0015, ΔR ×1.002.
  * ā and β̄ (V43, V44) are **CANNOT-RECOMPUTE**. They are D1 verifier outputs and hypotheses (U6) of Prop. U. The pinned value is read and equals Lean `SA.abar`/`SA.betabar`.
* **The 6 FAILs are one finding, F-2 below:** U23a–d and L21/L22.

**(K2) slack, Lean-shaped.** Every closure input is a literal: cert5's 6-digit NumU table. Each table literal is checked ≥ my own enclosure (row U18c, PASS).
* At B̂ = the certified doubles: **min B̂/𝔅 = 1.0000640**, at cell [168.67, 185], level 0. This reproduces cert5 U24 with independently written closure code.
* At the Lean `hBh` literals (4.8735e-6, 5.5941e-4, 0.36712): **1.0000783**.
* The reported 1.0000677 is cert5's value with its unrounded enclosures. The chain's own design slack is 1 + 1e-6 at the late centre, because B̂ is (1 + 1e-6) × the fixed point under the chain's looser sweeps.
* Also all PASS: U-fine max 𝔅 = (4.87164e-6, 2.62612e-4, 0.0258193) ≤ BhFine; (K1) A(2) ≤ Ê; (K3) min margins ×2.228 / ×2.535 / ×13.94; M1z S₁(2B̂) = 0.2859; Lemma N ≤ 4·N2_ref.

## 2. Port omissions (the three known (A)-chain defects, plus what is new)

I wrote an independent port of the Ĝ/K pipeline: my own Faà di Bruno / At expansion, my own A-coefficient sups, my own Γ_m B&B, my own ramp branch and bound, and the zone-III and closure arithmetic. The structural check: with the chain's A-coefficient sups injected (diagnostic only), my port reproduces `u1_ghat.json` (Ĝ, Y_next), the `u2_K` footw/W33 values and the `ramp_U` foot_out values **bit for bit**. So no term is missing or extra in Steps 1–5, apart from O-1 below.

* **outer_L2 4^p factor: not carried.** In Lemma U the ε = e^{-4s} derivatives are inside the exact tables. The tables' `om` is the weight without ε; this is confirmed by the power-weight sanity (Γ = 1 and κ = 5 = 4 + 1). The only hand-made weight derivatives are L = −4 + RT₁ in ρ̂, C_η and CXI, and the −4 is present in each. Caveat: `tables_exact.pkl` itself was taken as pinned input and not re-derived.
* **alloc radius drop (sympy Rational × arb → Float): not carried in the Lemma U paths.** The bit-for-bit reproduction by an all-arb/fmpq port shows no Float contamination in Ĝ, Y_next, footw, foot_out or W33. `budget_ok`'s `Q_(1,2) - A(fr)` would hit this bug, but only runs with dissipation 0, so it falls through to an exact rational check (asserted).
* **weights_t2 outer-foot AM–GM halves: the halves are not dropped, but there is a related defect O-1.** Every foot Young step charges both parts in full, inner and outer, and each data term covers exactly its support (η′ on [28,56], χ′ on [253,379.5]).
  * **O-1 (new).** `ramp_U.py` computes the outer-foot Y adds, footw_out and W33 from the *contract-convention* class weights: Γ(Θ), κ̃(Θ), and the z₁ sup 0.52 in the class weights. Ĝ instead uses the *primary* items: Γ(Θφ), κ̃_φ and M₁ᶻ = 0.534.
  * Corrected values, with the chain's own sups: level-2 Y₃ add 0.3738215 → 0.3744284; footw_out₂ +0.13%; **chain Ĝ₂₂ 348341.0164 → 348341.315, above the paper literal 348341.1** (still below NumU's 348342); Y_next₂ 1320.21975 ≤ 1320.220.
  * ΔR₂: by my estimate (not computed in this gate), the chain's own value with the correction would sit ~2e-7 above 0.011480.
  * **No consumed number fails.** My own sups are tighter (the chain's naive interval sups are up to +0.24% high), so my Ĝ₂₂ = 348281.1 and ΔR₂ = 0.0114573 (×1.002) both pass. Only the chain's stored values are affected.
  * Fix in a future chain rerun: feed `ramp_U` the primary items. In Lean, simply state the outer foot with the primary class weights.
* **F-2 (new; these are the 6 FAILs).** The H6 / ray→cylinder literals are certified only with the chain's sharper B̂^fine, not with Lean's own `BhFine` = (4.8722e-6, 2.6267e-4, 0.025848). With `BhFine` as the input:

| quantity | value with `BhFine` | current literal |
|---|---|---|
| U-fine K₂ | 0.04695709 | 0.046957 |
| slope | 0.10150296 | 0.1015028 |
| cone K₂ | 0.04768464 | 0.0476842 |
| K₃ strip | 0.05414610 | 0.054146 |

  The same applies to the K₃ literal 0.0541452, already known as L23. The Lean replacement for `ray_to_cyl` (M21) must use, for example, 0.1015030 / 0.0476847 / 0.0469571 / 0.0541462, or lower `BhFine` to the certified per-cell maximum. The H6 margins are large (against 0.25 / 0.18), so this is a literal edit only.

**Own-code defects found and fixed during the gate (for the record):**
* My literal-table closure first omitted K₁₃·X₃. It did not change the binding level-0 slack.
* My B&B tolerances were coarser than cert5's 6-digit literals. Fixed by stopping each branch and bound at its literal.
* c₂ uses a monotonicity proof in arb (sup at y = 60), because cert5's literal for the cell [200,220] has only 1.4e-8 room.

## 3. Recommendation

* **Lemma U's numeric inputs are sound for the Lean route.** All 44 formerly unverified values hold against their literals. The closure holds with the 6-digit literal table, with slack 6.4e-5 at the certified B̂ and 7.8e-5 at Lean `hBh`. No pinned file needs to change.
* **Before M7–M19:**
  * (a) correct the four H6 literals (F-2);
  * (b) state the outer foot with the primary class weights (O-1);
  * (c) record O-1 in the chain erratum: the chain's stored Ĝ₂₂ is 0.3 above its paper decimal.
* **B̂ re-tune (Micah's call): it gives real slack, roughly 1:1.**
  * The study sets B̂′ = B̂(1+δ) and re-derives Ê, C0 and C1 from B̂′, rounded up to 6 digits. The resulting min slack:

| δ | 1e-4 | 1e-3 | 1e-2 | 3e-2 |
|---|---|---|---|---|
| min slack | 1.000164 | 1.001064 | 1.010065 | 1.030066 |

  * The loop gain is ≈ 0.04, and the binding cell stays level 0 [168.67, 185].
  * Costs: new literals in `B3bcStrict` `hBh`, in Ê₂ (0.0567884 → 0.056790 at δ = 1e-2) and in C1.
  * Downstream room: the crude b3bc ratio 0.5007 grows by about 0.39δ against 0.51, so it limits δ ≲ 4%. The (K3) margins (×2.23), M1z (0.287 vs 0.534) and Lemma N (≤ 0.42 of 4·N2_ref) barely move.
  * **Suggested: δ = 1e-3 to 1e-2**, giving real slack 1e-3 to 1e-2 in place of 6e-5.

## 4. What is not covered
* The 54 Σ_in/Σ_E/Σ_rs2 rows use cert5's enclosures (basis = cert5).
* `tables_exact.pkl` and the (A)-interface keys (A0_Rsup, Fg, κᵒ, gp, EA0, Ĝ_core, Dsrc, C1⁰, a_c) are pinned upstream inputs, not re-derived.
* The Lemma O deviations behind zone III (lemmaO_v32_consts.json) are pinned upstream. They match the Lean-proved constants × √t_needed.
* ā and β̄ are D1 outputs.
* The derivations themselves (Prop. U, the table identities) are not re-proved. The gate checks the arithmetic and the code against the paper formulas.

## Files
* `tools/`:
  * `common.py` (pins, exact polynomials, Bell);
  * `g_weight.py` (Γ_m, κ̃ B&B);
  * `g_ghat.py` (Ĝ, Y, foot);
  * `g_K.py` (ramp B&B, folding);
  * `g_zone3.py`;
  * `g_closure.py`;
  * `g_prim.py` (primitives, H6, Lean rows);
  * `run_gate.py` (driver);
  * `make_table.py`.
* `out/`:
  * `gate_run6.json`, `gate_run7.json` (double run);
  * `rows_table.md`;
  * `run*.log`. run1, run2, run4 and run5 are earlier iterations; their JSONs were superseded and deleted.
