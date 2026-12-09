# G_HJW: gate for `SAHypT.hjw` (H-J-W window integrals)

**Verdict: GO WITH CHANGES.** The chain is sound here; there is no kill and no chain rerun. A new certified export
stage is needed, because the per-cell numbers were never stored, and the Lean premise takes a slightly different form
than LU_SCOPE sketched. The Lean literals `J0..J4`, `s0..s4` and `kappaJ` all hold with room [cert, replay].
No S(A) number moves, and `d1_export*` is untouched.

## 1. What `hjw` states and where the chain got it
- Lean (`SAD1/HypT.lean:49-52`) states: for m ∈ {0,1,2,4} and every window τ₁ ≤ τa, 0 ≤ T, τa+T ≤ τ′,
  `∫_{τa}^{τa+T} VSq(w(τ), m) ≤ J_m(1+κ_J) + s_m T`. It also states `hjw_int` (interval integrability).
  The literals come from `SA/Consts.lean`: J = (6.0245e-12, 8.4668e-12, 1.8738e-12, 6.2463e-8),
  s = (3.4546e-18, 4.8551e-18, 1.0745e-18, 3.5818e-14), κ_J = 0.04242965427210914. The consumers are
  `Asm0Time.hjw_tr/hjw_tr_e` (the layer cake), which feed the S(A) levels.
- Paper source: `lemmaS_A_v44.tex:182-188`, Lemma A:lem:HJ, which rests on `STATEMENTS.tex` Lemma 4 (sufficient check).
- How the chain established it:
  - The verifier `fin13v4c`, `closure.py:211 unconditional()`, runs with θ = 0.05 and δ = 0.2. For each of the 10 march
    cells, a B&B gives `H − (1−δ)N ≤ r1_k s²` with L dropped (`bb.bound_cell` at `Ly_hi`); the cells are only usable
    for every s ≤ s_up because H/s² is nondecreasing (`tail_cert.py`, mode s).
  - It also uses `L − δN ≤ Φ(α) = Σ l_k²/(4δ n_k)` (`unc.py`) and a tail anchor with r1* ≤ 0. This gives
    X_c = 3.74773e-15 and X_s = 2.14904e-21, and from them J_m = X_c/(θ n_m); the window-from-τ₁ form is in
    `rate_table…json:unc`.
  - The window form comes from `fix13_v37chain/t2_A/rigor/hjw_rep.py`. It adds κ_J = (Lup_max − Ly1)/(2X_c) (W1
    fallback, 0.0424277) + F₀τ_march/X_c (W3 repair, 1.92e-6) + an absolute pad of 1e-9. This step does **not** need
    the per-cell r1_k, Φ_k (it uses P_k ≥ 0).
  - Only the per-cell values are missing, and Lean needs them.

## 2. The gate (prototype; not the certified stage)
- **Replay.** `tools/gate_unc.py` reruns `unconditional()` on the pinned rate table (0f2abffb…, asserted against
  manifest v39 and the args hashes), recording every oracle and Φ call.
  - It took 148 s at 73 MB.
  - It **reproduces the stored `unc` block exactly**.
  - Per-cell data are in `out/unc_cells.json`:
    - r1_k runs from +0.01387 down to −0.00097;
    - Φ_k runs from 8.40e-17 down to 4.57e-18, all with κ = (32, 1, 8);
    - the tail has δ_t = 0.2, r1* = −0.0026767 and Φ(a*) = 2.3986e-18.
- **Lean-shaped arithmetic** (`tools/hjw_arith.py`, arb, with the literals as exact rationals; `out/hjw_arith.json`).
  - The whole window is integrated at once, so Λ(τ_t) cancels:
    θ∫NEGV ≤ ½Λ(t₀) + Σ_k c_k D_k + Φ*/ρ + C′ + (F₀ + Φ*L_F/L*)T,
    where c_k = r1_k⁺·hi_k + Φ_k and P = Σ c_k D_k = 1.98705e-16.
  - F₀ is charged to the slope (F₀ ≤ X_s), so the chain's κ_W3 is not needed.
  - ½Λ(t₀) ≤ ½(max(hi_max, N) + 2C′), from `cells_B1` (Λ ≤ L̄ + 2C′). I also checked that L̄ + 2C′ ≤ hi_k on every step.

| route | X′ | room on constants J_m(1+κ_J) | room on slopes s_m |
|---|---|---|---|
| per-cell, Lean-shaped (L1) | 2.50297e-15 | ×1.561 (all m) | 1.6e-5 – 2.2e-5 (literal rounding only; X_s identical to verifier) |
| per-cell, chain shape (no cancellation) | 3.90674e-15 | 5.3e-6 – 1.5e-5 | same |
| **option U**: one θ/δ cell for the whole march (α ≤ 1.6e-4, Λ ≤ 2.8180e-15) | 2.97372e-15 | ×1.314 | same |

- Option U: a new B&B (`tools/gate_uniform.py`, 3194 leaves) gives r1 = 0.0138714 and Φ(1.6e-4) = 8.39986e-17.
- All rows are [cert] **given the B&B**. The margins are these replays of the verifier's own certified code, not
  yet a pinned stage.
- The slopes are tight only by design. They equal the verifier's exactly, so their room is the 5-digit up-rounding
  of the literals; Lean's L_F and N lie 1e-12 and 3e-16 below the verifier's, which is the safe side.

## 3. Lean: separability and size
- **H, L and NEG are already separate.** `Cells/TotS.lean:609-631` defines `totS_H`, `totS_L` and `totS_NEG`, with
  `totS_eq` by rfl.
  - NEGV is the μ-bracket of `totS_NEG` (a one-line def plus a `ring` split). `neg0`/`neg2` match unc's n_k exactly,
    and eiC MU1/MU2/C1W match the verifier.
  - `pairings_le_totS` exports ≤ totS with NEG inside, so the θ-form is free.
  - `totS_L` = forcE0 + ε forcE2 + μ(L0 + ε_I L2) has 9 monomials (A, B, D4, W3, V0..V4) with nonnegative
    polynomial-in-α coefficients, so Φ has a closed form in Lean.
- **Premise (changed from LU_SCOPE).** `HJWCert`, in the `CellsCert` style:
  - It certifies only the H-part on the *whole* range 0 ≤ lyap x ≤ hi:
    `∀ a ∈ [0, aup], x ≥ 0, lyap x ≤ hi → totS_H a N − (1−δ)(totS_NEG N − θ·NEGV N) ≤ r1⁺·hi`.
  - Its justification is the same monotone structure that `tail_cert` mode s certifies. This needs no Lean
    x-scaling lemma (an x-only scaling would be a new ~600–1000-line analogue of the 1300-line joint-scaling proof).
  - It covers 10 cells plus 1 tail anchor, or 1 + 1 under option U, with the anchor also stated from lyap 0.
  - The L-part `totS_L − δ(NEG−θNEGV) ≤ Φ(α)` and `Φ(α) ≤ (α/a)²Φ(a)` are proved in Lean (AM-GM with κ = (32, 1, 8),
    then completing the square).
- **Size (lines, central):**
  - HJWCert statement + generated literals: 150–250.
  - Φ closed form + monotonicity + norm_num at the aups: 400–800 (option U: 1–2 evaluations).
  - Time integration per step and tail, using `TrajHyp.energy`, `cells_B1` (L̄ ≤ hi on steps, ᾱ ≤ aup, tail
    ᾱ = κ√ℓ ≤ a*√(ℓ/N)) and the flux window (∫(φ−s) ≤ C′): 600–1000.
  - NEGV → V_m with the fixed-λ V₁ interpolation and the final norm_num against the literals: 200–400.
  - The bridge to the SAHypT objects (`normsOf`, V_m = √VSq) and `hjw_int`: 150–300.
  - **Total 1.5–2.8k** (LU_SCOPE said 2–3.5k), plus 1–2 hours of Python.

## 4. The certified stage owed (not created)
The stage would go in the new directory `s1spec/step3nl_v4c_hjw/`:
- **What it runs:**
  - It reruns the replay under the run_v4c environment and asserts reproduction of the stored `unc` block.
  - It exports each cell's (aup, hi, D, r1 as an outward decimal, the B&B leaf count), δ, θ and κ, plus the tail
    (a*, anchor hi, r1*), all with @cert tags.
  - For option U, it adds one new B&B at (1.6e-4, max Ly_hi).
  - It recomputes Φ at the needed α in exact rationals, in the Lean form.
  - It re-asserts tail_cert mode s (lo(H) ≥ 2) from the pinned log.
  - It runs the Lean-shaped arithmetic of §2 in exact rationals, asserting room > 1 for constants and slopes.
- **Records:** double run byte-identical (3 min, under 100 MB), then pin in the next manifest.
- **Recommendation: option U.** It needs two certificate premises instead of eleven, the Φ arithmetic is evaluated
  once, and the room is ×1.31. The per-cell route (×1.56) is the fallback.

## 5. Notes
- κ_J from the chain is valid as stated. The Lean route does not use the W1/W3 decomposition at all.
- The B&B (`bb.bound_cell`, q-direction cut) has the same trust status as `CellsCert`. The independent `totS`
  evaluator owed for `CellsCert` (LU_SCOPE §6) should cover `HJWCert` too.
- Files: `tools/{pins,watchdog,gate_unc,gate_uniform,hjw_arith,hjw_arith_U}.py`, `out/*.json`, `LOG.md`, `SHA256SUMS`.
  Nothing outside G_HJW was written; the verifier directory has no `__pycache__`.
