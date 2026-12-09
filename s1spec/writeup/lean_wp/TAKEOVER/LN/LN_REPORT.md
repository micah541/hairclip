# LN report: Lemma N -> `SAHypT.outer` for `bsCanon` (Dec 9 2026)

**Status: DONE modulo the zone-III premise (D5a), which is now an explicit premise with an exact number. One
structural finding: that premise has essentially zero room at `N2supR`.**

## Gate (`gate/ln_gate.py`, `gate/ln_pad.py`, exact arb at 256 bits; outputs in `gate/out/`) — ALL PASS on the Lean route
- `N2supR` is the 17-digit outward rounding of the Lemma N formula. That formula uses the exact `w_min = W(0)` and the
  exact `c_δU`. Literal minus formula is 9.4e-19, 2.4e-19 and 4.5e-18 (absolute).
- **The route with Lean's `wminU = 0.73492` FAILS at `N2supR`**, by −5.8e-11, −6.7e-9 and −4.4e-6. The Lean proof
  therefore uses the exact `wExU = (e^{−6/5}(1+16/81)+1)⁻¹`.
- The zone-III budget is `nIIIneed_k = N2supR_k − innerN_k` = 0.0714437404600435286…, 0.3270635931321326336… and
  3.0444109420309716714…. The certified n^III is below it by only **9.4e-19, 2.4e-19 and 4.5e-18**.
- Crude `nIIIneed ≥ 0`: the inner term is ≤ 0.0004, 0.0094 and 0.399 of N2supR. The window geometry also passes:
  700/1.5 ≤ 525, and 350/1.5 ≥ 56.
- `ln_pad.py`: the leaf literals (EhdispR, hairK.C0/C1) allow a uniform raise of `N2supR` of about 1e-6 relative.
  1e-5 fails, through C1_0 and C1_1.

## Lean (new files only, `lean/CWFlow/Hairclip/Glue/`)
Each file compiled with `lq_hc.sh`: rc=0, no messages. The token scan is clean and all 6 guards give
`[propext, Classical.choice, Quot.sound]`.

| file | lines | sha256 |
|---|---|---|
| LemmaNCore.lean | 475 | ee4fbbe98ae5161a… |
| LemmaNCanon.lean | 168 | c1b234e737f479a0… |

### `LN.lemmaN_at` (generic `BSData`, one τ)
- Premises:
  - the four Lemma dU inputs on [τ₁,σ];
  - `regularity_of_smooth` outputs `hv`, `hint`;
  - B3U(a) at `2·Bh`;
  - `0 < Bh k`;
  - the zone-III part `∫_{cIII}^{ln700} (z^A_k)² ≤ nIII`, with `cIII = max(ln350, min(ln700, ln(253λ₁/λ)))`;
  - `0 ≤ innerN + nIII`.
- Conclusion: `outerL2 (vA τ) k ≤ innerN Bh k + nIII`.
- The route is paper LU:396 with these choices:
  - two launched windows, `[ln(Y/1.5), lnY]` and `[ln350, ln525]`;
  - late centres via the IVT on λ;
  - `z^A = z + ∂^kδU` exactly;
  - per window, the paper's `(√(2B̂/w) + p^k c_δU 700^p √ℓ₁)²`, obtained by weighted AM–GM with the optimal weight;
  - if `z^A_k²` is not integrable on O, the integral is 0.

### `LN.outer_bsCanon`
- Gives exactly the `SAHypT.outer` / `SAGapsZ3.outer` shape at `SA.N2supR`, for every σ < τ_mod under `BS(σ)`, **including σ = τ₁**. No window chart is used: `smooth_input_bsOfMod` covers σ = τ₁.
- Premises: those of `A3.sAGaps_of_Z3`, plus `hBh` (A3 form) and
  **`hZ3 : ∀ τ ∈ [τ₁,σ], ∀ k, ∫_{cIII}^{ln700} (z^A_k)² ≤ nIIIneed k`** (D5a).
- `nIIIneed_nonneg` shows that this premise is not vacuous by sign.

## Finding for the main session (decision needed)
Lemma N itself is true and proved, but its D5a premise has **≈1e-18 absolute room** against the certified n^III. To
meet it, D5a's Lean route would have to reproduce `g_zone3.py`'s n^III essentially to the last bit, which is
unrealistic. Options:
- (a) Re-pad `N2supR` by up to about 1e-6 relative, which the leaf literals tolerate. This needs regenerated
  `SA/ConstsR` and LeafR/LeafBoxR/K6 proofs, and gives D5a about 7e-8, 3e-7 and 5e-6 absolute room.
- (b) Raise N2supR further, together with the C1_0/C1_1 literals (Lemma U consumes C0/C1: check the K2 slack of 1.01).
- (c) Run SA at a separate N2 with more room. SA_theorem_statementT is ∀ N2, and the consumers have ×2.4 room up to
  4·N2ref, but the `hairK_leaf` route is fixed at `N2supR`.

`outer_bsCanon` is stated for `N2supR` and `nIIIneed`. After a re-pad, only the `nIIIneed` definition and the call
would change; `lemmaN_at` is generic.

Records: `LOG.md`, `gate/`, `snap/`, `SOURCES_SHA256.txt`. Not lake-built, not aggregated, not reviewed, nothing committed.
