# R_QHO: adversarial fidelity review of the Lemma U Step 8 outer-ramp link (QHO)

Dec 10, 2026. Read-only review (Opus); no compiles, and no edits outside this directory.

Targets (repo `/mnt/c/Users/micahw/hairclip`, HEAD 8043db9, untracked files):
- `lean/CWFlow/Hairclip/LemmaU/NumUOuter.lean`, sha 5d5bbba9…
- `QHOuter.lean`, sha 5fa02aa0…
- `QLinkOuter.lean`, sha c44f03f5…
- `QOuterDelta.lean`, sha c6981cfd…

The hashes match `QHO/SOURCES_SHA256.txt`.

Order of work. I formed my own reading first, from these sources:
- `lemmaU_v44.tex` Step 8 (LU:337–357) and Lemma T(iv) (LU:127–137);
- the addendum `step3nl_v4c_uexport_outer` (`outer_fn.py`, `u_outer.py`, `u_outer.json`) and the frozen `g_K.py` / `g_ghat.py`;
- `QHDefs`, `QHGhat`, `Spec.lean`;
- `R_QH/REVIEW_QH.md`.

Only after that did I read `QHO/QHO_REPORT.md`.

## Verdict

**OK WITH FIXES. No BLOCKING item, and nothing false.** REVIEW_QH B-1 is closed.

- **What `DeltaOTrue j` is.** It is the Step 8 formula
  `Δ_j = Δ^R_j·D(253)φ(253) + Δ^{R,b}_j`, with
  `Δ^R_j = q·253⁻⁴·sup(Dφ)·[Σ K^o N² + g222·C222 + g223·C223 + ⅓·W33·C_ξ·C222 + footw·N2²]`.
  - Its inputs are the sups of pointwise-certified kernels and the closed-form constants.
  - Junk `sSup` values cannot satisfy it, because `QLinkOuter` is pointwise (`PwLe`) and `qoTrue_bounds` derives boundedness from it.
  - Nothing divides by zero on the domain.
  - It is not weaker than the paper's quantity. It is ≥ the quantity with exact coefficients, because it uses the literal comps and the literal `Y_next`. That makes it the right object for a consumer bound.
- **The `QLinkOuter` conjuncts** are exactly what the B&B certifies:
  - the domain is contained in the certificate domain (the a-box contains 3/10, the g-box contains gU, t ∈ [0,1], w ≥ 0, v ≥ 0, all covered);
  - `Y = lit_Ynext_j` sits only on the diagonal;
  - the comps match `u_outer.json` exactly (21/21 literals and all comps checked as exact rationals).
- **`OuterPad`** points in the right direction: the pad is ≥ the HEAD `Spec` values.
- **The hand-step lemmas** state what is needed, but the consumer's list is longer than the report says (F-2).
- **My independent recomputation of Δ₀..₂, footw_out_1/2 and W33_out_2 agrees** (§5).

## Findings

### BLOCKING
None.

### FIX

**F-1. Stale generated headers.**
- `NumUOuter.lean:7` and `QHOuter.lean:7` say "NOT pinned yet, NOT compiled". They now compile (QHO `compile_seq_final.log`).
- The installed copies differ from the generator output because of the `+/ -` fix. The header should say so; otherwise fix `gen_lean.py` and regenerate (report F-1).

**F-2. The consumer obligation list (unit M13) is incomplete.**
`QLinkOuter.lean:16-19` and the report's "Remaining hypotheses §4" leave out several facts the Step 8 consumer must still prove:
- **(a) `Θφ ≤ DP`.** This needs `WU ≤ 1` as well as `dphi_le_253`. It is trivial, but it is not stated anywhere.
- **(b) `sup|χ'| ≤ (15/8)/ℓ₁` for the clamped χ.** It is used by Δ^{R,b} (`cRO·chipO`) and by footw (input 22). Only the closed form is written down; a short lemma `S'(t) = 30t²(1−t)² ≤ 15/8` is owed.
- **(c) Domain of the weight constants.** footw_out/W33 use Γ_m(Θφ) and κ̃ as sups over `WtDom` (`QHDefs.lean:67`, which requires `s_ρ ≥ ln 56`). The outer kernels' own domain only requires w ≥ 0. So on the outer ramp the consumer must supply `ρ/λ(τ) ≥ 56` for τ ≥ τ_ρ (the launch rule, LU:96). This fact is not in `OuterFrame`.
- **(d) The bound `|z₁| ≤ z1`.**
  - The consumer must derive it from `z₁ = y f_y − pU₁`, `|fD| ≤ 0.41974` (HEAD `zoneIIIBox_input`) and `pU₁(379.5) ≤ Z1R − b1_pad` (the u_export pU1 field). HEAD then gives ≤ 0.50787 ≤ 0.508289.
  - Also needed: `z1 ≤ M₁ = 0.52`. footw_out is built with M₁ = 0.52 (`u_outer.py`: `outer_foot` with M1q), not with z1.
- **(e) Clamped vs polynomial χ.**
  - `chiO` is the polynomial extension (`QLinkOuter.lean:95`).
  - The true χ = 1 − S is clamped. It is C² at t = 0, 1, but `(χ²)'''` jumps there.
  - The kernels agree with the true cutoff on the open ramp, so the bound holds a.e. The consumer must work a.e. or on the open ramp.
- **(f) Structural zeros.** These are Python asserts (`u_outer.py`: `assert FWS[0] == ZERO and W33S[0] == ZERO and W33S[1] == ZERO`, and `set(GENS) <= {(2,(2,2,2)),(2,(2,2,3))}`). They are baked into `bracketO`:
  - level 0 has no footw, S33, Kzo or cubic terms;
  - level 1 has no S33 or cubic terms.

  `DeltaOTrue 0/1` omits those terms (`QOuterDelta.lean:218-223`). The consumer's level-0/1 foot and cubic classification must show they are empty; the tables show they are (my `items.out`). This should be stated as a hand step.
- **(g) b̄ = `SA.abar`.** `cRO` uses `SA.abar` for **b̄** in Δ^{R,b} (`QOuterDelta.lean:197`; the paper has 8b̄…/(r_χ(1−4ā))). This is correct because `Spec.modAB_input` bounds |b| ≤ SA.abar, and the chain sets bbar = sup_ab = abar (zone3.py:26). The `DeltaOTrue` docstring (lines 18–19) should say "b̄ := SA.abar (modAB_input)".

**F-3. `OuterPad` @cert tags (`QOuterDelta.lean:64-80`).**
- They point at `u_export.json zone3_pad` with kind=d.
- These are hypotheses (D5a), not certified quantities. numerics_table counts them as "OK", which looks like certification.
- Fix: mark them as pad/hypothesis tags, or drop the tags. The report does say this in prose.

### NOTE

**N-1. B&B stopped at maxeval for 13 of 21 fields** (`u_outer.json kill.bb_not_converged`).
- This does not weaken anything. `g_K.bb_sup` (base `g_K.py:161-193`) returns `max(heap top, done)` over a complete cover, so each value is a certified upper bound; only the gap to the lower bound stayed open (≤1.1e-5).
- The cover is complete: 16 t-slices × 8 w-cells (the last is `[16,∞)`) × 3 v-cells (the last is `[2,∞)`), and `outer_geom_fn` handles the unbounded upper ends (p, q, θ, β ranges).

**N-2. Kernel semantics.**
- `LOut = Ξ'/Ξ` and the certificate's `−4 + RP₁` are the same function, because Θφ > 0 everywhere. No Lean lemma is needed for the consumer: the consumer uses the Lean definition, and the identity is part of the [C] premise's evaluation semantics.
- The same holds for `RT_of` (W via P_k(p,q), D via θ): I checked `RT_1..3` against Leibniz with `D'/D = −4θ`, `D''/D = 16θ`, `D'''/D = −64θ`. φ^{(l)}/φ = (−β, β+β², −(β+3β²+β³)) is also correct.
- `pq_sig` gives W with the shift a_W, which matches `WU` in `Defs2Far`.

**N-3. Coordinates.**
- `ThPhiOut` uses σ = s − (ln253+v) + w. With w = ln(253λ₁/ρ) and v = ln(λ₁/λ), this is s − ln(ρ/λ) (`centre_eq`, correct).
- `decO = e^{−4tℓ₁}`, and `ε = ε_e·e^{−4tℓ₁}` holds with equality.
- The (eedge) normalisation of N²₃ matches `Spec.rampNorms_input`: `∫λ⁴∫z₃² ≤ λ₁⁴ q N₃²`.
- `outerDom_of_frame`'s s-range equals the `rampNorms_input` range once `rChi = 253` is unfolded.

**N-4. Rooms.**
- `Δ_j ≤ outer_j` holds exactly, with rooms ×1.000149, ×1.000131 and ×1.000122.
- Any change to the pad, a field or `lit_Ynext` needs the generator rerun.

**N-5. `DeltaOTrue` counts `DP = D(253)φ(253)` twice.** That is the paper's "conservative double count" (LU:357), so it is faithful.

**N-6. Uses of `NumUCanon`.** Consumers still use `NumUCanon`, i.e. Spec's free `NumU`. The switch to `NumUCanonO` and the pins of the uexport and uexport_outer stages are owed (report "Owed"); I agree.

## §5 Independent recomputation

**Δ₀..₂.** Script `tools/recompute_delta.py` (mpmath, 60 digits). I wrote it from the paper formula. The fold rule is also hand-written from the class keys, with the smallest sup removed first: bz for index 0, z1 for index 1. The inputs are the Lean literals.

| | exact reals (ln1.5, e^{1/253000}) | DAG-style (chip via ell1_lo, φ via 253000/252999) | `u_outer.json` DAG | literal |
|---|---|---|---|---|
| Δ₀ | 4.49228202624e-8 | 4.49228202632e-8 | 4.4922820263159e-8 | 4.492953e-8 |
| Δ₁ | 6.79071853613e-6 | 6.79071853630e-6 | 6.7907185363004e-6 | 6.791611e-6 |
| Δ₂ | 1.14577383873e-2 | 1.14577383875e-2 | 1.1457738387476e-2 | 1.145914e-2 |

- The split matches the paper's magnitudes: Δ^{R,b} = (2.594e-12, 3.180e-9, 4.251e-8) against the paper's (2.60e-12, 3.18e-9, 4.25e-8).
- The folded coefficients are K^f_1 = (3.3331, 10508.97, 1814.73, 0.72244) and K^f_2 = (52.503, 937.22, 39783.27, 1821.91). They agree with `KfO11..23`.

**footw_out_1/2 and W33_out_2.**
- I took the L4 and S33 item lists from the frozen `g_ghat.run_levels` at the field literals (`tools/items.py`, read-only import of the chain's classifier). I then assembled the foot formula myself:
  - level 1: Σw_L4 = 1.8245648 (all r = 2), so footw_out_1 = 4387.4323342256;
  - level 2: W33 = 8.0000149399 and Σw_L4 = 44.913 + 91.692 (r = 2, 3), so footw_out_2 = 483352.16524337.
- Both agree with the DAG values 4387.4323342263 and 483352.16524346 to ≤ 2e-13 relative. The tiny excess is from the rounded-up chip. The literals 4387.43233423 and 483352.165244 lie above them.
- `o2198_ev` (outer W33) = `g2219_ev` (inner W33, `QHGhat.lean:1591`) = 80000149399/10⁷ × 10⁻³. The inner W33 DAG was cross-checked independently in R_QH, so the outer W33 inherits that check.
- **Limit of this check:** the item weights come from the chain's own classifier. An independent re-derivation of the L4/S33 item weights from the tables was not done.

## Comparison with QHO_REPORT.md

The report is accurate. Its remaining hypotheses (1–3), F-1, F-2, F-4 and the owed items all agree with my reading. My additions:
- F-2(a–g): the consumer list;
- F-3: the pad tags;
- §5: an outer cross-check of the DAG. The report's F-3 says "the outer DAG has no independent cross-check"; there now is a partial one.

## Records (this directory)
- `REVIEW_QHO.md`
- `tools/recompute_delta.py` and its output `tools/recompute_delta.out`
- `tools/items.py` and its output `tools/items.out`

Python ran at nice 19, one process at a time, well under 800 MB.
