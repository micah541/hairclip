# u_export_outer addendum (tag v4c_uexport_outer): report

Dec 10, 2026.
- **Scope:** Python only. No Lean file was compiled. Nothing was written to the repo, to the u_export stage or to any pinned file.
- **Status:** NOT pinned yet. It belongs in the next manifest (v40 or later).
- **Spec:** TAKEOVER/QH/QH_REPORT.md "Stop" (outer_0..2), plus the main-session decision of Dec 10.

## Verdict: PASS (0 FAIL, 75 rows: 51 PASS, 24 INFO-PASS)

The outer-ramp kernels are now certified fields:
- K^o_jk ×9;
- Kz^o classes ×11;
- C_ξ.

Each kernel is stated as a **function**, and the K fields carry literal **comps**. The three derived literals are footw_out_1, footw_out_2 and W33_out_2.

Δ_j is re-derived as a closed-arithmetic expression DAG in the QH `PE` language (+, ×, nonnegative rationals). Its exact value at the literal input vector is below the NumUHair `outer_j` literals [cert, exact fmpq]:

| | exact Δ_j (g = gU) | NumUHair literal | room | bhat101 NumU room |
|---|---|---|---|---|
| Δ₀ | 4.4922820e-8 | 4.492953e-8 | ×1.000149 | ×1.00154 |
| Δ₁ | 6.7907185e-6 | 6.791611e-6 | ×1.000131 | ×1.00151 |
| Δ₂ | 1.1457738e-2 | 1.145914e-2 | ×1.000122 | ×1.00204 |

- **No Lean literal needs to change.** The u_export value had room of only 5e-7 against its own 7-digit literal. That room is now about 1.2e-4.
- **replay_v2** (the frozen u_export tool) **still passes exactly**:
  - On the unchanged export, its output is identical to the u_export `replay_v2.json` apart from args, in both runs. K2 ×1.0100703, U-fine ×1.0000022 / ×1.0000102 / ×1.00077.
  - On a patched copy carrying the tighter outer literals (4.492283e-8, 6.790719e-6, 1.145774e-2) it also passes. This run is informational. U-fine level 2 rises to ×1.00083.

## 1. Kernels as functions (`tools/outer_fn.py`)

**What changed from `g_K.outer_geom` (u_export / LU_GATE).**
1. φ = exp(K_b e^{−s}) by exact Leibniz, with β = K_b e^{−s} (as in the inner kernel). The old kernel used the ball |φ^(l)/φ| ≤ x(1+3x+x²) for all s.
2. θ(s, g) = g e^{−4s}/(1 + g e^{−4s}) as a function. The old kernel used hull(0, θ(ln253 + t ln1.5, g_hi)).
3. **A new domain coordinate v = ln(λ₁/λ(τ)) ≥ 0**, with s = ln 253 + t ln1.5 + v. The ramp is fixed in physical r ∈ [253, 379.5]λ₁, so the rescaled y = r/λ grows with τ. The old ball and hull existed exactly to cover that τ-dependence. It is now an explicit variable, so the function form is the faithful true quantity.
   - χ = 1 − S(t) and the ε-factor e^{−4t ln1.5} depend on t only.
   - σ = t ln1.5 + w, with w = ln(253λ₁/ρ) ≥ 0, is scale invariant.

**Kernel formulas.**
- K[comps, Y] = e^{−4t ln1.5} (Σ_{(m,c)∈comps} c|rem_m| + Y|ρ̂|).
- C_ξ = e^{−4t ln1.5} |Lχχ′ + χ′² + χχ″|.
- Here rem_m = Σ_{l=1..m} C(m,l)(χ²)^{(l)} RP_{m−l}, RP_k = (Θφ)^{(k)}/(Θφ), Θ = WU(σ; a)·DU(s; g), L = −4 + RP₁, and ρ̂ = ((χ²)″ + 2L(χ²)′)/2.

**Domain.** t ∈ [0,1], w ≥ 0, a ∈ [0, 3/10 + 1e-15], g ∈ [3e5, 6e5], v ≥ 0. It contains the production point a = 3/10 (Lean `WU`) and g = gU = 361147.

**B&B.** Frozen `g_K.bb_sup`, tol 1e-6, maxeval 200000. Final gaps are 9e-7 to 1.1e-5. Thirteen of the 21 runs stopped at maxeval before reaching tol, but every upper bound is certified (the maximum of arb upper endpoints over a cover).

**Sanity, informational.** For every field, the function kernel's upper bound is ≤ the ball kernel's (same comps). It is also ≤ the gate_run7 values, which were computed at tol 1e-4: for example K^o_23 1800.2014 vs 1800.3179, and K^o_22 39365.43 vs 39368.10.

## 2. Fields (`out/u_outer.json` → `fields`; literals are 10-digit outward decimals)

**Ko** (Y = Ynext_j literal on the diagonal):

| field | literal |
|---|---|
| Ko_00 | 13396.54723 |
| Ko_01 | 1800.201803 |
| Ko_10 | 3.333127179 |
| Ko_11 | 10495.16329 |
| Ko_12 | 1800.201664 |
| Ko_20 | 52.50285994 |
| Ko_21 | 937.2184533 |
| Ko_22 | 39365.42953 |
| Ko_23 | 1800.201427 |

**Kzo:**

| field | literal |
|---|---|
| Kzo_1_012 | 0.4618836879 |
| Kzo_1_112 | 51.46675321 |
| Kzo_1_113 | 2.842628232 |
| Kzo_1_122 | 2.842628232 |
| Kzo_2_022 | 7.017856658 |
| Kzo_2_023 | 0.4618836879 |
| Kzo_2_122 | 781.9853918 |
| Kzo_2_123 | 79.71547646 |
| Kzo_2_133 | 2.842628232 |
| Kzo_2_222 | 143.9695606 |
| Kzo_2_223 | 9.475427446 |

**C_ξ:** CXI = 21.38861661.

**Derived (12 digits):**

| field | literal |
|---|---|
| footw_out_1 | 4387.43233423 |
| footw_out_2 | 483352.165244 |
| W33_out_2 | 8.00001493991 |

- footw_out and W33_out are the field route of `g_ghat.outer_foot`. Each literal is at least both the arb enclosure and the DAG value at xLit; the DAG uses the rounded-up sup|χ′|.

**comps (Lean obligation (a)).**
- These are coefficient lists from the base A-sup field **literals** (box M₀ = 0.15, U = 9/100, M₁ = 0.52) times the exact tables (`g_K.coef_arrays` / `coef_Z`). They are 14-digit outward decimals with `comps_sha256`.
- Every comps entry has its own PE expression over the 18 base A-sup inputs. Its exact value at the literals is ≤ the comps literal: 35 rows, tightest room 1 + 7e-16.
- So in Lean: true A-sup ≤ field literal (QLink) ⟹ true coefficient ≤ comps literal (`PE.eval_mono`), and the kernel is monotone in nonnegative comps.

## 3. Δ_j as closed arithmetic (Lean obligation (b))

**Formula** (lemmaU_v44 Step 8, LU:337-357; u_export.py:381-394), with the single g convention:

Δ_j = q·253⁻⁴·DP·[Σ_k Kf_jk N²_k + gen222_j C₂₂₂ + gen223_j C₂₂₃ + ⅓W33_out_j·C_ξ·C₂₂₂ + footw_out_j N²₂]·DP + Δ^{R,b}_j

- Kf = Ko + fold(Kzo), the fold using z₀ ≤ b_z and z₁ ≤ Z1R (smallest sup first, shares 1 or ½).
- Δ^{R,b}_j = 8ā·sup|χ′|/(253(1 − 4ā))·DP·N²_j.
- q = 1/(1 − 4ā) is exact, with ā = SA.abar.

**g convention: g = gU = 361147 everywhere.**
- DP = D(253)φ(253) at gU: D(253) = 1 + gU/253⁴ exactly, and φ(253) ≤ 253000/252999 (exp x ≤ 1/(1 − x)).
- Why it is valid: Lemma U's weight is DU with gU (Lean Defs2Far.gU). DU·phiU is decreasing in y, and y ≥ 253 on the outer ramp because λ ≤ λ₁ after τ₁. So sup_ramp Dφ = D(253)φ(253) at gU. The kernel g-box contains gU, so the pointwise link holds at the production point.
- u_export used sup(Dφ) at g = 6e5 but D(253)φ(253) at gU. Both are upper bounds, so the single convention is just the true quantity. The paper's conservative double count of D(253)φ(253) is kept.

**PE inputs (54).**
- 18 Fa/Fb base, Γ₁..₃(Θφ), κ̃, chip ≤ (15/8)/ell1_lo (QHGhat `chip_le`);
- 21 outer fields;
- N²₀..₃, b_z, Z1R: zone-III pad, Prop. U hypotheses for D5a;
- phi253;
- sqN2, sqN3, sob.

**The three square roots are monotone inputs** with exact rational witnesses (`sqN2_le`, `sqN3_le`, `sob_le`: w² ≥ x). So the DAG is pure + and ×, and QHGhat's `PE.eval_mono` applies unchanged.

**Size.** The DAG has 393 nodes and 41 outputs: 35 comps coefficients, footw_out_1, footw_out_2, W33_out_2, and Δ₀..₂.

**Consistency.** The arb Δ_j (exact log, sqrt, exp and χ′) is ≤ the DAG value, as it should be. The fold matches `g_K.fold`.

**Δ parts at level 2** [arb]: pair 1.12879e-2, foot 1.6024e-4, cubic 9.2285e-6, R^b 4.25e-8, S33 3.66e-7.

## 4. Lean text (`out/lean/`; NOT compiled, NOT in the repo)

- `NumUOuter.lean`:
  - the kernel description and the single-g convention;
  - 20 `comps_*` lists;
  - `UOuterTrue` / `NumUOuter Q`: 21 fields `Q.x ≤ lit` with @cert tags pointing at `s1spec/step3nl_v4c_uexport_outer/out/u_outer.json`;
  - `lit_footw_out_1/2`, `lit_W33_out_2`, `phi253Hi`, `D253`, `outerPad`.
- `QHOuter.lean`:
  - imports QHGhat (for `PE`) and NumUOuter;
  - the DAG as `o<i>` defs, `EO_<output>`, `xLitO`;
  - three sqrt-witness lemmas;
  - bottom-up `o*_ev` (norm_num);
  - `*_le_lit` for all 41 outputs. `Delta_j_le_lit` bounds against the NumUHair outer literals.
- `delta_tree.json`: the DAG with input routes and literals.

The Lean syntax is generated in the QHGhat style but is **unverified**. The sqrt lemma proofs (`Real.sqrt_le_left`) are a sketch.

## 5. Records
- **Double run.** u_outer run1 = run2 apart from argv (2392 s / 2337 s, peak RSS 87 MB). gen_lean ×2 is byte-identical. replay_v2 ×2 is identical.
- **Run conditions.** nice 19; wd.py at 800 MB with a 0.5 s poll; one process at a time; no `ulimit -v`.
- **`args` block.** It records argv, the python and flint versions, prec, PYTHONHASHSEED and every input sha256.
- **Input checks:**
  - u_export stage files (tools/base/{common,g_K,g_ghat,g_weight}.py, u_exact.py, replay_v2.py, out/u_export.json 0859f48f, out/lean/NumUHair.lean) are asserted against that stage's SHA256SUMS;
  - tables_exact.pkl is asserted against the manifest_v39 pin;
  - bhat101 cert 348425e4 is checked by expected hash;
  - repo HEAD is 8043db9, and SA/Consts.lean and Defs2Far.lean are clean blobs;
  - gate_run7.json is used for comparison only.
- **The repo's untracked `LemmaU/NumUHair.lean`** differs from the u_export generated text in docstrings only (QH edits). All of its field-literal lines are asserted equal.
- **Files:** `SHA256SUMS`, `LOG.md`, `tools/{outer_fn,u_outer,gen_lean,patch_export}.py`, `tools/run_all.sh`.

## 6. Open
1. Pin this stage (u_outer.json and the tools) and the u_export stage in the next manifest.
2. Lean:
   - compile NumUOuter and QHOuter (QHGhat first);
   - write `QLinkOuter`: true kernel sup ≤ field (pointwise PwLe form, as in QH), and true comps ≤ literal via the `coef_*` outputs;
   - prove Δ_j(true) ≤ outer_j from QLink + QLinkOuter + the zone-III pad (D5a).
3. The kernel's v-coordinate and the y ≥ 253 / λ ≤ λ₁ facts are the hand link between the true outer-ramp quantity and the function domain. They must appear in the QLinkOuter docstring and the paper's Step 8 text, together with the single g = gU convention.
4. Text: lemmaU_v44 Step 8 should say "sup(Dφ) at g = gU" (not g ≤ 6e5). The Δ^R values move slightly down. The K^o values in the text (13436.03, 10526.19, 39482.30) are contract-convention numbers and are superseded by the field literals.
