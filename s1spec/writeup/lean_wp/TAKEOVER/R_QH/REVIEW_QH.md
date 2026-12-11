# REVIEW_QH: adversarial fidelity review of the Lemma U true-quantity definitions (unit QH + U12 launch defs)

Dec 10, 2026. Read-only: no compile, no repo edit. Repo `/mnt/c/Users/micahw/hairclip` (HEAD 8043db9; QH/U12 files untracked).
Files reviewed: `lean/CWFlow/Hairclip/LemmaU/{QHDefs,QHLink,QHFold,QHGhat,LaunchDefs,NumUHairBasis,NumUHairComps}.lean` (NumUHair, NumUHairSweeps, Launch, LaunchHair only as needed).
Compared against:
- the paper `lemmaU_v44.tex` (LU);
- the export `step3nl_v4c_uexport/tools/u_export.py` (EXP) and its frozen base `g_weight.py` (GW), `g_K.py` (GK), `g_prim.py` (GP), `g_ghat.py` (GG), `gate_core.py`;
- `out/u_export.json`.

## Verdict
**No false or vacuous definition was found. Every linked `T_*` (97 fields + 36 launch) has the paper's kernel, domain, weights and conventions, and its certificate covers a domain at least as large.** So each [C] premise "true ≤ literal" is what the script certifies. Three exceptions are recorded below (F-1, F-2), and one is blocking for the intended use: **B-1, `outer_0..2` unlinked**.

| group | verdict |
|---|---|
| weight constants Γ₁(Θ), Γ₁..₃(Θφ), κ̃, κ̃₂ | OK |
| D28φ28, φ28, ℓ₁ lower bound | OK |
| A-sups Fa/Fb k = 0..8, base and ramp | OK |
| L_max, R_ratio, C_η | OK |
| Kraw ×9, Kz ×11 | OK (wording W-1; U8 owed, as reported) |
| C_A^D, q^D | OK |
| Δ^in_j | **FIX** (F-1, records only) |
| δU_j, ∫We^{−2σ}, e^{0.6}, c′_j, U₁ windows, pU₁(379.5) | OK |
| launch c2True / c3True | OK (F-2: hand facts inside the cert) |
| PE / Ĝ DAG (`QHGhat`) | OK. The rerun is byte-identical, and the DAG equals the export pipeline at 31 input vectors |
| QHFold (K_jk, c₂₂₃, c₃₃) | OK |
| `outer_0..2` | **BLOCKING** for Prop U (B-1) |
| `NumUCanon` as Spec's `NumU` | OK for `launch_statement`; **BLOCKING** for `uCrude/uFine_statement` until B-1 is closed |

## 1. Field groups (definition vs paper vs certifying script)

**Weight constants (QHDefs:57–90; GW:15–91, gate_core:64): OK.**
- **Kernel.** `ThetaW sρ s = WU(s−sρ)·DU s` and `XiW = e^{−4s}·Θφ` (LU:97–98).
  - `WU` (Defs2Far:172) has (μ, ν, a_W) = (4, 4, 3/10), with ℓ₁ = ln 1.5.
  - `DU` uses gU = 361147 and `phiU = exp(K_b e^{−s})`.
- **Coverage.** The script `GW.certify()` covers more than the Lean domain:
  - σ ∈ ℝ: cells on [−16, 16] plus monotone tails;
  - a ∈ [0, 3/10];
  - θ ∈ [0, θ_max(σ)], with θ_max taken at the default g = 921984 (θ(28) = 3/5) and y_low = max(28, 56e^σ). This covers gU, because θ increases in g and the bounds are affine in θ (evaluated at both endpoints).
  - Lean's `WtDom` = {s ≥ ln 28, sρ ≥ ln 56} gives exactly σ ∈ ℝ with e^s ≥ max(28, 56e^σ).
- **Leibniz transfer (GW:85–91), re-derived.**
  - φ′/φ = −β, φ″/φ = β + β², φ‴/φ = −(β + 3β² + β³), with β = K_b e^{−s} ≤ K_b/28.
  - κ̃_φ ≤ κ̃ + β.
  - (Ξ″/Ξ)₊ ≤ K2₊ + 2|L|β + β² + β, because (L−β)² + L′ + β is the exact expression.
  - These match `kGamThetaPhi`, `kKapXi` and `kKap2Xi` (max 0) term by term.
- **Paper use.** Steps 1 and T(iii) use Γ_m(Θφ) and κ̃ over the whole support. Here s_ρ(τ) ≥ ln y_c ≥ 56 for τ ≥ τ_ρ, so `WtDom` is the right domain (not too strong).

**Closed forms (D28φ28, φ28, ℓ₁): OK.**
- Same expressions as gate_core:144 and EXP:181–183.
- `ell1_lo` is correctly reversed: field ≤ true.

**A-coefficients (QHDefs:99–110; GG:43–56): OK.**
- `kFa k f = |a^{(k)}(f)|` with `LemmaO.coefA = ((1+f²)²)⁻¹` and `coefB = −3f((1+f²)³)⁻¹` (LemmaO/Defs:30–32).
- The script's 1000 cells cover [−M, M] exactly, M = 3/20 (base, box M₀ of LU:107) or 11/100 (ramp core box, LU:320).
- `kFa0_le_one` correctly proves the two Fa_0 links (|a| ≤ 1 ≤ literal).

**Inner ramp: L_max, R, C_η, Kraw, Kz (QHDefs:112–186; GK:64–93, 132–143; gate_core:175–190; EXP:287–306): OK.**
- **σ convention.** σ = s − ln 56 − w = (t−1)ln 2 − w, the same as GK:68 and GK:73.
- **Shared terms, checked term by term against `inner_geom`:**
  - the `RP_k` Leibniz with φ (GK:79–81);
  - `rem_m` (l ≥ 1);
  - L = −4 + RP₁ (Ξ = εΘφ, no η);
  - ρ̂;
  - ceta = Lηη′ + η′² + ηη″.
- **Scaling.** The inner `dec = 1`, so the kernel is "per unit εΘφ" as in LU:320 ("column k multiplies ∬ εΘφ z_k²").
- **Boxes.** t ∈ [0, 1], w ∈ [0, 16] ∪ [16, ∞) (`w1 = None`, i.e. σ → −∞, handled by p_hi = 1, q_lo = 0), g ∈ [3·10⁵, 6.4·10⁵]. These match `InnerDom` exactly.
- **L_max** is at g = gU only (BXg, gate_core:177–178), and `InnerDomU` is at gU. **C_η** is over the g-range, as is `InnerDom`.
- **Comps and Y, checked by script.** All 20 comps lists are identical (exact rationals) between `u_export.json` and `NumUHairComps.lean`. `Y = lit_Ynext_j` sits exactly on Kraw_jj and `Y = 0` on all the others, as in EXP:301.
- **B&B soundness.** `bb_sup` returns the max of arb upper endpoints over a cover (heap remainder plus unsplittable cells). It is a certified upper bound even when it stops on `maxeval` or `tol`.
- **R_ratio route [L].** `kRatio` is at a fixed centre and gU, which is Lemma S's hypothesis (LU:235, LU:329: I = [ln 28, ln 56], Ξ = εΘφ). The route from L_max is sound (|s₁ − s₂| ≤ ln 2). The arithmetic is exp(3.43119 ln 2) = 10.7867624 ≤ 10.7868 (room 3.5e-6, recomputed).
- **One-sided derivatives at the ramp ends.**
  - `etaP = uS((s − ln 28)/ln 2)` (the polynomial) on the closed ramp gives the inside one-sided values, as `tpoly` does at t = 0, 1. Example: (η²)‴(ln 56⁻) = 120/ln³2, the jump stated in LU:304.
  - At t = 0 all derivatives of S² up to the 5th vanish. At t = 1, (η²)′ = (η²)″ = 0. So the clamped η and the polynomial agree to C² across both ends, and differ only in the third derivative at a single point.
  - This is not a defect. The consumer needs a bridge lemma: the derivatives of the clamped η² agree with those of `etaSqP` on (ln 28, ln 56), and the endpoints are measure zero (U8/M12).

**Launch (b) (QHDefs:188–208; GP:94–108): OK.**
- **C_A^D.** `c2Fun 56` on [28, 350] uses the same function as GP:94. The clamp makes the covered set exactly [ln 28, ln 350].
- **q^D.**
  - The finite sum of 60 terms plus the geometric tail e^{−4(σ₀+60ℓ−ℓ−a)}/(1 − (2/3)⁴) was re-derived: W(σ) ≤ e^{−4(σ−ℓ₁−a)}.
  - The script divides by the literal 0.73492 (`wminU`), as `T_qD` does. This is conservative against the paper's 1/w_min.
  - The `Summable` conjunct is true.
- **Δ^in_j:** see F-1.

**Mismatch, forcing, U₁ (QHDefs:210–260; GP:52–68, 170–194; EXP:339–366): OK.**
- **δU_j.** The script uses c_δU ≤ 1.46343e-8 (the literal), and `T_deltaU` uses the exact `Profile.cdU`. Then `cdU_le` plus monotonicity gives the link. Route [L] is correct.
- **∫We^{−2σ}.** The core [−24, 24] by acb.integral plus the two tails e^{4a−48}/2 and e^{4(ℓ+a)−144}/6 was re-derived. The integrability conjunct is true.
- **c′_j.** `PhiF U = coefA(U)(p²−p)U + coefB(U)p²U²` equals `SA.slopeG` at V = U₁ (V_s = pV, V_ss = p²V; SA/Defs:128). It also equals GP:180's N/(1+U²)³.
  - `DopSub` matches the script's `op`, and the order (D−3), then (D−2), then (D−4)^j matches GP:182–185.
  - D = y∂_y on functions of U₁ = cy^p is pU d/dU, which matches LU:359.
  - The 4000 cells cover [0, 0.1] ⊇ (0, 0.1].
- **U₁ windows.** U₁(1.5b) at the right cell end, `cU` = 816/625, `alpha1` = 3/20000, `pExp` = 5123/5000. This matches EXP:362–369.

**Launch (a), c2True / c3True (LaunchDefs:31–51; GP:109–136): OK (see F-2).**
- c₂ is the sup over the cell × [28, 60], and c₃ is the sum of five window terms with sup W over the cell × [y_k, 1.5y_k]. Both are exactly LU:145.
- c₃: the script's σ-range [ln(y_k/b), ln(1.5y_k/a)] is exactly the image of the cell × window, and its case split on the unimodal W is correct.

## 2. Ĝ / Y_next / footw / W₃₃ (QHGhat) and the fold (QHFold)

- **`PE.eval_mono` is sound.**
  - Constants are `c n d` with n, d : ℕ (so ≥ 0), and the only operations are + and ×.
  - The `mul` case uses `mul_le_mul` with 0 ≤ eval x b and 0 ≤ eval y a, the latter via `eval_nonneg hx a` and monotonicity. Only x ≥ 0 is needed.
  - The generator asserts every constant ≥ 0 (`C(q)`). The table entries are asserted ≥ 0 at load (GG:30), `eval_At` uses |c|, and the Bell coefficients are ≥ 0.
  - Detail: `xLit _ = 0` for i ≥ 25, so the true input vector must be defined as 0 beyond index 24.
- **Rerun.** `gen_ghat_pe.py` at nice 19 under `wd.py` (800 MB) reproduces `QHGhat.lean` byte for byte: sha256 `2565b546…` = repo file = `gen2_QHGhat.lean`. The `.json` is identical, and all 12 outputs are ≤ their literals in exact arithmetic. Log: `R_QH/gen_ghat_rerun.log`.
- **Independent equivalence check (`R_QH/xcheck.py`, log `xcheck.log`).** The DAG is evaluated exactly and compared with the frozen `g_ghat` pipeline itself, with the export's sequence copied verbatim from EXP:197–262: `run_levels` → `outer_foot` Y-adds → `run_levels(yadd)` → `level_YC` (merged, ε = 1/10) → `ghat` / `inner_footw` / `w33`. The base-box `_SUP`, `GG.ETAP` and `GG.CHIP` are overridden with the test inputs.
  - Inputs: the literal vector, 5 random vectors (each input × U[0.5, 2]), and 25 single-input × 1.5 perturbations.
  - Result: all 12 outputs agree to ≤ 5.5e-59 relative.
  - So the expression tree **is** the export's field-route pipeline, as a function of the 25 inputs, not just at one point.
  - The base-box A-sups (M₀ = 0.15), U_max = 0.09, M₀^z = 0.16, M₁^z = 0.534 (M₁ = 0.52 only in the outer-foot Y-adds) and δ_o = 10⁻³ are consistent with LU:288–318.
- **Inputs η′_max and sup|χ′|.** The true values are (15/8)/ln 2 and (15/8)/ℓ₁ (max S′ = 15/8).
  - `xLit` uses the ceilings 2.705053202682 and 4.624319084430, which follow from ln 2 > 0.6931471803 (`log_two_gt_d9`) and ℓ₁ ≥ 0.4054651 (the `ell1_lo` link). Both verified.
- **QHFold.** `Kf_*` reproduces `notes.K_fold` entry for entry: the smallest-sup low index is removed first (0.11 < 0.534); columns get share 1 or ½; (1,3,3) goes to K₂₃; the cubic classes go to c₂₂₃/c₃₃.
  - Because all terms are ≥ 0, `linarith` from `NumUHair Q` is valid.
  - `c33f_le` correctly needs W ≥ 0 and C_η ≥ 0.

## 3. Findings

**B-1 (BLOCKING for Prop U, confirms the QH stop): `outer_0..2` have no meaning.**
- `QLink` omits them. With `NumU := NumUCanon` they are bare literals (4.492953e-8, 6.791611e-6, 1.145914e-2).
- Prop U (LU:265, Δ_j in 𝔅_j; Step 8 = SCOPE M13) consumes Δ_j as a bound on the outer-ramp contribution. No hypothesis of `NumUCanon` supplies the outer-ramp kernels it is built from: K^o, Kz^o, C_ξ, footw^out.
- So `uCrude_statement NumUCanon …` and `uFine_statement NumUCanon …` cannot be proved as they stand.
- **Fix (agree with QH):**
  1. Add an export addendum with K^o and Kz^o as fields with comps: the χ = 1 − S kernel on r ∈ [253, 379.5]λ₁, dec = e^{−4tℓ₁}, a ∈ [0, 0.3+], g ≤ 6·10⁵, and φ as the ball of GK:112–116.
  2. Add C_ξ.
  3. Make footw^out a DAG output; it is closed arithmetic over the same items, like `footw`.
  4. Derive Δ_j as a Lean theorem over (N², b_z, Z1R) as hypotheses.
- **Records.** The pad and N² used by the export (b1 0.42016, b_z 0.014306, N² (8.289e-5, 0.10160, 1.35806, 25350)) are the **unapplied** `Spec_lean.patch` values. HEAD `Spec.lean` still has 0.41974 / 0.014291 / the old `rampN2`. The outer link must be made against the patched Spec.

**F-1 (FIX, records/doc): Δ^in_j is certified at slightly different ā, β̄ than Lean's `cdU`.**
- `T_Delta_in` uses the exact `Profile.cdU` with `SA.abar = 2.140390000000001e-7` and `SA.betabar = 2.354880000000001e-9`.
- The certificate (GP:54, 105–107, via gate_core:58) uses ā = 2.14039e-7 and β̄ = 2.35488e-9 exactly. These are smaller by 1e-22 and 1e-24 (relative ≈ 5e-16).
- c_δU is increasing in both, and the rooms are ×1.00000095 / ×1.00000083 / ×1.0000033. So true ≤ literal still holds, but the [C] premise is not literally what was certified.
- The QH docstring claim "exact c_δU" (QHDefs:202) should say "certified at ā = 2.14039e-7 and β̄ = 2.35488e-9; Lean's literals are larger by < 1e-15 relative and are covered by room ≥ 8e-7".
- Alternatively, rerun U08d with the Lean literals in the pin stage.

**F-2 (FIX, wording of the [C] premise): the launch-cell cert uses two hand facts not checked in arb.**
- c2True over the whole y_c-cell is bounded by the value at y_c = a and y = 60. The y-monotonicity is checked in arb at y_c = a (GP:113–121). The y_c-monotonicity (W increasing for σ ≤ ℓ₁/2, with σ ≤ ln(60/56) = 0.069 < 0.2027) is only stated.
- c₃ uses the unimodality of W, peak at ℓ₁/2 (GP:129–135).
- Both are true: W′/W = 4(p_W − q_W), and W is symmetric about ℓ₁/2 (LU:93, [P]).
- The `LaunchLink` docstring should list them as hand inputs of the certificate, or as two small Lean lemmas.

**W-1 (wording).** QHLink Kraw/Kz docstrings: "eps-weight x (…)" reads as if ε multiplies the kernel. Inner `dec = 1`; the kernel is per unit εΘφ, which `kerK` correctly omits. Say "per unit εΘφ".

**N-1 (owed, as reported):**
- U8: true coefficients ≤ comps, and kerK monotone in the comps and in Y. The true Y_next is 1308.75 ≤ lit 1320.22; `Ynext_2_le_lit`.
- U7: derive the base terms in exactly the `E_*` DAG form.
- The η bridge lemma (§1).
- The [L] links.

**N-2 (paper deviation, text round).** Level-2 Ĝ uses the merged Young steps per column with ε = 1/10 (EXP decision (b)): Ĝ₂₂ = 342768.35 vs the paper's 348341.1, with budget 3/2 + n_top·(2/25)(9/10) + 1/10 ≤ 2. The step is valid (Cauchy–Schwarz per column), but LU:300 and LU:315 describe the unmerged, zero-slack route. The text needs updating before U7 is written against it.

## 4. Is `NumUCanon := NumUHair QHair ∧ QLink QHair` the right substitute for Spec's free `NumU`?
- **Shape: yes.** `NumUHair QHair` ⇔ `SweepCert` (meaning fields by `le_rfl`); all certificate meaning sits in `QLink QHair`. The ⚠ in QHLink:14 is correct: `NumUHair QHair` alone carries no meaning-field content.
- `launch_holds` (U12) needs `NumUHair Q ∧ LaunchLink Q`, and `QLink.launch` supplies it. So `launch_statement NumUCanon` is fine.
- **Prop U (M11–M19) consumes:**
  - L/I/R^E/R^X/rs/F/C/B^b/Φ: covered. The weight constants, A-sups (via the DAG), Kraw/Kz (via the fold, plus U8), L_max, R, C_η, D28φ28, c₂/c₃, C_A^D, q^D, Δ^in, δU, ∫We^{−2σ}, e^{0.6}, c′_j, U₁, pU₁ and the sweeps are all present with true meaning.
  - The closed-arithmetic items are derivable in Lean: J, Φ_j, the M1z checks, θ(28), (R2)/(R<2), and s_k.
  - **The only consumed number without meaning is Δ_j (B-1).**
  - Hand-off thresholds, (A) data, the pad/N² and modulation bounds are hypotheses, not NumU, which is correct.
- **Verdict:** right substitute once B-1 is closed. Until then it is sufficient only for `launch_statement`.

## Records (`TAKEOVER/R_QH/`)
- `REVIEW_QH.md` (this file)
- `xcheck.py`, `xcheck.log`: DAG ≡ pipeline at 31 vectors; peak RSS 68 MB, nice 19
- `gen_ghat_rerun.log`: rerun of `gen_ghat_pe.py`, output byte-identical; the rerun file was written to the scratchpad, not the repo
