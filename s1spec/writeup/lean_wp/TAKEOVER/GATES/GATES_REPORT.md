# GATES — DESIGN1 gate A0 (chart block) and gate PF (flux), 2026-12-08

Python only; nothing pinned or committed was changed. Records: `LOG.md`, `tools/`, `out/`.
Rerun everything with `tools/run_all.sh` (nice 19, `ulimit -v 800000`, one process at a time, about 30 min).
Every JSON carries an `args` block: argv, versions, and every input with its sha256. Inputs pinned in
`FINAL_manifest_v39.json` are asserted equal; a mismatch aborts the run. Tags: **[cert]** arb/exact,
**[sym]** exact sympy, **[float]** diagnostic.

## Verdicts

| Gate | Verdict |
|---|---|
| A0, generation and structure | **PASS**. Largest atomised stage object has 169 monomials (kill limit about 400). Even unatomised, Top⁴Fx has only 1715 monomials. |
| A0, identification Lean form ≡ certified χ_k | **PASS** for k = 0..4. Checked at 6/6 exact rational points per k; symbolic `cancel` passes for k ≤ 2. |
| A0, literal replay (n1 boxes) | **15/18 reproduced** to ≤ 1 ulp with the certificate's own evaluator. **3 not reproduced** under the 800 MB cap: `chiR3`, `XR3`, `b32R` (§A.4). |
| A0, α-level `[check]` | Resolved. `chart4_shell.py` uses `AL = 2.5e-4`, and its boxes are all produced by members. |
| PF1–PF4 (flux) | **PASS** with re-chosen ConstsR literals. Six committed `Flux2/Consts.lean` literals are false in Lean shape (§B.2). |
| k0_le / k2_le (generic `NumFlux2`) | **Both FALSE**. Proposed per-trajectory statements in §C. |

## A. Gate A0 (chart block)

### A.1 Lean-atom generation (`tools/gen_chart.py`, `out/gen_chart.json`, `out/chart_exprs.json`, `out/chart_lean_E.txt`)
The atoms and derivative rules are exactly DESIGN1 §2.1:
- atoms σ, Y, rY, rH, k₀..k₅, u, b₀..b₅, iq = 1/Yc′;
- Y′ = al·rY − b₀rH, rY′ = −k₀rH, rH′ = k₀rY, iq′ = −iq²·Yp′;
- Fx = (al·rH + b₀rY)·iq, Top G = Y·iq·G′, E_k = Topᵏ Fx − pᵏ U(Yc).

The structure facts hold exactly **[sym]**:
- Topᵏ Fx is linear in b₂, b₃, b₄, except for a b₂² term at k = 4. There is no b₅, and no k₄ for k ≤ 3.
- The b_k coefficient is (Y iq)ᵏ(rY iq + N rH iq²), which equals al·iq²(Y iq)ᵏ on rY² + rH² = 1. DESIGN's "rY iq" leading term is not right as written; the extra term comes from iq depending on b₀.
- E_k = EA_k + Σ EB_ki b_i (+ EB₄₂₂ b₂²). χ_k (k ≤ 3) is affine in b₂, b₃, and B₀₂ = B₀₃ = B₁₂ = B₁₃ = B₂₃ = 0.

**Atomised stage form, verified exactly.** E_k = Σ_j c_kj(r, r′, r″, r‴)·Fx^(j) with r = Y·iq. The Fx-jets are Σ binom(j,i)·N^(i)·iq^(j−i), and the iq-jets come from Faà di Bruno in the atoms iq, P_j = Yp^(j).

| Object | Monomials per stage (k or j = 0..4) |
|---|---|
| Topᵏ Fx, raw | 3, 17, 113, 496, 1715 |
| EA_k | 3, 17, 109, 461, 1518 |
| EB: 22, 32, 33, 42, 43, 44; EB₄₂₂ | 4, 31, 4, 158, 31, 4; 4 |
| operator coefficients c_kj (in r-jets) | 1, 2, 4, 7 |
| r-jets (in atoms) | 1, 8, 43, 169 |
| N-jets / Yp-jets | 3, 5, 9, 15, 24 (each) |
| iq-jets (in iq, P) | 1, 2, 3, 5 |
| Fx-jets, unatomised | 3, 17, 70, 228, 642 |

### A.2 A4 size estimate
- **Generated part: about 350–600 lines.** That is 22 atomised objects (defs: about 130 lines; one `HasDerivAt` lemma each: about 210 lines), 4 Top-stage lemmas and 5 assembly identities. Each is closed by `ring` on objects of ≤ 169 monomials, and nothing is ever expanded.
- **Hand part: 600–900 lines**, as in DESIGN1.
- **A4 total: about 1.0–1.5k lines**, against DESIGN1's 600–900 hand + 1.5–3k generated.
- Risk drops from high to medium. The remaining risk is elaboration time of the k = 4 assembly if anyone expands it, so keep it atomised.

### A.3 Identification with the certificate
Topᵏ Fx − Dᵏb (Lean atoms) equals n1/chart4's χ_k = (Tᵏ−Dᵏ)b + TᵏΦ under the map
rY = cos d₀, rH = sin d₀, k_i = d_{i+1}, Y = σ + e₀, iq = 1/((1−d₁u)cos d₀ − b₀ sin d₀).
- Test: exact `Fraction` evaluation at 6 random rational points per k, with a Weierstrass parametrisation of d₀/2.
- Symbolic `cancel` of the difference is 0 for k ≤ 2.
- So E_k = Dᵏ(b − U(σ)) + χ_k + pᵏ(U(σ) − U(Y)), i.e. DESIGN's chiAdd/β split. The certified sups therefore apply to the Lean definitions.

### A.4 Literal replay (`tools/replay_chart.py`; `out/replay_chart{,_lean4,_members}.json`)
These are the n1_chart cells (898 ramp + 128 core) and the chart4_shell cells (49), in arb at 128 bits.

**n1 boxes** (raw verifier doubles: |w| ≤ max(far_w, S_ramp) = 7.475e-4, |w′| ≤ sI1 = 1.16056e-3, |w″| ≤ sI2 = 0.0154592, |α| ≤ 1.5e-4):
- Wherever the certificate's `lambdify` code compiles under the cap, the replay equals the pinned `n1_chart_fin13v4c.json` to ≤ 1 ulp, and every Lean literal holds. That covers `chiR0-2`, `XR0-2`, `b22R`, `b33R`, `db22R`, `epsR`, `eR`, `rhoR`, `chiC0`, `chiC1`, `eC`.
- **Not reproduced.** The A₃ and B₃₂ sources do not compile under `ulimit -v 800000` (MemoryError). My DAG evaluator does the same arb operations in a different association order and gives wider enclosures on these wide boxes. The Lean literals are 1 ulp above the certificate and have no room:

| Literal | Room under the DAG evaluator |
|---|---|
| `chiR3` | −3.06e-8 |
| `XR3` | −6.32e-8 |
| `b32R` | −4.78e-9 |

  This is **not a mathematical failure**: the pinned certificate is a valid enclosure, and the true sup is below it. But these three literals are tied to one evaluator and exceed the 1e-9 SA pads. **What is needed (pick one):**
  - (a) Rerun `n1_chart.py`'s evaluation without the 800 MB virtual cap. Its RSS is small, but `compile` needs address space; this needs Micah's OK. Then confirm bit-equality as in the manifest.
  - (b) Give ChartNum's k = 3 fields padded literals (×(1+1e-6)) and propagate them through SAlit. That needs a check against the 1e-9 pads, which would not hold as they stand.
- **lean4 boxes** (the committed 4-digit `SA.sI1 = 0.001161`, `M1ver/28`, |w| ≤ 7.476e-4): **every one of the 18 literals fails**. The worst rooms are about −4.6e-5 (`b32R`, `db22R`), and `chiR0` is at −1.9e-8. ⇒ **A5 `RampBox` must carry the raw verifier doubles** (final_alpha_points / rate_table: sI1 = 0.001160564936278624, sI2 = 0.015459208322197328, w = 7.475057733935293e-4), not the 4-digit SA literals.
- **members boxes** (what `B1cBox` gives: |w| ≤ 0.01 on the ramp, 0.5 on the core, |w′| ≤ 0.01 / 0.02): everything fails, by 30–40 % for β, ε, e, ρ and by −85 % for `eC`. ⇒ **The ramp/core RampBox cannot be fed by members alone.** It needs the derived verifier sups (`EI.derivedSups` under BS), i.e. it is usable only inside `improve`. This answers DESIGN1's A5 review point "boxes of RampBox are produced by members": **no, for ramp and core**.
- **Shell** (α ≤ 2.5e-4, |w| ≤ ½, |w′| ≤ S0V, |w″| ≤ S1V/54.75):
  - These boxes are all member-produced (`B1cBox.alpha`, `.w60`, `Be0`, `MemB2.s1` with y ≥ 54.75), and ramp shift e = 4.39e-10 < 2⁻¹⁹.
  - The 6-digit A5 shell literals (from the replay, outward) are Ā₀..₄ = 1.68492e-44, 2.25973e-42, 3.02299e-40, 4.07569e-38, **5.54553e-36**; B̄₂₂ = 3.54039e-40, B̄₃₂ = 9.61483e-38, B̄₃₃ = 2.58601e-38, B̄₄₂ = 2.18232e-35, B̄₄₃ = 8.83222e-36, B̄₄₄ = 1.77122e-36, B̄₄₂₂ = 1.39685e-36; e = 1.60368e-44; ρ = 2.22045e-16. Rooms are 4e-7 to 7e-6.
  - DESIGN1's quoted Ā₄ = 5.5456e-36 and max B̄₄ᵢ = 2.1824e-35 are confirmed.

## B. Gate PF (flux)

### B.1 Method (`tools/flux_gate.py`, `out/flux_gate*.json`, `tools/flux_cross.py`)
This is a line-by-line replay of `flux2_data.py` (X4) and `flux2_assemble.py` (X5), in arb at 200 bits. It is Lean-shaped as follows:
- every shell and coefficient input is rounded up to 6 significant digits;
- θ_i are the exact rationals from `flux2_data.json`;
- W57 is the committed literal;
- M̄_l is rounded up to an 8-digit literal, and every downstream use goes through it;
- C0₂ = 116.3593 and C1₂ = 0.2605999 are the Lean literals.

There are three K₀ variants, and replay values are monotone in them:

| Variant | Eh | C0₁ | C1₁ |
|---|---|---|---|
| **wide** (default) | certificate's 4N₂ref values, 6 digits up: 1.21153e-6, 1.04523e-4, 5.83419e-2 | 1.6635e-4 (BSMembers doc comment) | 7.6840e-8 (BSMembers doc comment) |
| cert6 | as wide | certificate value, 6 digits up | certificate value, 6 digits up |
| hairK | DESIGN1 §5.4 values | DESIGN1 §5.4 value | DESIGN1 §5.4 value |

`flux_cross.json` checks that the proposed literals dominate the replay of **all three** variants.

### B.2 Committed `Flux2/Consts.lean` against the Lean-shaped replay (wide)
- **Fail:** N0bar −9.5e-7, N1bar −1.7e-6, n3c −5.4e-5, n4c −8.0e-7, sig2c −5.3e-5, K0bar −4.3e-7, Dpt −5.8e-6, Xpt −2.2e-6.
  - For cert6, n3c and sig2c hold (+5.5e-7, +8.7e-7); the other six still fail.
  - The causes are 6-digit rounding of the inputs, the 116.3593 / 0.2605999 inputs, and, for K0bar/Dpt/Xpt, 6-digit coefficient literals.
- **Hold:** N2bar, n3s, n4s, sig2s.
- The committed set does satisfy `Flux2Arith` exactly (as `flux2Arith_hair`); the problem is only that its node literals are below the Lean-shaped replay.

### B.3 Proposed `flux2Consts_hairR` (all nodes ≥ replay of all three variants; `Flux2Arith` exact rational, every conjunct holds)

| Field | Literal | Node room (wide / cert6 / hairK) |
|---|---|---|
| N0bar | 1.9925e-11 | 4.1e-6 / 4.1e-6 / 4.6e-3 |
| N1bar | 3.25747e-12 | 1.4e-6 / 1.4e-6 / 4.9e-4 |
| N2bar | 1.46185e-12 (unchanged) | 3.6e-7 / 3.6e-7 / 1.3e-2 |
| n3c | 2.11725e-23 | 3.1e-6 / 5.7e-5 / 5.4e-4 |
| n3s | 3.76614e-25 (unchanged) | 1.0e-6 / 1.2e-6 / 3.4e-2 |
| n4c | 4.92681e-21 | 1.2e-6 / 1.6e-6 / 5.1e-6 (fixed point with the chosen sig2 inside L4) |
| n4s | 1.13419e-23 (unchanged) | 6.9e-6 |
| sig2c | 1.99466e-8 | 1.8e-6 / 5.6e-5 / 1.4e-2 |
| sig2s | 1.26324e-3 (unchanged) | 4.9e-6 |
| K0bar | 3.40982e-21 | 1.3e-6 / 1.3e-6 / 1.1e-5 |
| Dpt | 2.54225e-10 | 1.5e-6 |
| Xpt | 2.73029e-10 | 4.6e-7 |
| K2pt | 1.38999e-19 | Flux2Arith room 4.4e-6 |
| Cpp | 1.104965e-20 | 1.9e-7 |
| Spp | 4.395953e-23 (unchanged) | 2.2e-7 |
| Cp | 2.65192e-26 | 1.5e-6 |
| Sp | 1.05503e-28 (unchanged) | 1.2e-6 |
| s | 1.03907e-21 (unchanged) | `s ≤ F₀ − μK̄₀ − με_I K₂ᵖᵗ`: room 2.7e-6 |
| x3, d110, a3, W57, lam1, lam2 | 2.93117, 0.411424, 4.43318, 1.3403048e-18, 1, 1 (unchanged) | — |

- **`2Cp ≤ twoC` room: 3.02e-5.** The window inflation used is 8.3e-6 out of the 3.98e-5 budget (cert6: 2.2e-6), so 3.19e-5 is left. `Sp ≤ s` has room ×9.8e6.
- PF4: 1e-12·μ(FLUX0 + ε_I FLUX2) = 1.312192e-33 ≤ 1.32e-33, and Sp ≤ s − 1.32e-33. ✓
- The 8-digit M̄ literals for F3 are 0.017210551, 0.0028137016, 0.001262702.
- Note for F2: with 6-digit coefficient literals, K0bar/Dpt/Xpt need the raised values above. Alternatively keep 7-digit coefficient literals.

## C. k0_le / k2_le (`tools/k_decide.py`, `out/k_decide.json`)

`Flux2Standing` gives, on [57, 60], only |w′| ≤ 0.02, |w| ≤ ½, |α| ≤ 2.5e-4 and |a|, |b| ≤ 1e-6. It gives **no bound on w″** (box B-e) and **no bound on N_l, l ≤ 2**. The certificate uses both:
- s₁ = S1V/54.75 inside `K0nl_coef`, x₃ and `X2_pt_coef` (`flux2_coef.py:344-355`);
- N_l ≤ N̄_l inside K̄₀, 𝔇_pt and 𝔛_pt.

The test uses the flat model (k = m = p = 0, α = a = b = 0), with the Lean `K0OR`/`K2OR`/`orRest`/`commG`/`D2v` and graph_struct N_low (G110, G300). That N_low matches −Jκ_ss of a graph exactly **[sym]**. On the S1 arm, k ≤ 3.7e-44, so the model is exact to ~1e-40 relative.

- **k0_le generic: FALSE.**
  - After integration by parts, the g′⁴ coefficient of K0OR is exactly (1 − 5g²)Wζ²/(3(1+g²)⁴) > 0 **[sym]**. So with |w′| = |g| ≤ ε fixed and g′ → ∞ (oscillation), K0OR → +∞.
  - **[float]** g = 0.01·(1−(x−58.5)²)⁸·sin((x−57)/δ) gives K0OR = 0.78, 2.95, **11.6 × K̄₀** at δ = 0.1, 0.05, 0.025.
- **k2_le generic: FALSE (asymptotic).**
  - The cubic part of ζN_low′ times ζg⁗ has averaged leading coefficient (−19 + 30 − 10)/8 = **1/8** per ε⁴δ⁻⁸∫Wζ²φ⁴. Numerically, Nδ⁸ = 1.86e-21 against the predicted 2.03e-21 at δ = 0.025.
  - The fitted exponents are δ^−8.7 for that part against δ^−6.4 for the k2_le right side. Extrapolating, |K2OR| exceeds the right side for δ < 6e-4 (ε = 0.02).
  - A direct numerical violation is not shown: δ ≥ 0.025 gives ratio ≤ 0.19, and low-frequency quadratic g gives ratio ≤ 0.39.
- **Proposed correct statements.** These are one-time, pointwise (F5/F6), with the hypotheses the certificate actually uses:
```
structure FluxPtHyp (S) (D) (α a b : ℝ) (w : ℝ → ℝ) : Prop where
  box  : EIS.EIBox S α w
  ab   : |a| ≤ 1e-6 ∧ |b| ≤ 1e-6
  be   : ∀ x ∈ Icc xOR0 xOR1, |deriv w x| ≤ 0.0153 ∧ |iteratedDeriv 2 w x| ≤ 0.6 / 54.75   -- B-e on OR (Be0, MemB2.s1, y ≥ 54.75)
  nbar : U1P.NOR w 0 ≤ FC.N0bar ∧ U1P.NOR w 1 ≤ FC.N1bar ∧ U1P.NOR w 2 ≤ FC.N2bar        -- F:lem:data (a), from F3
  reg  : ContDiffOn ℝ 5 w (Icc xOR0 xOR1)
theorem k0_of_pt : FluxShellNum S D → FluxPtHyp S D α a b w → EIS.K0OR S D α a b w ≤ FC.K0bar
theorem k2_of_pt : FluxShellNum S D → FluxPtHyp S D α a b w →
  |EIS.K2OR S D α a b w| ≤ (FC.Dpt + (NOR w 4 + FC.a3 * NOR w 3)) * (FC.Xpt + (FC.x3 * NOR w 3 + FC.d110 * FC.N2bar * s2OR w))
```
  The `FluxTraj` fields `k0_le`/`k2_le` of DESIGN1 §4.1 then follow per trajectory: F3 supplies `nbar`, and `Be0`/`MemB2.s1` supply `be`. DESIGN1's per-trajectory `FluxTraj` is the right shape. The generic `NumFlux2.k0_le`/`k2_le` must never be assumed.

## D. Reproducibility
Pass 1 (`out/`) and pass 2 (scratchpad) were run from scratch with `tools/run_all.sh`. All 10 result JSONs and `chart_lean_E.txt` are **byte-identical**, excluding the `.timing.json` sidecars:

| File | sha256 (first 16 hex digits) |
|---|---|
| flux_gate | eac2214f9d619d90 |
| flux_gate_cert6 | f95c4f336e36bc52 |
| flux_gate_hairK | 4c5a8a879b1b6166 |
| gen_chart | 77980df24d4e89f5 |
| chart_exprs | 2ae2f88f8178cef4 |
| replay_chart | 64299916a8a5de9d |
| replay_chart_lean4 | 1ff8f2726cd1bb20 |
| replay_chart_members | 7da6571c86277b2f |
| k_decide | 094fe32f955c044c |

`flux_cross.json` differs only in the input paths (`out/` vs scratchpad); its content and input hashes are equal (checked).

Peak RSS ≤ 305 MB (gen_chart). Every process ran under `ulimit -v 800000` at nice 19. Pinned inputs were asserted against `manifest_v39`, and no pinned file was written.
