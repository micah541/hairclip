# SCOPE_CERTA: analysis content inside the certificate premises (HJWCert, F3Reg, C-1 in Cert4)

Dec 17, 2026. This is a read-only scoping pass at repo HEAD 1089a00. It responds to REVIEW_MAIN F-3 and F-4.
- No Lean was compiled, and no file outside this directory was edited.
- Line estimates assume the recent rates in this repo: about 1000–1400 lines per agent-hour for mechanical 1-D
  or algebraic Lean, and much lower for fidelity-critical work.
- Labels: **[N]** means genuinely certified numerics, so it stays a certificate. **[L]** means provable in Lean.
  **[A]** means the fact holds by construction or by a hand argument.

---

## 1. HJW.HJWCert (lean/CWFlow/Hairclip/HJW/Defs.lean:83-142)

### What the premise says
`HJWCellBound c` reads: for all `0 ≤ a ≤ aup` and every `x ≥ 0` with `lyap x ≤ hi`, `hPart a x ≤ max(r1,0)·hi`.
- `hPart = totS_H − (1−δ)(NEG − θ·NEGV)`, with δ = 1/5 and θ = 1/20.
- The certificate has two cells: `cellU` (the march) and `cellT` (the tail anchor, where `r1 < 0`).

The source is the verifier (`TAIL_LEMMA.tex` §2–§4, V1; `bb.py:1-11, 29-51`) together with `hjw_stage.py:83-108`.
What was actually certified:
1. **[N]** A B&B bound `sup (H − (1−δ)N)/s² ≤ r1` at **one shell**, `s² = Ly_hi`.
   - The shell is parametrised by angles over `(w,t,tI,u) ∈ [0,1]^4` and `q ∈ [0, q*]`.
   - Here `q` is the normalised radius of `(D4,V4)`.
   - `bb.qcut` trims `q` per box, using the radial lemma inside the box.
2. **[N]** The radial test `POS(q*) ≤ (1−δ)(1−θ)·q*²/2` at `q = q*`, for all shapes and all α in the cell (`find_qstar`).
   - `q*` is exported as `hjw_export.json` `optionU.qstar` and `tail.qstar`.
3. **[A], with the degree facts certified by tail_cert:**
   - *Below the shell* (`lyap < hi`): `TAIL_LEMMA` Lemma `s`, the x-scaling at fixed α. This needs `H(a, l·x) ≤ l²H(a,x)`
     for `l ≤ 1` and `NEG(l·x) = l²NEG(x)`. The degree claim is "tail_cert row s: lo(H) ≥ 2".
   - *Unbounded `D4, V4`*: `TAIL_LEMMA` Lemma `radial`. This needs `λ²H(x) ≤ H(x_λ)` for λ ≤ 1, where only
     `D4, V4` are scaled. The degree claim is "row radial: hi(H) ≤ 2".
   - *`lyap = 0` with `D4, V4 > 0`*: the stage handles this by a limit.

**Correction to paper/hairclip.tex:434.** The paper says HJWCert carries "a Sturm comparison". It does not.
- The Lean `HJWCert` contains only items 1–3 above.
- No Sturm comparison and no ψ′ monotonicity occur in `HJW/*` (grep finds no "Sturm" in `HJW/`).
- The only exact-Sturm check in the chain is LU_GK3 item (iii), the Ghat DAG inputs. That check feeds `NumUCanonOC`, not HJW.
- Fix the paper item to read "below-shell scaling, radial lemma, lyap = 0 boundary".

### Split: what Lean can prove
All three [A] items are statements about the **fixed Lean function** `totS_H` (Cells/TotS.lean:609).
- They are provable in Lean, with the same technique as the existing `totS_jointScaling` (TotS.lean:2218)
  and `TotSMono`.
- `NEG` is exactly diagonal: `neg0 = c_A A² + c_B B²`, `neg2 = D4²/2`, plus V-terms.
- Therefore `negTh(l·x) = l²·negTh(x)` holds exactly. Its `(D4,V4)` part is `(1−δ)[ε D4²/2 + (1−θ)μ ε_I V4²/2]`, with
  no cross terms, which is precisely what the radial lemma needs.

Proposed Lean (new files, for example `HJW/Split.lean` and `HJW/XScale.lean`):

```lean
/-- (D4,V4)-radius² in the metric of NEG. -/
def rad2 (x : VState) : ℝ := (epsQ:ℝ) * x.D4^2 + (muQ:ℝ) * (epsIQ:ℝ) * x.V4^2
def hH (a : ℝ) (x : VState) : ℝ :=
  let N := normsOfVState x; totS_H a N (supsV eiC N) (ssetSup e02C eiC N)

structure HJWCellQ extends HJWCell where Q : ℚ        -- radial cut, ≥ q*·√hi (outward)

/-- [N] B&B on the certified shell, radial cut applied (pure numerics). -/
def HJWBoxBound (c : HJWCellQ) : Prop :=
  ∀ a x, 0 ≤ a → a ≤ (c.aup:ℝ) → x.Nonneg → lyap x = c.hi → rad2 x ≤ (c.Q:ℝ)^2 →
    hPart a x ≤ max (c.r1:ℝ) 0 * c.hi
/-- [N] radial test at the cut (find_qstar). -/
def HJWRadialTest (c : HJWCellQ) : Prop :=
  ∀ a x, 0 ≤ a → a ≤ (c.aup:ℝ) → x.Nonneg → lyap x = c.hi → rad2 x = (c.Q:ℝ)^2 →
    hH a x ≤ (1 - deltaH) * (1 - thetaH) / 2 * (c.Q:ℝ)^2
structure HJWCertN : Prop where
  marchBox : HJWBoxBound cellUQ;  marchRad : HJWRadialTest cellUQ
  anchorBox : HJWBoxBound cellTQ; anchorRad : HJWRadialTest cellTQ

-- [L] lemmas
theorem totS_H_xsmul  : 0 ≤ l → l ≤ 1 → 0 ≤ a → x.Nonneg → hH a (x.smul l) ≤ l^2 * hH a x
theorem totS_H_radial : 0 < λ → λ ≤ 1 → 0 ≤ a → x.Nonneg → λ^2 * hH a x ≤ hH a (x.radSmul λ)
theorem hPart_xsmul   : … hPart a (x.smul l) ≤ l^2 * hPart a x          -- negTh exact l²
theorem hPart_radial  : HJWRadialTest c → lyap x = hi → Q² ≤ rad2 x → hPart a x ≤ hPart a (x.radSmul (Q/√rad2 x))
theorem hPart_lyap0   : lyap x = 0 → (∀ ε>0 small, hPart a (x+ε e_A) ≤ M) → hPart a x ≤ M
      -- via H monotone in x (R0p_mono/R2p_mono/I0_mono/I2_mono exist) + polynomial continuity of negTh
theorem hjwCellBound_of (c) : HJWBoxBound c → HJWRadialTest c → HJWCellBound c.toHJWCell
theorem hjwCert_of_N : HJWCertN → HJWCert
```

How the proof assembles:
- Take `0 < lyap x ≤ hi`. Set `l = √(lyap/hi)` and `y = x/l`, so `y` lies on the shell.
- If `rad2 y > Q²`, apply radial descent; then apply the box bound.
- Then `hPart(a,x) ≤ l²·hPart(a,y) ≤ l²·M ≤ M`. This uses `M = max(r1,0)·hi ≥ 0` and `l ≤ 1`, in either sign case.
- `lyap = 0` follows by the ε-perturbation.
- The consumer change is small: Cert2's `hHJW : HJWCert` becomes `HJWCertN`, and `certs_of_123` calls `hjwCert_of_N`.
  Main/Statement.lean is committed, so this needs a new-file version or Micah's OK.

| unit | lines | risk | deps |
|---|---|---|---|
| `totS_H_xsmul` (x-only analogue of the ~1.3k-line joint smul section; every α-factor fixed, so it is simpler) | 500–1100 | low–med | TotS smul lemmas, supsV/ssetSup homogeneity (exist) |
| `totS_H_radial` (term by term `λ²t(x) ≤ t(x_λ)`; sqrt factors `√(B(λD4+c1B)) ≥ λ√…`; sups monotone) | 500–1000 | med (depends on every H term having radial degree ≤ 2 in the **Lean** expression; tail_cert says so for the python) | TotSMono |
| assembly (`hPart_*`, `hjwCellBound_of`, `hjwCert_of_N`, Q literals) | 300–600 | low | above |
| **total** | **1.3–2.7k** | | 10–25 agent-h |

**Python (needs Micah's OK; new directory):**
- A small addendum stage. It exports `Q = q*·√hi`, outward, for both cells and certifies `HJWRadialTest` at exactly that `Q`.
- **Recommended: rerun both B&B cells with `qcut` disabled.** Then `HJWBoxBound` is certified on the full `[0,Q]` range,
  and the evaluator no longer uses the radial lemma inside boxes.
  - Today the B&B trims `q` per box with that same lemma. The trimmed claim is true, but its certification uses the
    lemma that Lean would now prove.
  - Gate: `r1U` must not move past its literal, and `r1T` must stay `< 0`. The rooms are ×1.31 on the constants; `r1T` is −2.68e-3 [cert], with no estimate yet of the movement.
  - Cost: minutes (3194 leaves today).
- Also pin `tail_cert.py`, its log, and the stage log, as R_A F-2 noted.

**After the split:** HJWCert = [N] two B&B numbers plus two radial tests, all about fixed Lean functions, all CellsCert-style.
The analytic part is [L].

---

## 2. ModM.F3Reg (ModM/NlPairF3.lean:27; Cert1.hF3R)

### What it is
`F3Reg D Bf` has four fields:
- `f3` is even on (−1,1);
- `f3` is C³ on (−1,61);
- `f3` is C⁴ off the finite set `Bf`;
- `f3⁗` is bounded on [0,60] off `Bf`.

None of this is numerics; all of it is **[A] by construction**.

### Can it be discharged from concrete definitions already in Lean? **No, not as things stand.**
- `D : SlowData6` and `S : Shrinker` are **abstract witnesses** in `hairclip_blowup` (∀ S D Bf, Cert1..4 → …).
- `SlowData.f3` is a bare field (DefsEnergy.lean:71). Lean has no definition of `F`, `η₁`, `η₃`, `a` or `b`.
- The only pieces present are the cutoff `χ = smooth7((32−σ)/3)` (DefsCutoff.lean:135, a septic smoothstep, C³ at
  its ends) and the shrinker fields.

The text definition is `f3 = χF − aη₁ − bη₃`, from step3_proof_v32.tex:124 and lyap_copy.py:87-89, 200-203.
- `F` is the CAPD-integrated solution of a **linear ODE along S1**, the "approximate adjoint eigenfunction" for λ̃
  (hulls of `ws_j = w^{(j)}/ρ` in `outA5.txt`).
- `η₁ = LB·s·ζ(s)` and `η₃ = LB³s³ζ/6`, where `ζ = (1−s²)⁴` and `s = X/(c·LB)`. They are polynomial, C³ at the end.
- `a` and `b` cancel `F′(0)` and `F‴(0)`.
- `f3` is taken as the even extension.

### Route to a real discharge (the witness becomes partly concrete)

```lean
def eta1 eta3 : ℝ → ℝ := …                        -- explicit piecewise polynomials (exact LB, c)
def f3Half (S) (F : ℝ → ℝ) (a b : ℝ) (x : ℝ) := S.chi x * F x - a * eta1 x - b * eta3 x
def evenExt (g : ℝ → ℝ) (x : ℝ) := g |x|
def abOf (F) : ℝ × ℝ := …                         -- exact solution of the 2×2 cancellation system at 0
def f3Of (S) (F) := evenExt (f3Half S F (abOf F).1 (abOf F).2)
def BfOf (S) : Finset ℝ := {±(cLB), ±(29 - S.sigmaTip), ±(32 - S.sigmaTip)}   -- bump end, χ32 ends
theorem f3Reg_of (hF : ContDiffOn ℝ ⊤ F (Ioo (-δ) 62)) : F3Reg {D with f3 := f3Of S F} (BfOf S)
-- Cert1 field hF3R is replaced by:   hF3def : ∃ F, ContDiffOn ℝ ⊤ F (Ioo (-δ) 62) ∧ D.f3 = f3Of S F
```

Option F-b goes one step further. It replaces `ContDiffOn F` by an ODE premise `IsAdjODE S D.lamt F` (the exact ODE of gen_hs3,
coefficients from `S`) and proves smoothness by linear-ODE bootstrap.

Why this is honest: `hF3def` is a definitional premise. It says only that the witness `D` uses the constructed `f3`, which is what
the certificates' numbers were computed for. It also gives `SlowData6.f3_cont` for free, because `f3 = 0` beyond the supports of χ, η₁ and η₃.

| unit | lines | risk | deps |
|---|---|---|---|
| bumps η₁, η₃: C³ at the end, C^∞ inside, bounded 4th derivative | 150–300 | low | — |
| χ32 regularity (C³ globally, C^∞ off its 2 ends); reuse LemmaO/Smoothstep patterns | 100–250 | low | DefsCutoff |
| even extension: C³ at 0 from `g′(0)=g‴(0)=0`, C⁴ at 0 (k=4 is even); Mathlib iteratedDeriv bookkeeping | 200–400 | **med** | — |
| `abOf` exact cancellation; `f3Reg_of` assembly; `f3_cont` | 150–300 | low | above |
| **F-a total** | **0.6–1.2k** | | 6–12 agent-h |
| F-b: linear ODE (global existence on compact interval + C^∞ bootstrap) + exact ODE statement | +600–1200 | **med–high (fidelity: the ODE must match gen_hs3/CAPD exactly)** | Mathlib ODE/Gronwall |

Fidelity checks owed before any of this:
1. The certified numbers that use `f3` (NumNl0, NumMod, NumModFF, E0 rows) treat `f3` on x ≥ 0 with the even
   convention, and with the same exact `a`, `b`. The certs enclose `|a| ≤ 9.1e-8` and `|b| ≤ 2.6e-7` as balls around
   the exact cancelling values, so this is consistent if `abOf` is defined by the same linear system.
2. Confirm the exact `c·LB` (sympy `limit_denominator(10)` at lyap_copy.py:88) and the χ32 end points that go into `Bf`.

**Related finding (not flagged by R_MAIN).** `SlowData` itself carries unproved construction facts as **structure fields**:
`psi3_contDiff`, `h2_contDiff`, `psi3_even`, `h2_even`, the SlowData5 `psi3_piece`/`h2_piece`, and SlowData6 `f3_cont`.
- These have the same [A] status as F3Reg, but they are hidden in the type, not in a Cert.
- The paper's trust table should list them.
- Discharging them means defining ψ̂₃ and ĥ₂ concretely from c4fun Chebyshev pieces. C⁴ matching at the breaks in exact
  arithmetic is doubtful, because the coefficients are floats. This is not recommended now.

**Recommendation:** do F-a now. It converts the regularity into proofs, and leaves a definitional premise plus "F is smooth" (or the ODE, under F-b).
- The cheapest honest alternative costs 0 lines: keep F3Reg and label it [A], together with the SlowData fields, in the trust table.

---

## 3. C-1 identification inside Cert4 (HairclipMain.lean:42-49)

### What Cert4.handoff actually contains
`∀ maximal Lean CDF flow Φ from F0 b2, Step4HandOff S D Tstar Φ`. Concretely, H1–H5, (H2f), (GS), λ₁ ≤ 6.75e-5 and HandOffFar
are asserted **about the Lean flow**. This bundles four layers:

| layer | content | status |
|---|---|---|
| V1 | P1 Galerkin-limit lemma: a validated Galerkin truncation-error argument gives a solution `u ∈ C⁰H⁵ ∩ C¹L²` of the gauge PDE (C1:eq:P1) on each sub-interval, inside enclosures | [N] numbers + [hand] functional-analytic proof (step4_proof App.) |
| V2 | Theorem P2 Steps 2–6: energy estimates for the normal graph `e` over the numerical base, boxes 𝔹∪𝔹′; then t9 hand-off transfers to step-3 variables (H1–H5 …) | [N] + [D] analytic steps (LEMMA_F.md, T7_REPORT) |
| C-1a | gauge lemma: the Lean flow in normalised-arclength/tangent-angle gauge solves (C1:eq:P1) and the slaved ODEs (C1_identification_v44 Lemma gauge, sympy Y1–Y7) | [hand]+[sym], Lean-provable |
| C-1b | uniqueness in 𝒞 (Gronwall, L²) and Prop. P1 (continuation via the Lean blow-up criterion T1) | [hand], Lean-provable |
| C-1c | (P2-a): the a-priori form of P2 (IFT, open/closed continuation, Arzelà–Ascoli at τ_e), and exclusion of alternative (ii) by T1 | [hand], Lean-provable but heavy |

### Full Lean proof: what it would require
- **C-1a, gauge: 2.5–5k lines.**
  - Arclength reparametrisation; tangent-angle lift; the sine class and oddness from `cdf_symmetric`.
  - The drift formula with nonlocal integrals, and the slaved equations. Parseval can be avoided by stating `(ln L)′ = −(1/2π)∫w²`.
  - Reuse: CWFlow/Curve (Lift, Arclength, `flowVel_eq_neg_kss`).
- **C-1b: 1.5–3k lines.**
  - Uniqueness via the periodic IBP energy identity plus Mathlib Gronwall.
  - Stating the P1 class pointwise avoids Sobolev spaces: `u` continuous into C⁴_per, C¹ in σ pointwise. This needs V1 to be
    exported in that classical form, which H⁵ ⊂ C⁴ makes true.
  - Prop. P1, the case analysis with T1: 0.4–0.8k.
- **C-1c: 4–8k lines.** This is a normal graph over a *numerical* base, which in Lean is an abstract base with certified jet properties.
  - The base is closed, so there is no endpoint; it uses the IFT for the constraints.
  - Closedness without Arzelà–Ascoli (GS-4 style, as in WP-19 `Bmod_closed`), the open step, and the dichotomy versus T1.
  - Reuse: WP-15/15b chart_family, the foot-point IFT and Bmod_closed.
- **V1 and V2 themselves:** 30–70k lines. This means formalising the Galerkin-limit fixed point with tail estimates, P2's energy
  estimates, and the t9 transfers. **Not recommended.** They are the standard "validated integration" content of a
  computer-assisted PDE proof.
- **C-1 alone: about 8–16k lines, 40–100 agent-h, risk medium–high.** C-1c has the highest risk.

### A cheaper honest reformulation (recommended)
Split `Cert4.handoff` into explicit Lean statements at the gauge level:

```lean
/-- classical P1 class (pointwise, sine class): u : ℝ → ℝ → ℝ, odd, 2π-periodic, C⁴ in α, C¹ in σ,
    solves (C1:eq:P1) pointwise; slaved L, t, X0. -/
def P1Sol (u : ℝ → ℝ → ℝ) (L t X0 : ℝ → ℝ) (S : ℝ) : Prop := …
/-- V1 [N + hand]: validated P1, in a-priori form (includes uniqueness). -/
def Cert4_P1 : Prop := ∀ u L t X0 S, P1Sol u L t X0 S → u 0 = th0 → S ≤ σ96 → P1Encl u L t X0 S
/-- V2 [N + D]: P2 + t9 transfers, a-priori form for smooth symmetric CDF flows starting at the P1 curve. -/
def Cert4_P2 : Prop := ∀ T' γ, SmoothSymCDF γ t96 T' → γ t96 = P1Curve σ96 →
    (P2aConclusion γ T') ∧ (P2aAltI γ T' → Step4HandOff' S D γ)
structure Cert4' where signs : ClosureSigns; p1 : Cert4_P1; p2 : Cert4_P2
-- [L] glue:  gauge_of_maximal (C-1a), p1_identification (C-1b, uses Cert4_P1 + T1),
--            altI_of_maximal (P2 dichotomy vs T1: boxes ⇒ bounded ∫k² ⇒ alternative (ii) impossible)
theorem cert4_of_cert4' : Cert4' S D → Cert4_Step4Handoff S D
```

The value of this split is that the trust boundary becomes exactly "validated integration in step 4's own gauges", and every
link to the Lean flow is a Lean theorem.

Staged cost:
1. **Statements only:** 0.4–0.9k lines, 3–6 agent-h. Glue proofs are left as named `C1Ident` hypotheses. This alone fixes the wording of F-3 at the level of the theorem statement.
2. **Prove C-1b + Prop P1 + `altI_of_maximal`:** 1.5–3k lines.
3. **Prove C-1a:** 2.5–5k lines.
4. **Optional: C-1c.** If Cert4_P2 is stated a priori for any smooth symmetric CDF flow, as above, C-1c's content moves into V2
   (where step-4's [D] text already carries it). Lean then needs only the dichotomy exclusion. This saves the 4–8k lines.

Risk notes:
- The split of V2 should be checked against the t9/H-stage transfers. Today `Step4HandOff` packs H1–H5 in step-3 variables;
  a statement review is needed before step 2.
- Option 0 is already partly done: label Cert4 "[V+D+hand C-1]" in its docstring and in paper §6.1 (paper:47 already says it). It costs 0 lines.

---

## 4. Recommended order
1. **HJWCert split** (§1): Lean 1.3–2.7k lines, plus the small python addendum with `qcut` off and the Q export (ask Micah).
   This has the best value per hour, because it removes an unbounded-state analytic claim from a "numerics" premise and leaves a pure B&B certificate.
2. **F3Reg F-a** (§2): 0.6–1.2k lines. Also add the SlowData construction fields to the paper's trust table, and fix paper:434 (no Sturm comparison).
3. **Cert4 statement split** (§3, step 1): 0.4–0.9k lines. Have it reviewed before any proof.
4. C-1b + Prop P1 + dichotomy (1.5–3k lines), then C-1a (2.5–5k lines).
5. Optional: F3Reg F-b (the ODE route) and C-1c.

**Not recommended:** formalising V1 and V2 (30–70k lines), or making ψ̂₃ and ĥ₂ concrete.
