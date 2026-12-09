# DESIGN_A5 — review of TipRay A1–A4, exact statements for A5 (`ChartNum`) and the A6 glue

2026-12-08 (Fable). Read-only on the repo (`/mnt/c/Users/micahw/hairclip`, HEAD fa9efc4 + untracked `TipRay/`); no Lean
compiled, no repo file edited. Python in `R_A5/tools/`, outputs in `R_A5/out/` (nice 19, RSS watchdog 800 MB, no
`ulimit -v`; peak 83 MB).
Tags: **[read]** I read the Lean/Python text; **[sym]** exact sympy; **[cert]** arb 128 bit outward / exact `Fraction`;
**[float]** diagnostic only; **[est]** estimate. Paths relative to `lean/CWFlow/Hairclip/` unless rooted.
Inputs read: `DESIGN1.md` §0, §2; `GATES_REPORT.md`; `GATES2_REPORT.md`; `W1A_REPORT.md`; the seven `TipRay/*.lean`
files in full; `n1_chart.py`, `chart4_shell.py` (pinned v39); `SA/Hyp.lean`, `SAD1/{ConvStatement2,ChartTrue,TheoremT,HypT}.lean`,
`SA/Consts.lean`, `EIS/{DerivedSups,Hyp}.lean`, `Glue/{TipRayCompare,TipBoxLam,GS2Boot}.lean`, `BSMembers.lean`;
verifier `closure.py`, `rhs_iv.py`; step-4 `f12_sliver.json` (v38).

## 0. Summary

**Verdicts (task 1).** All seven files: statements faithful, non-vacuous, usable. No statement is false.
None needs an edit; A5/A6 need five small *additions* in new files (§1.8).

| File | Verdict |
|---|---|
| `Transport.lean` (A3) | **OK.** One limit: `sDer_comp_eq` asks `G ∈ C^∞`; the β-terms of `ChartIdC` have `G = w′(·+c) ∈ C³` only → finite-jet companion needed (unit U3). |
| `Gen.lean` (A1) | **OK.** `tip_ray_first_ramp` holds on all of `x ∈ [15, 60]` → the sharp block needs **no `ArmCoreS`**. |
| `Crude.lean` (A2) | **OK.** Exactly DESIGN1's `be0_of_s0`. |
| `CE.lean` | **OK.** |
| `Jets.lean` (A4) | **OK.** Atomised `ECE k` is the right object. Missing for A5: a valuation-level `Ek`, the split in `b₂,b₃,b₄`, a congruence in the low atoms. |
| `JetsShrinker.lean` | **OK.** `chartSysOf.Y` is exactly `W.Y` of the consumers. |
| `JetsSimp.lean` | **OK.** Sufficient to prove the split and the congruence stage by stage. |

**Decisions (task 2).**

| # | Decision |
|---|---|
| E1 | **EA/EB split: yes, in evaluation-difference form.** `EA k v := Ek k (v with b₂=b₃=b₄=0)`, `EB_i` and the `b₂²` coefficient by differences of `Ek` at `0, ±1`. No 461/1518-monomial `EA` polynomial is generated. Only `EB₂₂ = r²·c_B` gets a closed form (needed for `Dβ₂₂`). Reason: `ChartNum` must not quantify over `u‴, u⁗` (no bound exists), so affineness must be a Lean theorem, not part of the certificate premise. |
| E2 | **`ChartNum S D` = DESIGN1's shape (option I):** a premise about `S`, `D` only, quantifying over reals `σ, α, w₀, w₁, w₂`; the shrinker atoms are the true functions of `S`. The certificate's cell boxes for the atoms stay inside the certificate. |
| E3 | **`RampBox` = the three raw verifier doubles, uniformly on the whole ramp range, including the `x`-sliver `[16.249, 16.25)`.** No `sI2′` case. The sliver is paid from the room of the far sups (§4.3). With `sI2′` in the box, four committed literals would fail by ≤ 1.4e-15 (§5, F-3). |
| E4 | **`CoreBox` is two-zone:** `σ ≤ 32` raw verifier doubles; `σ > 32` the member boxes `½, 0.02, 0.6/32`. `n1_chart.py` used the raw doubles on all of `[28, 60]`, which the verifier does not certify for `x > 34.25` (§5, F-2). The two-zone replay keeps `chiC0, chiC1, eC` bit for bit **[cert]**. |
| E5 | **One identity theorem for ramp and core** (`x = σ + c ∈ (15, 60)`, guard `14 < Y` from `ChartIdC`), true-reading shift only in `ChartNum`. DESIGN1's `hC : ArmCoreS`, `hcs`, `hσ ∈ [13.9, 58]` are dropped. |
| E6 | **Master identity in `x`-derivative form for `k ≤ 4`** (`chart_master`); `ChartIdC` (D-form, `k ≤ 3`) and the shell statement are corollaries. |
| E7 | The level-2 identity on the ramp is a corollary of the matched-point identity; differentiability of the slope is a **conclusion**, not a premise (unlike `tip_ray_second`'s `hf`). |

**Python checks (task 2): all pass.** Split identities and the `Dβ₂₂` form **[sym]**; all 18 ramp/core literals against the
pinned certificate, `RampBox` decimals against the certificate boxes, two-zone core replay, 15 shell literals **[cert]**;
feed feasibility at the Lean `peak` literal **[cert, unpinned]** (§6).

**Blocking items.** None for writing A5 and A6. Three items block *using* them, in this order:
1. **RB (new unit, not in DESIGN1):** no Lean producer of `RampBox` exists. `tipBox_of_Lam` gives `|w′| ≤ 1.44e-3`;
   the box needs `1.160564936e-3`. It needs the *joint* sup over shapes on the `Λ`-ellipse (the verifier's `farsup`),
   plus the sliver step. Feasible: room 1.6e-4 at `peak = 5.3085e-8` **[cert, unpinned]** (§4.3).
2. **Certificate records:** the core box error (F-2) and the shell 6-digit literals need a small pinned addendum
   stage; `ChartNum` joins the open-certificate list. Needs Micah's OK (new certified stage, new directory).
3. **Do not feed the sliver with `sI2′`** (F-3).

---

## 1. Review of A1–A4

### 1.1 `TipRay/Transport.lean` (A3, 317 lines) — OK
- `Top`, `Ttop`, `ratio`, `eps`, `Top_eq_Ttop` (rfl), `ratio_eq_eps`: as DESIGN1 **[read]**.
- `sDer_comp_eq`: DESIGN1's statement verbatim. The proof uses `C^{k+1}` on a neighbourhood only (`exists_nbhd_comp`),
  and inside it only `(Top Y)^[j] G ∈ C¹` for `j < k`.
- `Ttop_iter_two/three/four`: coefficients `(1, 1)`, `(1, 3, 1+1)`, `(1, 6, 4+7, 1+4+1)` checked against the
  operator expansion **[read]**; they are what `ECE` uses.
- **Limit U-a.** `hG : ContDiffAt ℝ ∞ G σ`. For `ChartIdC`'s terms `sDer 2,3 (fun σ' => deriv w (σ' + c))` the
  function is `ū′ − P` with `P = αψ̂₃′ + α²ĥ₂′ ∈ C³` (`SlowData` is `C⁴`). `sDer_comp_eq` does not apply. Fix: unit U3
  (`sDer_of_jets`), no change to this file.
- **Note U-b.** `TipRay.Top` shadows Mathlib's class `_root_.Top` inside the namespace. Write `TipRay.Top` in files
  that `open Topology` and use `⊤`.
- `eps` is not used downstream; `ChartNum` states `|Y/(σ·Y′) − 1|` directly (same expression as `RampChartC`).

### 1.2 `TipRay/Gen.lean` (A1, 236 lines) — OK
- `tip_ray_first_gen`: DESIGN1's statement verbatim.
- `tip_ray_first_ramp`: for `x ∈ [15, 60]` with `14 < rayY(Ψ(x, u x))`: the point is in `[14, 700]` and the level-1
  identity holds with `slopeOf Ymax h`. Premises: `Num.TipS`, `ArmRampS`, the non-strict (GS) bounds
  (`|k u| ≤ ½`, `|u′| ≤ 1`) — exactly what `MemGS` gives. Monotonicity argument checked: `Y′ ≥ ½·0.99 − 0.1`, link
  abscissa has `Y = 14`, so `x < x₀` contradicts `14 < Y(x)` **[read]**.
- **Consequence for A6:** this one lemma covers the ramp *and* the core (`x` up to 60). `ArmCoreS` is needed only by
  the crude block. It is stated with `derivWithin u (Icc (-XS) XS) x`; at interior `x` this is `deriv ū x` for a smooth
  representative (10 lines in A6).

### 1.3 `TipRay/Crude.lean` (A2, 150 lines) — OK
- `trc_level1_core`, `Uprof_lip_b1c`, `be0_of_s0`: DESIGN1's statements verbatim; the premises `hf0`, `hs0` are
  `MemB2.f0`, `MemB2.s0` (Lean reading `dProf`, `yShift`), consistent with `ArmCoreS`'s `|rayY(Γ x) − (x − yShift)| ≤ 1e-3`.
- Arithmetic nodes re-read: `7.73e-6/0.98 ≤ 1e-5`; `6.7e-4·1.1e-3 ≤ 1e-6`. Non-vacuous.

### 1.4 `TipRay/CE.lean` (77 lines) — OK
Integer-coefficient polynomial expressions, `eval`, total derivative `d R`, `hasDerivAt_eval`. Correct by structural
induction. No division: `iq` is an atom, which is the right choice.

### 1.5 `TipRay/Jets.lean` (A4, 466 lines) — OK
- `ChartSys O`: the atom rules are DESIGN1 §2.1 exactly (`Y′ = (1−k₀u)rY − b₀rH`, `rY′ = −k₀rH`, `rH′ = k₀rY`,
  `u′ = b₀`, jets). `ECE 0..4` match `Ttop_iter_*`.
- `top_iter_Fx`, `D_iter_b`, `chart_id`, `top_iter_U`, `top_iter_eq_E`: read; each is the stated identity.
  `Dat` = Stirling numbers `(1), (1,1), (1,3,1), (1,7,6,1)` ✓.
- **Faithful to the certificate:** `ECE k` evaluates `Topᵏ Fx` (Lean theorem), and gate A0 §A.3 identified
  `Topᵏ Fx − Dᵏb` with `n1_chart`'s `χ_k − pᵏ(U(σ) − U(Y))` exactly. Re-checked here for the two derived objects A5
  adds (`B₂₂`, `Dβ₂₂`), §6 S5 **[sym]**.
- Things A5/A6 must know:
  - **J-a.** `Dat` is declared inside `namespace ChartSys`: its name is `TipRay.ChartSys.Dat` (it has no `C` argument).
  - **J-b.** `menv` exists only along a `ChartSys` (functions of `σ`). `ChartNum` quantifies over free reals, so it
    needs a valuation-level `menvOf : (BA → ℝ) → MA → ℝ` and `Ek` (unit U1). `C.menv σ = menvOf (C.env σ)` is
    `funext; cases; simp [PJ0_eval]`.
  - **J-c.** `top_iter_eq_E` needs `Y > 0` on `O`. On the ramp range `Y > 0` is not available without a box, so use
    two open sets: `O₁ = {σ | σ + cs ∈ (15, 60)}` for derivative facts, `O₂ = O₁ ∩ {14 < Y}` for the `sDer` identity
    (`ChartIdC` carries the guard `14 < W.Y σ`). `chartSysOf` builds both (same fields).
  - **J-d.** No `ContDiffAt ℝ ∞` export for `C.Y`, `C.Fx` (asked by `sDer_comp_eq`). For `chartSysOf` both are explicit
    compositions of smooth functions; ~25 lines in U4.

### 1.6 `TipRay/JetsShrinker.lean` (92 lines) — OK
`chartSysOf S cs hub hO` with `Y σ = rayY(Ψ(σ+cs, ū(σ+cs)))`, `k i = iteratedDeriv i S.k`, `b i = iteratedDeriv (i+1) ū`.
The signs come from the compiled `trc_rayY_knu`. `hO` is the *non-vanishing* premise, not openness (name only).
`chartSysOf_Fx` gives DESIGN1's `Fx`.

### 1.7 `TipRay/JetsSimp.lean` (110 lines, generated) — OK
`NJ_eval_i`, `PJ_eval_i` (`i ≤ 4`), `IQ`, `FXJ_eval_j`, `RJ_eval_j` (`j ≤ 4`). The `b`-dependence read off the
file: `N₂ ∋ rY·b₂`, `P₂ ∋ −rH·b₂`, `N₃ ∋ −4k₀rH·b₂ + rY·b₃`, `P₃ ∋ −4k₀rY·b₂ − rH·b₃`,
`N₄ ∋ (−10k₀²rY − 10k₁rH)b₂ − 5k₀rH·b₃ + rY·b₄`, `P₄ ∋ (10k₀²rH − 10k₁rY)b₂ − 5k₀rY·b₃ − rH·b₄` — these are the
inputs of the staged split (§2.2).

### 1.8 Additions A5/A6 need (new files, none in A1–A4)
1. `menvOf`, `Ek`, `Ek_congr` (dependence on atoms of index ≤ 4 only) — U1.
2. The split `Ek_split`, zeros, `EB₂₂ = r²c_B`, `HasDerivAt` of `σ ↦ EB₂₂(env σ)` — U1.
3. `sDer_of_jets` (finite regularity), `Top_id` — U3.
4. Smoothness of `chartSysOf.Y`, `.Fx`; `deriv ū = derivWithin u` at interior points — U4.
5. `idSys : ChartSys univ` (`Y = id`, `rY = 1`, everything else `0`): gives `(Top id)ᵏ U(α,·) = pᵏU` from the compiled
   `top_iter_U` with no new calculus — U3.

---

## 2. A5: exact Lean statements

Namespace `CWFlow.Hairclip.TipRay`; `open CWFlow.Hairclip.Step3 CE`; `autoImplicit false`.

### 2.1 Unit U1 — `TipRay/Split.lean` (imports `TipRay.JetsSimp`)

```lean
/-- Mid valuation of a base valuation (`iq = 1/Yp`). -/
def menvOf (v : BA → ℝ) : MA → ℝ
  | .Y => v .Y
  | .iq => 1 / (PJ 0).eval v
  | .N i => (NJ i).eval v
  | .P i => (PJ i).eval v

theorem ChartSys.menv_eq_menvOf {O : Set ℝ} (C : ChartSys O) (σ : ℝ) : C.menv σ = menvOf (C.env σ)

/-- `Topᵏ Fx` as a function of the base jet (`k ≤ 4`). -/
def Ek (k : ℕ) (v : BA → ℝ) : ℝ := (ECE k).eval (menvOf v)

theorem ChartSys.top_iter_Fx_Ek {O : Set ℝ} (C : ChartSys O) (hO : IsOpen O) {σ : ℝ} (hσ : σ ∈ O) {k : ℕ}
    (hk : k ≤ 4) : (Top C.Y)^[k] C.Fx σ = Ek k (C.env σ)

/-- `Ek k` reads only the atoms `Y, rY, rH, u, k_i, b_i` with `i ≤ 4`. -/
theorem Ek_congr {k : ℕ} (hk : k ≤ 4) {v v' : BA → ℝ} (hY : v .Y = v' .Y) (hrY : v .rY = v' .rY)
    (hrH : v .rH = v' .rH) (hu : v .u = v' .u) (hkk : ∀ i ≤ 4, v (.k i) = v' (.k i))
    (hb : ∀ i ≤ 4, v (.b i) = v' (.b i)) : Ek k v = Ek k v'

/-- Replace the high jets `b₂, b₃, b₄`. -/
def setB (v : BA → ℝ) (t2 t3 t4 : ℝ) : BA → ℝ
  | .b 2 => t2
  | .b 3 => t3
  | .b 4 => t4
  | a => v a

theorem setB_self (v : BA → ℝ) : setB v (v (.b 2)) (v (.b 3)) (v (.b 4)) = v

def EA (k : ℕ) (v : BA → ℝ) : ℝ := Ek k (setB v 0 0 0)
def EB2 (k : ℕ) (v : BA → ℝ) : ℝ := (Ek k (setB v 1 0 0) - Ek k (setB v (-1) 0 0)) / 2
def EB3 (k : ℕ) (v : BA → ℝ) : ℝ := Ek k (setB v 0 1 0) - EA k v
def EB4 (k : ℕ) (v : BA → ℝ) : ℝ := Ek k (setB v 0 0 1) - EA k v
def EQ (k : ℕ) (v : BA → ℝ) : ℝ := (Ek k (setB v 1 0 0) + Ek k (setB v (-1) 0 0)) / 2 - EA k v

/-- **Shape of `Topᵏ Fx` in the high jets** (C:lem:id(e), F:lem:chart4). -/
theorem Ek_setB {k : ℕ} (hk : k ≤ 4) (v : BA → ℝ) (t2 t3 t4 : ℝ) :
    Ek k (setB v t2 t3 t4) = EA k v + EB2 k v * t2 + EB3 k v * t3 + EB4 k v * t4 + EQ k v * t2 ^ 2

theorem Ek_split {k : ℕ} (hk : k ≤ 4) (v : BA → ℝ) :
    Ek k v = EA k v + EB2 k v * v (.b 2) + EB3 k v * v (.b 3) + EB4 k v * v (.b 4) + EQ k v * v (.b 2) ^ 2

theorem EB2_eq_zero {k : ℕ} (hk : k ≤ 1) (v : BA → ℝ) : EB2 k v = 0
theorem EB3_eq_zero {k : ℕ} (hk : k ≤ 2) (v : BA → ℝ) : EB3 k v = 0
theorem EB4_eq_zero {k : ℕ} (hk : k ≤ 3) (v : BA → ℝ) : EB4 k v = 0
theorem EQ_eq_zero {k : ℕ} (hk : k ≤ 3) (v : BA → ℝ) : EQ k v = 0

/-- `r = Y/Y′` and `c_B = ∂Fx/∂b₀ = rY·iq + N₀·rH·iq²` (`= α_g·iq²` on `rY² + rH² = 1`). -/
def rr (v : BA → ℝ) : ℝ := v .Y * (1 / (PJ 0).eval v)
def cB (v : BA → ℝ) : ℝ :=
  v .rY * (1 / (PJ 0).eval v) + (NJ 0).eval v * v .rH * (1 / (PJ 0).eval v) ^ 2
/-- `d c_B/dσ` by the atom rules. -/
def dcB (v : BA → ℝ) : ℝ :=
  -(v (.k 0) * v .rH) * (1 / (PJ 0).eval v) - v .rY * (PJ 1).eval v * (1 / (PJ 0).eval v) ^ 2
    + (NJ 1).eval v * v .rH * (1 / (PJ 0).eval v) ^ 2 + (NJ 0).eval v * v (.k 0) * v .rY * (1 / (PJ 0).eval v) ^ 2
    - 2 * (NJ 0).eval v * v .rH * (PJ 1).eval v * (1 / (PJ 0).eval v) ^ 3
/-- `d/dσ (r² c_B)`. -/
def dEB22 (v : BA → ℝ) : ℝ := 2 * rr v * (RJ 1).eval (menvOf v) * cB v + rr v ^ 2 * dcB v

theorem EB2_two (v : BA → ℝ) : EB2 2 v = rr v ^ 2 * cB v
theorem ChartSys.hasDerivAt_EB22 {O : Set ℝ} (C : ChartSys O) {σ : ℝ} (hσ : σ ∈ O) :
    HasDerivAt (fun s => EB2 2 (C.env s)) (dEB22 (C.env σ)) σ
```
All identities behind these statements are verified exactly **[sym]** (§6, S1–S3): the split for `k ≤ 4`, the zeros,
`EB_kk = rᵏc_B` (`k = 2, 3, 4`), `dcB = D(c_B)`, `dEB22 = D(r²c_B)`.

### 2.2 Proof route for U1 (so that nothing is expanded)
Do **not** prove `Ek_setB` by one `ring` over base atoms (1715 monomials at `k = 4`). Staged, each step a small `ring`:
1. `NJ_eval_i`/`PJ_eval_i` at `setB v t2 t3 t4` (`i ≤ 4`): `N_i(t) = N_i(0) + n_{i2}t2 + n_{i3}t3 + n_{i4}t4`, coefficients in
   §1.7 (≤ 24 monomials each).
2. `IQ m` at the perturbed `P`'s: `IQ₂ = IQ₂⁰ + rH·iq²·t2`; `IQ₃`, `IQ₄` likewise (`IQ₄` gets `6·rH²·iq³·t2²`).
3. `FXJ_eval_j`, `RJ_eval_j` (`j ≤ 4`) with the `N`, `P`, `IQ` values as opaque reals: `FX₂, r₂` affine in `t2`;
   `FX₃, r₃` affine in `(t2, t3)`; `FX₄` affine in `(t2, t3, t4)` plus `t2²`.
4. `ECE_eval_two/three/four` with `r_j`, `FX_j` opaque: ≤ 30 abstract atoms.
5. A polynomial `a + b₂t2 + b₃t3 + b₄t4 + q·t2²` is determined by its values at `(0,0,0), (±1,0,0), (0,1,0), (0,0,1)`:
   the evaluation-difference definitions follow by `linarith`/`ring`. `Ek_split` is `Ek_setB` at `setB_self`.
`Ek_congr`: rewrite `NJ_eval_i`, `PJ_eval_i` on both sides (`i ≤ 4`), then `menvOf` agrees on every mid atom that
`FXJ_eval_j`, `RJ_eval_j`, `IQ` read.
Explicit staged form of the one non-diagonal ramp coefficient, for the generator's self-test **[sym]**:
`EB2 3 = r³(N₀(−6P₁rH·iq³ + 4k₀rY·iq²) + 3N₁rH·iq² − 3rY·P₁·iq² − 4k₀rH·iq) + 3r²r₁c_B + r²·Y·rH·iq²·FX₁`.
`EQ 4 = −10·Y⁴iq⁶·rH·(−b₀·iq·rH·rY + iq·k₀·rH²·u − iq·rH² − rY)`.
Size: 350–500 lines (≈ 250 generated from the gate's `gen_chart.py` objects). Risk: low–medium (the `k = 4` step 3).

### 2.3 Unit U2 — `TipRay/ChartNum.lean` (imports `TipRay.Split`, `SA.Consts`, `DefsCutoff`, `Defs2Far`, `Shrinker`)

```lean
/-- `P⁽ʲ⁾(x)`, `P = α ψ̂₃′ + α² ĥ₂′`. -/
def Pj (D : SlowData) (α : ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  α * iteratedDeriv (j + 1) D.psi3 x + α ^ 2 * iteratedDeriv (j + 1) D.h2 x

/-- The base jet at `σ` (`x = σ + cs`) of a curve with remainder jet `(w₀, w₁, w₂)`:
`u = w₀ + αψ̂₃ + α²ĥ₂`, `u′ = w₁ + P`, `u″ = w₂ + P′`; all higher `b`-jets are `0`. -/
def chartVal (S : Shrinker) (D : SlowData) (cs α σ w0 w1 w2 : ℝ) : BA → ℝ
  | .Y => S.rayY (S.Γ (σ + cs)) - (w0 + u0 D α (σ + cs)) * S.rayH (S.T (σ + cs))
  | .rY => S.rayY (S.T (σ + cs))
  | .rH => S.rayH (S.T (σ + cs))
  | .u => w0 + u0 D α (σ + cs)
  | .k i => iteratedDeriv i S.k (σ + cs)
  | .b 0 => w1 + Pj D α 0 (σ + cs)
  | .b 1 => w2 + Pj D α 1 (σ + cs)
  | .b (_ + 2) => 0

/-- Stirling numbers `S(k, 2)`, `S(k, 3)`, `S(k, 4)` for `k ≤ 4`. -/
def st2 : ℕ → ℝ | 2 => 1 | 3 => 3 | 4 => 7 | _ => 0
def st3 : ℕ → ℝ | 3 => 1 | 4 => 6 | _ => 0
def st4 : ℕ → ℝ | 4 => 1 | _ => 0

/-- `A_k`, `B_{k2}`, `B_{k3}`, `B_{k4}` of C:lem:id(e): `Topᵏ Fx − Dᵏb = A_k + Σ B_{ki} b_i (+ EQ·b₂²)`. -/
def Ak (k : ℕ) (σ : ℝ) (v : BA → ℝ) : ℝ := EA k v - ChartSys.Dat k σ (fun m => setB v 0 0 0 (.b m))
def Bk2 (k : ℕ) (σ : ℝ) (v : BA → ℝ) : ℝ := EB2 k v - st2 k * σ ^ 2
def Bk3 (k : ℕ) (σ : ℝ) (v : BA → ℝ) : ℝ := EB3 k v - st3 k * σ ^ 3
def Bk4 (k : ℕ) (σ : ℝ) (v : BA → ℝ) : ℝ := EB4 k v - st4 k * σ ^ 4

/-- `χ^add_k` (`k ≤ 3`): D-form split of C:lem:bd, `u‴ = w‴ + P″`, `u⁗ = w⁗ + P‴`,
`w‴ = (D²w′ − σw″)/σ²`, `w⁗ = (D³w′ − 3D²w′ + 2σw″)/σ³`. -/
def chiAddV (D : SlowData) (k : ℕ) (α cs σ w2 : ℝ) (v : BA → ℝ) : ℝ :=
  Ak k σ v + Bk2 k σ v * Pj D α 2 (σ + cs) + Bk3 k σ v * Pj D α 3 (σ + cs)
    - (Bk2 k σ v / σ - 2 * Bk3 k σ v / σ ^ 2) * w2
    + pExp ^ k * (Uprof α σ - Uprof α (v .Y))
def beta22V (σ : ℝ) (v : BA → ℝ) : ℝ := Bk2 2 σ v / σ ^ 2
def beta32V (σ : ℝ) (v : BA → ℝ) : ℝ := Bk2 3 σ v / σ ^ 2 - 3 * Bk3 3 σ v / σ ^ 3
def beta33V (σ : ℝ) (v : BA → ℝ) : ℝ := Bk3 3 σ v / σ ^ 3
/-- `Dβ₂₂`, `D = σ d/dσ`. -/
def dbeta22V (σ : ℝ) (v : BA → ℝ) : ℝ := (dEB22 v - 2 * σ) / σ - 2 * Bk2 2 σ v / σ ^ 2

/-- The verifier's sups on `x ∈ [16.249, 34.25]` at the `α₁` row: `max(far_w, S_ramp)`, `max(sI1, S_ramp)`, `sI2`.
Raw doubles, NOT the 4-digit `SA.sI1`, `SA.M1ver/28` (gate A0: with those every chart literal fails).
@cert file=s1spec/step3nl_v4c/runs/P/rate_table_fin13v4c_a0.00015.json key=S_ramp_max_along_trajectory raw=0.0007475057733935293 lit=7.475057733935293e-4 dir=up kind=c -/
def wR0 : ℝ := 7.475057733935293e-4
/-- @cert … key=far_max.sI1 raw=0.001160564936278624 lit=0.001160564936278624 dir=up kind=c -/
def wR1 : ℝ := 0.001160564936278624
/-- @cert … key=far_max.sI2 raw=0.015459208322197328 lit=0.015459208322197328 dir=up kind=c -/
def wR2 : ℝ := 0.015459208322197328

def RampBox (w0 w1 w2 : ℝ) : Prop := |w0| ≤ wR0 ∧ |w1| ≤ wR1 ∧ |w2| ≤ wR2
/-- Two zones: `σ ≤ 32` (`x ≤ 34.25`) the verifier sups; `σ > 32` the member boxes B1(c) `w60`, `d1`, B2′ `s1`. -/
def CoreBox (σ w0 w1 w2 : ℝ) : Prop :=
  (σ ≤ 32 → RampBox w0 w1 w2) ∧ (32 < σ → |w0| ≤ 1 / 2 ∧ |w1| ≤ 0.02 ∧ |w2| ≤ 0.6 / 32)
/-- Member boxes on the shell: B1(c) `w60`, `Be0`, B2′ `s1` with `y ≥ 54.75`. -/
def ShellBox (w0 w1 w2 : ℝ) : Prop := |w0| ≤ 1 / 2 ∧ |w1| ≤ 0.0153 ∧ |w2| ≤ 0.6 / 54.75

-- shell literals: 6 digits outward of fix13_v37chain/flux/out/chart4_shell.json (pinned v39), gate A0 §A.4
def AshK : Fin 5 → ℝ := ![1.68492e-44, 2.25973e-42, 3.02299e-40, 4.07569e-38, 5.54553e-36]
def Bsh22 : ℝ := 3.54039e-40      def Bsh32 : ℝ := 9.61483e-38      def Bsh33 : ℝ := 2.58601e-38
def Bsh42 : ℝ := 2.18232e-35      def Bsh43 : ℝ := 8.83222e-36      def Bsh44 : ℝ := 1.77122e-36
def Bsh422 : ℝ := 1.39685e-36     def eSh : ℝ := 1.60368e-44        def epsSh : ℝ := 3.91979e-44
def rhoSh : ℝ := 2.22045e-16

/-- **The fixed-number premise of the chart block** (true reading `cs = −σ_tip`). A statement about `S` and `D` only.
Certificates: `n1_chart.py` (ramp, core `σ ≤ 32`), the two-zone core addendum (core `σ > 32`), `chart4_shell.py` (shell). -/
structure ChartNum (S : Shrinker) (D : SlowData) : Prop where
  /-- C:lem:bd(ii), `χ^add_k`: sup and `W`-integral through one majorant `M` (the certificate's cell step function). -/
  ramp_chi : ∀ k : Fin 4, ∃ M : ℝ → ℝ,
    IntervalIntegrable (fun σ => wW (σ + -S.sigmaTip) * M σ ^ 2) MeasureTheory.volume (14 - ws19) (28 + ws19) ∧
    (∫ σ in (14 - ws19)..(28 + ws19), wW (σ + -S.sigmaTip) * M σ ^ 2) ≤ XRamp k ∧
    ∀ σ ∈ Icc (14 - ws19) (28 + ws19), M σ ≤ chiRamp k ∧
      ∀ α w0 w1 w2 : ℝ, |α| ≤ alpha1 → RampBox w0 w1 w2 →
        |chiAddV D k α (-S.sigmaTip) σ w2 (chartVal S D (-S.sigmaTip) α σ w0 w1 w2)| ≤ M σ
  /-- C:lem:bd(ii), the other ramp quantities. -/
  ramp_jet : ∀ σ ∈ Icc (14 - ws19) (28 + ws19), ∀ α w0 w1 w2 : ℝ, |α| ≤ alpha1 → RampBox w0 w1 w2 →
    |beta22V σ (chartVal S D (-S.sigmaTip) α σ w0 w1 w2)| ≤ b22R ∧
    |beta32V σ (chartVal S D (-S.sigmaTip) α σ w0 w1 w2)| ≤ b32R ∧
    |beta33V σ (chartVal S D (-S.sigmaTip) α σ w0 w1 w2)| ≤ b33R ∧
    |dbeta22V σ (chartVal S D (-S.sigmaTip) α σ w0 w1 w2)| ≤ db22R ∧
    |chartVal S D (-S.sigmaTip) α σ w0 w1 w2 .Y - σ| ≤ eR ∧
    |chartVal S D (-S.sigmaTip) α σ w0 w1 w2 .Y /
        (σ * (PJ 0).eval (chartVal S D (-S.sigmaTip) α σ w0 w1 w2)) - 1| ≤ epsR ∧
    ∀ m : ℕ, m ≤ 3 →
      (PJ 0).eval (chartVal S D (-S.sigmaTip) α σ w0 w1 w2) *
          (σ / chartVal S D (-S.sigmaTip) α σ w0 w1 w2 .Y) ^ (2 * m) *
          wW (chartVal S D (-S.sigmaTip) α σ w0 w1 w2 .Y + -S.sigmaTip) / wW (σ + -S.sigmaTip) ≤ 1 + rhoR
  /-- C:lem:bd(iii), levels 0, 1, two-zone box. -/
  core : ∀ σ ∈ Icc (28 : ℝ) 60, ∀ α w0 w1 w2 : ℝ, |α| ≤ alpha1 → CoreBox σ w0 w1 w2 →
    |chartVal S D (-S.sigmaTip) α σ w0 w1 w2 .Y - σ| ≤ eC ∧
    |chiAddV D 0 α (-S.sigmaTip) σ w2 (chartVal S D (-S.sigmaTip) α σ w0 w1 w2)| ≤ chiC0 ∧
    |chiAddV D 1 α (-S.sigmaTip) σ w2 (chartVal S D (-S.sigmaTip) α σ w0 w1 w2)| ≤ chiC1
  /-- F:lem:chart4: `x`-derivative form, levels `0..4`, box level `|α| ≤ 2.5·10⁻⁴`, member boxes. -/
  shell : ∀ σ ∈ Icc (54.75 : ℝ) 57.76, ∀ α w0 w1 w2 : ℝ, |α| ≤ 2.5e-4 → ShellBox w0 w1 w2 →
    (∀ k : Fin 5, |Ak k σ (chartVal S D (-S.sigmaTip) α σ w0 w1 w2)
        + pExp ^ (k : ℕ) * (Uprof α σ - Uprof α (chartVal S D (-S.sigmaTip) α σ w0 w1 w2 .Y))| ≤ AshK k) ∧
    |Bk2 2 σ (chartVal S D (-S.sigmaTip) α σ w0 w1 w2)| ≤ Bsh22 ∧
    |Bk2 3 σ (chartVal S D (-S.sigmaTip) α σ w0 w1 w2)| ≤ Bsh32 ∧
    |Bk3 3 σ (chartVal S D (-S.sigmaTip) α σ w0 w1 w2)| ≤ Bsh33 ∧
    |Bk2 4 σ (chartVal S D (-S.sigmaTip) α σ w0 w1 w2)| ≤ Bsh42 ∧
    |Bk3 4 σ (chartVal S D (-S.sigmaTip) α σ w0 w1 w2)| ≤ Bsh43 ∧
    |Bk4 4 σ (chartVal S D (-S.sigmaTip) α σ w0 w1 w2)| ≤ Bsh44 ∧
    |EQ 4 (chartVal S D (-S.sigmaTip) α σ w0 w1 w2)| ≤ Bsh422 ∧
    |chartVal S D (-S.sigmaTip) α σ w0 w1 w2 .Y - σ| ≤ eSh ∧
    |chartVal S D (-S.sigmaTip) α σ w0 w1 w2 .Y /
        (σ * (PJ 0).eval (chartVal S D (-S.sigmaTip) α σ w0 w1 w2)) - 1| ≤ epsSh ∧
    ∀ m : ℕ, m ≤ 8 →
      (PJ 0).eval (chartVal S D (-S.sigmaTip) α σ w0 w1 w2) *
          (σ / chartVal S D (-S.sigmaTip) α σ w0 w1 w2 .Y) ^ m ≤ 1 + rhoSh ∧
      (chartVal S D (-S.sigmaTip) α σ w0 w1 w2 .Y / σ) ^ m /
          (PJ 0).eval (chartVal S D (-S.sigmaTip) α σ w0 w1 w2) ≤ 1 + rhoSh
```
(The implementer may introduce `abbrev cvT S D α σ w0 w1 w2 := chartVal S D (-S.sigmaTip) α σ w0 w1 w2`; the
statement above is the expanded form. `(chartVal …) .Y` is application to the atom `BA.Y`.)
Size: 180–260 lines, statements only plus `#print`. Risk: low.

### 2.4 Why each `ChartNum` field is what the certificate proves

| Field | Certificate | Reading |
|---|---|---|
| `ramp_chi` | `n1_chart.py` `cell(...)['add']`, `ramp.sup_add`, `ramp.X_W` | `M` = the cell step function. `add_k = |A_k| + |B_{k2}|·|P″| + |B_{k3}|·|P‴| + (|B_{k2}|/s₀² + 2|B_{k3}|/s₀³)·s₁·sI2 + pᵏ|U(σ) − U(Y)|` dominates `|chiAddV|` by the triangle inequality. `W_cell ≥ wW(σ − σ_tip)` by `wW_eq` (`x ≤ 30.2491 ≤ 30.25`). |
| `ramp_jet` β | `ramp.beta22/32/33` | `|β₃₂| ≤ |B₃₂|/s₀² + 3|B₃₃|/s₀³` ✓ |
| `ramp_jet` `dbeta22V` | `ramp.Dbeta22` (`FDB22`) | identified exactly at 6 rational points, §6 S5 **[sym]** |
| `ramp_jet` `Y`, `eps`, weight | `ramp.e`, `ramp.eps`, `ramp.rho_meas` | `e = Y − σ`; `EPS_S = Y/(σY′) − 1`; `meas` with `X0 = hull(yShift, −σ_tip)` covers `cs = −σ_tip` |
| `core` | `n1_chart` cells `[28, 32]` + two-zone addendum for `[32, 60]` | §6 L3 **[cert]** |
| `shell` | `chart4_shell.json` `Abar`, `Bbar`, `B422`, `e`, `eps_c`, `rho_meas` | `Abar_k = sup|A_k| + pᵏ sup|U(σ) − U(Y)|` ✓; coefficients of `b_i = u^{(i+1)}` ✓ |

In every row the shrinker atoms of `chartVal` lie in the certificate's cell boxes by the step-1 tail theorem
(`hstail.profile_bounds`, `|δ| ≤ k̄/μ`, `k″ = p/4`, `k‴ = −kq/4`, `k⁗` bound): that part of the reading is the same
kind of obligation as for every other fixed-number premise (`ArmCoreS`, `ArmRampS`, …).
`α`-levels: ramp/core `α₁ = 1.5e-4` (consumed under B1(a) inside `improve`); shell `2.5e-4` (`chart4_shell.py:47`).

### 2.5 What DESIGN1's A5 sketch got wrong or left open
- "boxes of `RampBox` are produced by members": **no** (gate A0). They are produced only by the verifier's far sups
  (unit RB, §4.3).
- "sliver: `sI2′`": **dropped** (E3, F-3).
- core boxes: DESIGN1 inherits `n1_chart`'s one-zone box; that box is not valid for `x > 34.25` (F-2) → `CoreBox`.
- "`rY·iq` leading term": the `b_k`-coefficient is `rᵏ·c_B`, `c_B = rY·iq + N₀·rH·iq²` (gate A0); used above.

---

## 3. A6: exact Lean statements

### 3.1 Unit U3 — `TipRay/SDerJets.lean` (imports `TipRay.Jets`)

```lean
theorem Top_id : Top (fun s : ℝ => s) = Ttop (fun s : ℝ => s)

/-- **`sDer` from a finite jet family** (no `C^∞`): if `g = J 0` and `J j′ = J (j+1)` on an open `N ⊆ (0, ∞)`
for `j < k`, then `(s d/ds)ᵏ g = Σ_m S(k, m) σᵐ J_m`. -/
theorem sDer_of_jets {g : ℝ → ℝ} {J : ℕ → ℝ → ℝ} {N : Set ℝ} (hN : IsOpen N) (hpos : ∀ s ∈ N, 0 < s)
    {k : ℕ} (hk : k ≤ 4) (h0 : ∀ s ∈ N, g s = J 0 s)
    (hJ : ∀ j < k, ∀ s ∈ N, HasDerivAt (J j) (J (j + 1) s) s) {σ : ℝ} (hσ : σ ∈ N) :
    sDer k g (Real.log σ) = ChartSys.Dat k σ (fun m => J m σ)

/-- The trivial chart system `Y = id` (`rY = 1`, `rH = u = k_i = b_i = 0`). -/
def idSys : ChartSys (Set.univ : Set ℝ)
theorem top_id_iter_U (α : ℝ) (k : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    (Top (fun s : ℝ => s))^[k] (Uprof α) σ = pExp ^ k * Uprof α σ

/-- `Dᵏ(b₀ − U(α, ·))` along a chart system. -/
theorem ChartSys.sDer_b_sub_U {O : Set ℝ} (C : ChartSys O) (hO : IsOpen O) (hpos : ∀ s ∈ O, 0 < s) (α : ℝ)
    {g : ℝ → ℝ} {σ : ℝ} (hσ : σ ∈ O) (hg : ∀ s ∈ O, g s = C.b 0 s - Uprof α s) {k : ℕ} (hk : k ≤ 4) :
    sDer k g (Real.log σ) = ChartSys.Dat k σ (fun m => C.b m σ) - pExp ^ k * Uprof α σ
```
`sDer_of_jets`: induction on `j ≤ k` on `Real.exp ⁻¹' N`: `iteratedDeriv j (g ∘ exp) s = Dat j (eˢ) (J · (eˢ))`, the step
is `d/ds [e^{ms}J_m(eˢ)] = m·e^{ms}J_m + e^{(m+1)s}J_{m+1}` and the Stirling recursion (`ring` for `j ≤ 3`).
`ChartSys.sDer_b_sub_U`: either `sDer_of_jets` with `J m = C.b m − U-jets`, or `sDer_comp_eq` (`Y = id`) +
`top_iter_sub` + `D_iter_b` + `top_id_iter_U`; the second needs `C.b 0` smooth and is shorter when `C = chartSysOf`.
Size: 150–220 lines. Risk: low.

### 3.2 Unit U4 — `TipRay/ChartId.lean` (imports U1–U3, `TipRay.JetsShrinker`, `SAD1.ChartTrue`)

```lean
/-- remainder jets of the smooth representative: `w̄ = wOf D α ū` at `x = σ + cs` -/
def wj (D : SlowData) (cs α : ℝ) (ub : ℝ → ℝ) (i : ℕ) (σ : ℝ) : ℝ := iteratedDeriv i (wOf D α ub) (σ + cs)
/-- the base jet along the curve (high jets zeroed) -/
def cv (S : Shrinker) (D : SlowData) (cs α : ℝ) (ub : ℝ → ℝ) (σ : ℝ) : BA → ℝ :=
  chartVal S D cs α σ (wj D cs α ub 0 σ) (wj D cs α ub 1 σ) (wj D cs α ub 2 σ)

/-- **The chart witness.** -/
def chartW (S : Shrinker) (D : SlowData) (cs α : ℝ) (ub : ℝ → ℝ) : SA.ChartW where
  Y σ := S.rayY (S.Psi (σ + cs) (ub (σ + cs)))
  dY σ := (1 - S.k (σ + cs) * ub (σ + cs)) * S.rayY (S.T (σ + cs)) - deriv ub (σ + cs) * S.rayH (S.T (σ + cs))
  χ k σ := chiAddV D k α cs σ (wj D cs α ub 2 σ) (cv S D cs α ub σ)
  β22 σ := beta22V σ (cv S D cs α ub σ)
  β32 σ := beta32V σ (cv S D cs α ub σ)
  β33 σ := beta33V σ (cv S D cs α ub σ)

theorem chartW_Y (…) (σ : ℝ) : (chartW S D cs α ub).Y σ = cv S D cs α ub σ .Y            -- `rayY_Psi`, `wOf`
theorem chartW_dY (…) (σ : ℝ) : (chartW S D cs α ub).dY σ = (PJ 0).eval (cv S D cs α ub σ)  -- `PJ_eval_0`

/-- **Master identity, `k ≤ 4`, `x`-derivative form** (C:lem:id(d),(e); F:lem:chart4). -/
theorem chart_master (S : Shrinker) (hN : Hairclip.Num.TipS S) (hR : ArmRampS S) (D : SlowData)
    {c : ℝ → ℂ} (hc : Differentiable ℝ c) {θ₀ Ymax α cs : ℝ} {u θ h ϑ ub : ℝ → ℝ}
    (hch : IsCharts S c θ₀ Ymax u θ h ϑ) (hY : 700 ≤ Ymax)
    (hub : ContDiff ℝ ∞ ub) (heq : EqOn ub u (Icc (-XS) XS))
    (hk : ∀ x ∈ Icc (-XS) XS, |S.k x * u x| ≤ 1 / 2)
    (hd : ∀ x ∈ Icc (-XS) XS, |derivWithin u (Icc (-XS) XS) x| ≤ 1)
    {σ : ℝ} (hσ : 0 < σ) (hx : σ + cs ∈ Ioo (15 : ℝ) XS) (h14 : 14 < (chartW S D cs α ub).Y σ)
    {k : ℕ} (hk4 : k ≤ 4) :
    sDer k (fun y => slopeOf Ymax h y - Uprof α y) (Real.log ((chartW S D cs α ub).Y σ)) =
      sDer k (fun σ' => deriv (wOf D α u) (σ' + cs) + TR.dProfC D α cs σ') (Real.log σ)
        + (Ak k σ (cv S D cs α ub σ)
            + pExp ^ k * (Uprof α σ - Uprof α (cv S D cs α ub σ .Y)))
        + Bk2 k σ (cv S D cs α ub σ) * iteratedDeriv 3 ub (σ + cs)
        + Bk3 k σ (cv S D cs α ub σ) * iteratedDeriv 4 ub (σ + cs)
        + Bk4 k σ (cv S D cs α ub σ) * iteratedDeriv 5 ub (σ + cs)
        + EQ k (cv S D cs α ub σ) * iteratedDeriv 3 ub (σ + cs) ^ 2

/-- **C:lem:id(d),(e) in the consumer's form**, with the derivative of `Y`. One statement for ramp and core. -/
theorem chartIdC_of_charts (… same premises through `hd` …) {σ : ℝ} (hσ : 0 < σ) (hx : σ + cs ∈ Ioo (15 : ℝ) XS) :
    HasDerivAt (chartW S D cs α ub).Y ((chartW S D cs α ub).dY σ) σ ∧ 0 < (chartW S D cs α ub).dY σ ∧
    Conv.ChartIdC cs (fun y => slopeOf Ymax h y - Uprof α y) (wOf D α u) (TR.dProfC D α cs)
      (chartW S D cs α ub) σ

/-- `Dβ₂₂` along the curve. -/
theorem chartW_dbeta22 (S : Shrinker) (hR : ArmRampS S) (D : SlowData) {cs α : ℝ} {ub : ℝ → ℝ}
    (hub : ContDiff ℝ ∞ ub) (hk : ∀ x ∈ Ioo (15 : ℝ) XS, |S.k x * ub x| ≤ 1 / 2)
    (hd : ∀ x ∈ Ioo (15 : ℝ) XS, |deriv ub x| ≤ 1) {σ : ℝ} (hσ : 0 < σ) (hx : σ + cs ∈ Ioo (15 : ℝ) XS) :
    sDer 1 (chartW S D cs α ub).β22 (Real.log σ) = dbeta22V σ (cv S D cs α ub σ)

/-- **Level 2 on the ramp/core for the smooth representative**; no differentiability premise on the slope. -/
theorem tip_ray_second_ramp (… same premises as `chart_master` through `hd` …)
    {x : ℝ} (hx : x ∈ Ioo (15 : ℝ) XS) (h14 : 14 < S.rayY (S.Psi x (ub x))) :
    ContDiffAt ℝ ∞ (slopeOf Ymax h) (S.rayY (S.Psi x (ub x))) ∧
    deriv (deriv ub) x * (S.rayY (S.T x) + slopeOf Ymax h (S.rayY (S.Psi x (ub x))) * S.rayH (S.T x)) =
      deriv (slopeOf Ymax h) (S.rayY (S.Psi x (ub x))) *
          (GraphOp.alG (S.k x) (ub x) * S.rayY (S.T x) - deriv ub x * S.rayH (S.T x)) ^ 2 +
        slopeOf Ymax h (S.rayY (S.Psi x (ub x))) *
          (-(deriv S.k x * ub x + S.k x * deriv ub x) * S.rayY (S.T x) -
            GraphOp.alG (S.k x) (ub x) * S.k x * S.rayH (S.T x) - deriv ub x * S.k x * S.rayY (S.T x)) -
        (-(deriv S.k x * ub x + S.k x * deriv ub x) * S.rayH (S.T x) +
          GraphOp.alG (S.k x) (ub x) * S.k x * S.rayY (S.T x) - deriv ub x * S.k x * S.rayH (S.T x))
```
(The right side of `tip_ray_second_ramp` is `tip_ray_second`'s, verbatim, so it is a drop-in for `x ∈ (15, 60)`.)

Proof skeleton of `chart_master`:
1. `C₁ := chartSysOf S cs hub _` on `O₁ = {s | s + cs ∈ Ioo 15 XS}`; `Yp ≥ ½·0.99 − 0.1 > 0` from `hk`, `hd`, `ArmRampS`
   (the estimate of `tipY_monotoneOn`), with `deriv ub = derivWithin u` at interior points. `C₂` on
   `O₂ = O₁ ∩ {14 < Y}` (open: `Y` continuous).
2. `hvG`: for `s ∈ O₂`, `tip_ray_first_ramp` at `x = s + cs` gives `f(Y s)·Yp(s) = N(s)`, so `f(Y s) = Fx(s)`.
3. `sDer_comp_eq` (`v := f − U`, `Y := C₂.Y`, `G := Fx − U ∘ Y`), then `top_iter_eq_E`, `menv_eq_menvOf`:
   left side `= Ek k (C₂.env σ) − pᵏU(α, Y σ)`.
4. `Ek_split` at `C₂.env σ`; `Ek_congr` moves `EA, EB_i, EQ` from `C₂.env σ` to `cv σ` (the low atoms agree:
   `u = w̄ + αψ̂₃ + α²ĥ₂`, `b₀ = w̄′ + P`, `b₁ = w̄″ + P′` are `iteratedDeriv_wOf`-type identities).
5. Right side: near `σ`, `deriv (wOf D α u) (σ'+cs) + dProfC D α cs σ' = C.b 0 σ' − Uprof α σ'`
   (`ModM.deriv_congr_XS` + definitions); `ChartSys.sDer_b_sub_U`.
6. `ring` with the Stirling split of `Dat k σ b` (`b₂, b₃, b₄` parts go into `Bk_i`).
`chartIdC_of_charts` from `chart_master` (`k ≤ 3`, where `Bk4 = EQ = 0`, `Bk2 = 0` for `k ≤ 1`, `Bk3 = 0` for `k ≤ 2`):
`sDer_of_jets` with `J m = wj (m+1)` gives `D²w′ = σw″ + σ²w‴`, `D³w′ = σw″ + 3σ²w‴ + σ³w⁗`; `u‴ = w̄‴ + P″`,
`u⁗ = w̄⁗ + P‴` (`w̄ ∈ C⁴`); then `ring` (identity S4, §6 **[sym]**).
Size: 450–650 lines. Risk: medium (bookkeeping of `EventuallyEq`s; no hard analysis).

### 3.3 Unit U5 — `TipRay/Canon.lean` (imports U2, U4, `BSMembers`, `SAD1.TheoremT`)

```lean
/-- Ramp chart from the box, generic `BSData`. `ub` is any `C^∞` representative of `B.uAt τ` on `[−60, 60]`
(`uC (τ, ·)` of `U1ConclX`, smooth on `ℝ` by `W_full`; or `Glue.tipChartExt`). -/
theorem rampChartC_of_box (S : Shrinker) (hN : Hairclip.Num.TipS S) (hR : ArmRampS S) (hTE : TR.TipEncl S)
    {D : SlowData} (hCN : ChartNum S D) {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ} {B : BSData} {τ : ℝ}
    (hγ : IsCDF I γ) (ht : (B.P τ).t ∈ I) (hReg : MemReg S γ θ₀ B τ) (hYm : 700 ≤ B.Ymax τ)
    (hα : |B.alpha τ| ≤ alpha1) {ub : ℝ → ℝ} (hub : ContDiff ℝ ∞ ub) (heq : EqOn ub (B.uAt τ) (Icc (-XS) XS))
    (hbox : ∀ σ ∈ Icc (14 - ws19) (28 + ws19),
      RampBox (wj D (-S.sigmaTip) (B.alpha τ) ub 0 σ) (wj D (-S.sigmaTip) (B.alpha τ) ub 1 σ)
        (wj D (-S.sigmaTip) (B.alpha τ) ub 2 σ)) :
    TR.RampChartC (-S.sigmaTip) D B τ

/-- Core chart from the two-zone box. The witness is `chartW` for `σ − σ_tip < 60` and the `w = 0` jet beyond. -/
theorem coreChartT_of_box (… same through `heq` …)
    (hbox : ∀ σ ∈ Icc (28 : ℝ) 60, σ + -S.sigmaTip < XS →
      CoreBox σ (wj D (-S.sigmaTip) (B.alpha τ) ub 0 σ) (wj D (-S.sigmaTip) (B.alpha τ) ub 1 σ)
        (wj D (-S.sigmaTip) (B.alpha τ) ub 2 σ)) :
    SA.D1.CoreChartT S D B τ

/-- Shell data for the flux lemma: at every `x ∈ [57, 60)`, `σ = x + σ_tip`, the master identity for `k ≤ 4` and
the `ChartNum.shell` bounds at `cv σ`. No B1(a): `|α| ≤ 2.5·10⁻⁴`. -/
theorem shellChart_of_box (S) (hN) (hR) (hTE : TR.TipEncl S) {D : SlowData} (hCN : ChartNum S D)
    (… `hγ ht hReg hYm hub heq` as above …) (hα : |B.alpha τ| ≤ 2.5e-4)
    (hbox : ∀ x ∈ Ico (57 : ℝ) 60, ShellBox (wOf D (B.alpha τ) ub x) (deriv (wOf D (B.alpha τ) ub) x)
      (iteratedDeriv 2 (wOf D (B.alpha τ) ub) x)) :
    ∀ x ∈ Ico (57 : ℝ) 60, ∀ k ≤ 4,
      [conclusion of `chart_master` at `σ := x + S.sigmaTip`, `cs := -S.sigmaTip`, `α := B.alpha τ`,
       `Ymax := B.Ymax τ`, `h := fun y => B.h (τ, y)`, `u := B.uAt τ`]
      ∧ [the nine conjuncts of `ChartNum.shell` at `chartVal … = cv S D (-S.sigmaTip) (B.alpha τ) ub (x + S.sigmaTip)`]
```
Steps of `rampChartC_of_box`: cover by IVT (`|Y − σ| ≤ eR = 4.39e-10 < 2⁻¹⁹`, so `Y(14 − 2⁻¹⁹) ≤ 14`,
`Y(28 + 2⁻¹⁹) ≥ 28`); pointwise conjuncts from `chartIdC_of_charts`, `chartW_dbeta22`, `hCN.ramp_jet`, `hCN.ramp_chi`;
the integral by `intervalIntegral.integral_mono_on` against `M` (continuity of `σ ↦ wW(σ+c)·χ_k(σ)²` on the compact
range gives the two integrability conjuncts; `x ∈ [16.249, 30.2491] ⊂ (15, 60)` by `tipEncl_bounds`).
The shell's `14 < Y` comes from `shell.Y` (`|Y − σ| ≤ eSh`, `σ ≥ 54.75`).
Size: 350–500 lines. Risk: medium-low (the continuity/integrability proof is the longest part).

### 3.4 Unit RB — `TipRay/RampBoxFeed.lean` (new; not in DESIGN1; imports `EIS`, `EI.SupsDerived`, `Glue.TipBoxLam`)

```lean
/-- **Fixed-number premise: the verifier's far sups over all shapes** with `Λ ≤ peak²` (pure reals; `eiC` literals).
Certificate: `closure.py` `farsup`, `sramp_sup` (pinned) for `s = √Λ_max`; at the Lean literal `SA.peak = 5.3085e-8`
the arb replay `R_A5/tools/feed_arb.py` (rooms 1.6·10⁻⁴; to be pinned as an addendum stage). The second conjunct of `far`
is the `x`-sliver bound of `f12_sliver` F2 (`sup|1/ζ − 1| ≤ 2.7e-14`, `sup|(1/ζ)′| ≤ 1.08e-10` on `[16.249, 16.25]`). -/
structure RampSupNum : Prop where
  far : ∀ V0 V2 : ℝ, 0 ≤ V0 → 0 ≤ V2 → muL * (V0 ^ 2 + epsI * V2 ^ 2) ≤ SA.peak ^ 2 →
    √(V0 * (eiC.KW * (eiC.PSI1W * V0 + 2 * √(V0 * (V2 + eiC.C1W * V0))))) ≤ wR1 ∧
    (1 + 2.7e-14) * √(√(V0 * (V2 + eiC.C1W * V0)) *
        (eiC.KW * (eiC.PSI1W * √(V0 * (V2 + eiC.C1W * V0)) + 2 * V2)))
      + 1.08e-10 * √(V0 * (eiC.KW * (eiC.PSI1W * V0 + 2 * √(V0 * (V2 + eiC.C1W * V0))))) ≤ wR2
  ir : ∀ A B : ℝ, 0 ≤ A → 0 ≤ B → A ^ 2 + epsE * B ^ 2 ≤ SA.peak ^ 2 → ∀ K : ℝ, K = eiC.K12 ∨ K = KR16 →
    √(A * (K * (eiC.PHX * A + 2 * √(A * (B + eiC.c1 * A))))) ≤ wR0 ∧
    √(√(A * (B + eiC.c1 * A)) * (K * (eiC.PHX * √(A * (B + eiC.c1 * A)) + 2 * B))) ≤ wR0
  s0s : ∀ A B V0 : ℝ, 0 ≤ A → 0 ≤ B → 0 ≤ V0 → A ^ 2 + epsE * B ^ 2 ≤ SA.peak ^ 2 → muL * V0 ^ 2 ≤ SA.peak ^ 2 →
    √(A * (KR16 * (eiC.PHX * A + 2 * √(A * (B + eiC.c1 * A))))) + √(min eiC.PHI34 eiC.PHI34_c4) * V0 ≤ wR0

/-- The raw-double boxes on `x ∈ [16.249, 34.25]` from `Λ ≤ peak²`. -/
theorem rampBox_of_Lam {S : Shrinker} {D : SlowData} {Bk : Finset ℝ} {w : ℝ → ℝ}
    (hN : NumEIW S eiC) (htip : SigmaTipBox S) (hr : EIReg D Bk w) (hL : Lam S w ≤ SA.peak ^ 2)
    (hRS : RampSupNum) (hζ : ∀ x ∈ Icc (16.249 : ℝ) 16.25,
      |(Step3.zeta x)⁻¹ - 1| ≤ 2.7e-14 ∧ |deriv (fun y => (Step3.zeta y)⁻¹) x| ≤ 1.08e-10) :
    ∀ x ∈ Icc (16.249 : ℝ) 34.25, RampBox (w x) (deriv w x) (iteratedDeriv 2 w x)
```
Route: `EI.derivedSups_statement_proof` (`SupHyp w (supsV eiC N)`), `EI.interp_statement_proof` (`V₁`, `W₁`),
monotonicity of the `supsV` formulas in each norm, `Λ = A² + εB² + μ(V₀² + ε_I V₂²)` (so both ellipse constraints
hold), `RampSupNum`. Sliver: `w″ = v′/ζ + v·(1/ζ)′` with the (I2_W) bounds at the sliver point (the Sobolev lemma
behind `sI1r`, `sI2r` holds from `10.25`; `SupHyp` only *states* it from `16.25`). `hζ` should be provable in Lean and then dropped as a premise: `Step3.zeta x = smooth7((x − 10.25)/6)·smooth7((60 − x)/3)`
(`DefsCutoff.lean:185`), explicit near `x = 16.25` [not attempted here]. Λ ≤ peak² under BS is `MemB1b` + `LbarPeakK`.
`RampSupNum` could instead be proved in Lean (room 1.6e-4, one-parameter maximisation); not recommended now.
Size: 300–450 lines. Risk: medium (the sliver; matching `vOf`-derivatives to `w`-derivatives).

---

## 4. Units, order, sizes

| Unit | File | Lines | Needs | Notes |
|---|---|---|---|---|
| U1 | `TipRay/Split.lean` | 350–500 (≈250 gen.) | JetsSimp | staged split; generator = gate `gen_chart.py` objects |
| U2 | `TipRay/ChartNum.lean` | 180–260 | U1 | statements + `@cert` tags; `#print` for the record |
| U3 | `TipRay/SDerJets.lean` | 150–220 | Jets | independent of U1 |
| U4 | `TipRay/ChartId.lean` | 450–650 | U1–U3, JetsShrinker | master identity, `ChartIdC`, `Dβ₂₂`, level 2 |
| U5 | `TipRay/Canon.lean` | 350–500 | U2, U4 | `RampChartC`, `CoreChartT`, shell |
| RB | `TipRay/RampBoxFeed.lean` | 300–450 | EIS/EI only | parallel to everything |
| P | `verify_chartnum.py` + addendum stage | ≈ 400 Python | — | pins F-2 core zone, shell 6-digit literals, `feed_arb` |
| **total** | | **1.8–2.6k Lean + 0.4k Python** | | DESIGN1 had A5 + A6 = 0.65–1.0k |

Order: **U1 ∥ U3 ∥ RB** → **U2** → **U4** → **U5**. Statement check after U2 compiles (`#print ChartNum` against §2.3)
and before U5. The `bsCanon` wrappers (`τ ∈ [τ₁, σ′]`, `ub := uC (τ, ·)`) are 60–100 lines on top of U5 and belong
to the `SAHypT` producer.

### 4.3 Where the boxes come from

| Box | Range (`x = σ − σ_tip`) | Producer | Available now |
|---|---|---|---|
| `RampBox` | ramp `[16.24907, 30.24908]`; core near zone `x ≤ 34.2491` | RB: `Λ ≤ peak²` + `RampSupNum` | **no** (new unit) |
| `CoreBox` far zone | `x ∈ (34.249, 60)` | `B1cBox.w60`, `.d1`, `MemB2.s1` (`yOf x ≥ 32`); for `x < 34.25` the near-zone bounds are smaller | yes (members) |
| `ShellBox` | `x ∈ [57, 60)` | `B1cBox.w60`, `Be0` (BeBox, D1), `MemB2.s1` (`yOf x ≥ 54.75`) | yes after BeBox |

Room of the raw doubles against the true sup over shapes, at `peak = 5.3085e-8` with the `eiC` literals
(`feed_arb.py`, 100 000 angle boxes, monotone corners) **[cert, unpinned]**:

| Quantity | Bound | Box | Room |
|---|---|---|---|
| `|w′|` far (`sI1`) | 1.160343031e-3 | 1.160564936e-3 | 1.91e-4 |
| `|w″|` far (`sI2`) | 1.545676159e-2 | 1.545920832e-2 | 1.58e-4 |
| `|w″|` on the `x`-sliver | 1.545676159e-2 | 1.545920832e-2 | 1.58e-4 |
| `max(|w|, |w′|)` on `[10.25, 16.25]` | 7.473883352e-4 | 7.475057734e-4 | 1.57e-4 |
| `|w|` far (`S0s`, independent maxima) | 6.315797577e-4 | 7.475057734e-4 | 1.55e-1 |

The verifier's own values (4000 boxes at `s = √Λ_max`) have no room against themselves, and `sI1`, `sI2` are
homogeneous of degree 1 in `s`: at the Lean literal `5.3085e-8` (2.6e-7 above `√Λ_max`) the pinned certificate alone
does **not** give the raw doubles. The finer replay does.

---

## 5. Findings

- **F-1 (new unit RB; blocks use, not coding).** §3.4, §4.3. `SA_rampBoxT_statement`'s premise
  (`|w′| ≤ sI1`, `|w″| ≤ M1ver/28`, 4-digit) has the same missing producer; RB gives it too
  (`wR1 ≤ SA.sI1`, `wR2 ≤ SA.M1ver/28`).
- **F-2 (certificate box error in `n1_chart.py`, core; harmless) [cert].** `n1_chart.py:54–56` applies
  `max(far_w, S_ramp)`, `max(sI1, S_ramp)`, `sI2` to every core cell up to `σ = 60` (`x ≤ 62.25`). The verifier
  certifies them on `x ≤ 34.25` only (`rhs_iv.py:249` "raw E_I sups on [16.25, 34.25]"; `closure.py:90`
  `|w| ≤ far_w + 25.75·S0V` on `[34.25, 60]`). Beyond, only `|w| ≤ ½`, `|w′| ≤ 0.02`, `y|w″| ≤ 0.6` hold.
  Two-zone replay (`a5_lit.py` L3): far-zone values are `3.8e-4·chiC0`, `4.6e-4·chiC1`, `2.6e-3·eC`; the core sups
  are attained in `[28, 28.25]` and equal the pinned values bit for bit. Also passes with `|α| ≤ 2.5e-4` on the far
  zone. Owed: erratum line for `chart_lemma_body_v44.tex:45` ("on `x ≥ 10.25`" → "on `10.25 ≤ x ≤ 34.25`; beyond,
  the standing boxes") and a pinned addendum stage. `n1`'s `core.sup_add[2,3]`, `core.E`, `core.beta*` have no Lean
  consumer and were not re-checked.
- **F-3 (sliver; a trap) [read].** `f12_sliver.json` (v38) records that with `sI2′ = 0.015459208322323057` in place
  of `sI2`, `n1_chart` gives `sup_add[2] = 9.909102654575009e-06`, `sup_add[3] = 0.000230615254580774`,
  `X_W[2] = 4.72480703392768e-16`, `X_W[3] = 2.707354666856365e-13`. The committed `chiR2`, `chiR3`, `XR2`, `XR3`
  (`SA/Consts.lean:196–216`) are the *un-substituted* pinned values + 1 ulp, i.e. **below** these by 3e-16 to 1.4e-15.
  So a `RampBox` with `sI2′` on the sliver would make `ramp_chi` unprovable from the certificate for `k = 2, 3`.
  E3 avoids it: the box is `sI2` everywhere, and RB proves `|w″| ≤ sI2` on the sliver from the 1.58e-4 room.
  Text: `chart_lemma_body_v44.tex:45, 72` (the `sI2′` sentence) should say this; the pinned chain numbers are not
  affected.
- **F-4 (DESIGN1 A6 premises).** `hC : ArmCoreS`, `hcs`, `hσ ∈ [13.9, 58]` are not needed; `hc` only `Differentiable`.
- **F-5 (`Jets.lean`).** `Dat` lives in `ChartSys`; `top_iter_eq_E` needs `Y > 0` on `O` (use `O₂`).
- **F-6 (`ChartNum` reading).** The true reading `cs = −σ_tip` only. The consumers `RampChartC (−σ_tip)`,
  `CoreChartT` are true-reading, so nothing in the Lean reading (`yShift`) is produced by A6. `be0_of_s0` (crude)
  stays in the Lean reading; both are consistent with their own certificates.
- **F-7 (regularity).** `SlowData` is `C⁴`: `Pj D α 3` (`ψ̂₃⁽⁴⁾`) exists as a value and is continuous, which is all
  `chiAddV` and `sDer_of_jets` (`k ≤ 3`) need. The shell (`k = 4`) is stated in `u`-derivatives, so no fifth
  derivative of `ψ̂₃` enters the chart block; the flux units need `SlowData5` when they split `u⁽⁵⁾`.
- **F-8 (unverified here).** No Lean was compiled: the statements in §2–§3 are designs. Names of existing lemmas
  were read from the files (`wW_eq`, `rayY_Psi`, `ModM.deriv_congr_XS`, `iteratedDeriv_wOf`, `tipEncl_bounds`,
  `U1ConclX.W_full`, `U1Concl.W_open`, `.u_smooth`, `.u_chart`); the sliver facts of `Step3.zeta` were not derived.

---

## 6. Python checks (records)

| Script (sha256, first 12) | Output (sha256, first 12) | Content | Result |
|---|---|---|---|
| `tools/a5_sym.py` (0742ab269f2e) | `out/a5_sym.json` (331ce0340d80) | **[sym]** S1 split `k ≤ 4` and zeros; S2 `EB_kk = rᵏc_B`, staged `EB₃₂`, `EQ₄`; S3 `dcB`, `dEB22`; S4 `E_k − Dat_k = χ^add + β_{k2}D²w′ + β_{k3}D³w′` (`k ≤ 3`); S5 certificate `B₂₂`, `Dβ₂₂` = Lean forms at 6 rational points (`t = tan(δ/4)`) | 22/22 pass; 15 s, 83 MB |
| `tools/a5_lit.py` (80a290189ceb) | `out/a5_lit.json` (4c15c3920588) | **[cert]** L1 `RampBox` decimals ≤ certificate boxes; L2 18 `SA/Consts` literals ≥ pinned `n1_chart` values (rooms 2e-18 … 5e-16); L3 one-zone replay = pinned bit for bit, two-zone `CoreBox` (α₁ and 2.5e-4); L4 15 shell literals ≥ pinned `chart4_shell` values, `ShellBox` ≤ certificate boxes, shell range | 12/12 pass; 2 s |
| `tools/feed_arb.py` (fc7db263e049) | `out/feed_arb.json` (6bb1f621be88) | **[cert, unpinned]** far sups at `peak = 5.3085e-8` vs `RampBox` (§4.3) | 5/5 hold |
| `tools/farsup_room.py` (dcd42c48436a) | `out/farsup_room.json` | **[float]** mpmath cross-check of the true sups | agrees (rooms 1.65e-4 … 1.98e-4) |

- Each of the first three was run twice; the JSONs are byte-identical.
- `a5_lit.py` asserts every pinned input against `FINAL_manifest_v39.json` (via the gate's `gcommon.args_block`):
  `n1_chart.py`, `n1_chart_fin13v4c.json`, `chart4_shell.py`, `chart4_shell.json`, `rate_table_fin13v4c_a0.00015.json`,
  `s1chart.py`, `hstail.py`, `lintail2.py`, `c4fun.py`, `psi3fun.py`, `h2fun.py` all `pinned_v39_ok`.
- Not re-run here: the ramp replay itself (gate A0: 15/18 bit-identical under the cap; GATES2: the pinned script
  reproduces all 18 without the cap). L2 compares the pinned values with the Lean literals exactly.
- Rerun: `python3 -I -B GATES2/tools/rsswatch.py out/<name>.watch.json 800 -- python3 -I -B tools/<name>.py` from `R_A5/`
  (env `PYTHONHASHSEED=0`, nice 19).

## 7. Questions for the main session
1. Addendum certificate stage (new directory): two-zone core, shell 6-digit literals, `feed_arb` at the Lean `peak`.
   New certified stage → Micah's OK.
2. `RampSupNum` as a premise (recommended) or a Lean proof (room 1.6e-4, est. 400–700 more lines).
3. Text items for the final round: F-2 (`chart_lemma_body_v44.tex:45`), F-3 (`:45`, `:72`).
