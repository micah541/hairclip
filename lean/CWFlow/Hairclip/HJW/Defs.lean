import CWFlow.Hairclip.Cells.TotS

/-!
# HJW (1/5): the `θ/δ`-split of the verifier RHS and the certificate premise `HJWCert` (option U)

`writeup/lean_wp/TAKEOVER/G_HJW/G_HJW_REPORT.md` §3, `s1spec/step3nl_v4c_hjw/HJW_REPORT.md` (option U primary).
Verifier source: `closure.py:211 unconditional()` with `θ = 0.05`, `δ = 0.2`: `tot = H + L − N`, the dissipation
`N = NEG` contains `NEGV = μ(MU1 V₀² + ½V₂² + ε_I(½V₄² + MU2 V₂²))` (the `μ`-bracket of `Cells.totS_NEG`), and

* `H − (1 − δ)(NEG − θ·NEGV) ≤ r₁ Λ` on a cell (B&B `bb.bound_cell`, `L` dropped, `θ`-mode; `HJWCellBound`),
* `L − δ(NEG − θ·NEGV) ≤ Φ(α)` (proved in Lean: `HJW/Phi.lean`),

so `tot + θ·NEGV ≤ r₁⁺ hi + Φ(α)`.

**The premise** `HJWCert` (in the style of `Cells.CellsCert`) certifies **only the `H`-part**, on the whole range
`0 ≤ Lyap(x) ≤ hi`, in the weak form `≤ max(r₁, 0)·hi`: one option-U cell for the whole march
(`|α| ≤ 1.6·10⁻⁴`, `Λ ≤ 2.818…·10⁻¹⁵`) and the tail anchor (`|α| ≤ a*`, `Λ ≤ 2.8356…·10⁻¹⁵`, `r₁* < 0`, so the bound
is `≤ 0`). The claim is about the Lean `Cells.totS_H`, `Cells.totS_NEG` (the verifier's `rhs_pn` parts; same trust
status as `CellsCert`, independent evaluator owed: LU_SCOPE §6).

**What `HJWCert` contains** (review R_A F-2). Besides the B&B number on the certified top shell, `HJWCellBound`
also asserts two structural facts about the fixed function `hPart`; all three are fixed-function facts (no
trajectory), so the premise is a certificate, but an independent evaluator must cover the **full region**:
1. *Below the shell.* `HJWCellBound` drops the lower end `lo ≤ lyap` and bounds by `max(r₁, 0)·hi` for every
   `0 ≤ lyap ≤ hi`. This is `tail_cert.py` mode `s` (`H/s²` nondecreasing, `NEG/s²` constant in the `x`-scaling;
   `HJW_REPORT.md` item 5), which `CellsCert` keeps as the separate premise `JointScaling`. The stage reran mode `s`
   in `θ/δ`/drop-`L` mode (`hjw_stage.py:103-108`); that log and `tail_cert.py` are not yet pinned.
2. *Unbounded `D4`, `V4`.* The statement quantifies over all states `x ≥ 0`, with `D4`, `V4` unbounded. That is the
   radial lemma (`bb.py` `find_qstar`/`qcut`, `radial_factor = (1 − δ)(1 − θ)`); mode `radial` was not rerun in
   `θ/δ` mode (the degrees do not depend on `θ`, `δ`).
3. States with `lyap = 0` and `D4, V4 > 0` are reached only as a limit, so the continuity of `hPart` is used.

**`floors`** (review R_A F-3; replaces the earlier "same D-6 convention as `CellsCert`" wording). The stage's B&B ran
with `floors=True` and the Lean `totS_H` has no floors, but this makes no difference here: the `floors` flag only
adds terms to `L` (`rhs_iv.py:228, 340-358`), and in drop-`L` mode `L` is multiplied by `0` (`rhs_iv.py:308`). So the
certified `H` and `NEG` are the same expressions with either flag.

Literals: `s1spec/step3nl_v4c_hjw/out/hjw_export.json` (`optionU.*`, `tail.*`; directions as tagged).
Nothing here is proved about a trajectory; no sorry/axiom.
-/

open Set Real

noncomputable section

namespace CWFlow.Hairclip.HJW

open CWFlow.Hairclip.EIS CWFlow.Hairclip.E02S CWFlow.Hairclip.Cells

/-- `θ = 0.05` (`closure.py:211`, `unconditional(theta=0.05)`). -/
def thetaH : ℝ := 1 / 20
/-- `δ = 0.2` (march and tail, `closure.py:211`; `hjw_export.json` `delta`, `tail.delta_t`). -/
def deltaH : ℝ := 1 / 5

/-- **`NEGV`**: the `V`-dissipation of `totS`, `μ(MU1 V₀² + ½V₂² + ε_I(½V₄² + MU2 V₂²))` (`rhs_iv.py:306`, the
`μ`-bracket of `Cells.totS_NEG`). -/
def NEGV (N : EINorms) : ℝ :=
  (muQ : ℝ) * (eiC.MU1 * N.V0 ^ 2 + 1 / 2 * N.V2 ^ 2 + (epsIQ : ℝ) * (1 / 2 * N.V4 ^ 2 + eiC.MU2 * N.V2 ^ 2))

theorem totS_NEG_eq (N : EINorms) : totS_NEG N = neg0 e02C N + (epsQ : ℝ) * neg2 N + NEGV N := rfl

/-- The `θ`-reduced dissipation `NEG − θ·NEGV`. -/
def negTh (N : EINorms) : ℝ := totS_NEG N - thetaH * NEGV N

/-- **The `H`-part of the `θ/δ` split** at `(α, x)`: `H − (1 − δ)(NEG − θ·NEGV)` (`bb.bound_cell` in `θ/δ` mode with
`L` dropped). -/
def hPart (al : ℝ) (x : VState) : ℝ :=
  let N := normsOfVState x
  totS_H al N (supsV eiC N) (ssetSup e02C eiC N) - (1 - deltaH) * negTh N

/-- **The `L`-part of the split**: `L − δ(NEG − θ·NEGV)`. -/
def lPart (al : ℝ) (x : VState) : ℝ :=
  let N := normsOfVState x
  totS_L al N - deltaH * negTh N

/-- `tot + θ·NEGV = H-part + L-part` (exact). -/
theorem totS_add_theta (al : ℝ) (x : VState) :
    totS al x + thetaH * NEGV (normsOfVState x) = hPart al x + lPart al x := by
  simp only [totS, totSOf, hPart, lPart, negTh]
  ring

/-! ### The certificate premise -/

/-- One `θ/δ` cell: `|α| ≤ aup`, `Lyap ≤ hi`, certified `H`-part rate `r1` (outward). -/
structure HJWCell where
  aup : ℚ
  hi : ℚ
  r1 : ℚ

/-- **One `θ/δ` cell bound** (`bb.bound_cell` in `θ = 0.05`, `δ = 0.2` mode, `L` dropped; `tail_cert` mode `s` for
`Lyap` below the certified shell): for every `0 ≤ α ≤ aup` and every state `x ≥ 0` with `Lyap(x) ≤ hi`,
`H − (1 − δ)(NEG − θ·NEGV) ≤ max(r1, 0)·hi`. -/
def HJWCellBound (c : HJWCell) : Prop :=
  ∀ (a : ℝ) (x : VState), 0 ≤ a → a ≤ (c.aup : ℝ) → x.Nonneg → lyap x ≤ (c.hi : ℝ) →
    hPart a x ≤ max (c.r1 : ℝ) 0 * (c.hi : ℝ)

/-- Option U: `α_up` (double `0.00016`, 17 digits down).
@cert file=s1spec/step3nl_v4c_hjw/out/hjw_export.json key=optionU.alpha_up raw=0.00016 lit=1.6000000000000001e-4 dir=down kind=b -/
def aU : ℚ := 1.6000000000000001e-4

/-- Option U: `Ly_hi` (17 digits down).
@cert file=s1spec/step3nl_v4c_hjw/out/hjw_export.json key=optionU.Ly_hi raw=2.8180157518940014e-15 lit=2.8180157518940013e-15 dir=down kind=b -/
def LU : ℚ := 2.8180157518940013e-15

/-- Option U: the `H`-part rate `r₁` (10 digits up; B&B 3194 leaves).
@cert file=s1spec/step3nl_v4c_hjw/out/hjw_export.json key=optionU.r1 raw=0.01387143030298739 lit=1.387143031e-2 dir=up kind=c -/
def r1U : ℚ := 1.387143031e-2

/-- Tail anchor: `a*` (17 digits down; equals `Cells.A15.an_astar`).
@cert file=s1spec/step3nl_v4c_hjw/out/hjw_export.json key=tail.a_star raw=3.684592528360894e-05 lit=3.6845925283608938e-5 dir=down kind=b -/
def aT : ℚ := 3.6845925283608938e-5

/-- Tail anchor: `Ly_hi` (17 digits down).
@cert file=s1spec/step3nl_v4c_hjw/out/hjw_export.json key=tail.anchor_Ly_hi raw=2.8356286606946663e-15 lit=2.8356286606946663e-15 dir=down kind=b -/
def LT : ℚ := 2.8356286606946663e-15

/-- Tail anchor: `r₁*` (10 digits up; negative).
@cert file=s1spec/step3nl_v4c_hjw/out/hjw_export.json key=tail.r1_star raw=-0.0026766596604118928 lit=-2.67665966e-3 dir=up kind=c -/
def r1T : ℚ := -2.67665966e-3

/-- The option-U march cell. -/
def cellU : HJWCell := ⟨aU, LU, r1U⟩
/-- The tail anchor cell. -/
def cellT : HJWCell := ⟨aT, LT, r1T⟩

/-- `aT` is the tail anchor `a*` of the production cell table (review R_A F-4): `aT` and `Cells.A15.an_astar` are the
same literal typed twice; this `rfl` lemma fails to compile if either is edited alone. -/
theorem aT_eq_an_astar : aT = Cells.A15.an_astar := rfl

/-- `aT` is the `astar` field of the tail of `Cells.A15.table` (the field `tableCheck` and `HJW/Num.lean` use). -/
theorem aT_eq_tail_astar : aT = Cells.A15.table.tail.astar := rfl

/-- **The H-J-W certificate premise (option U)**: the option-U march cell and the tail anchor
(`hjw_export.json` `optionU`, `tail`; θ = 0.05, δ = δ_t = 0.2, `κ = (32, 1, 8)` on the `L`-side, which is proved in
Lean). Fixed-number premise in the style of `Cells.CellsCert`; not proved in Lean. Each field is a `HJWCellBound`,
so it contains, besides the B&B number on the certified shell, the below-shell scaling (mode `s`) and the radial
lemma for unbounded `D4`, `V4` (module docstring, items 1-3). -/
structure HJWCert : Prop where
  march : HJWCellBound cellU
  anchor : HJWCellBound cellT

set_option pp.parens true in
#print HJWCellBound
set_option pp.parens true in
#print HJWCert

/-- info: 'CWFlow.Hairclip.HJW.totS_add_theta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms totS_add_theta

end CWFlow.Hairclip.HJW
