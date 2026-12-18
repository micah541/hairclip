import CWFlow.Hairclip.HJW.Defs

/-!
# HJWN (2/6): the pure-numerics certificate `HJWCertN` (`SCOPE_CERTA` §1 split of `HJW.HJWCert`)

`HJW.HJWCert` (`HJW/Defs.lean`) asserts, for each of its two cells, the `H`-part bound
`hPart a x ≤ max(r₁, 0)·hi` on the **whole** region `0 ≤ Lyap(x) ≤ hi`, `x ≥ 0` (with `D₄`, `V₄` unbounded). Review
R_A F-2 noted that this contains, besides the branch-and-bound number, three analytic facts (below-shell
`x`-scaling, the radial lemma for unbounded `(D₄, V₄)`, and `Lyap = 0` as a limit). This file states the
certificate **without** them: each field below is a fixed-number fact about the fixed Lean functions
`HJW.hPart` and `hH` (= `Cells.totS_H` at the verifier's sups), on a **compact** piece of the certified shell
`Lyap(x) = hi`, `rad2 x ≤ q*²·hi`, for `0 ≤ α ≤ aup`. The three analytic facts are proved in Lean
(`HJWN/XScale.lean`, `HJWN/Radial*.lean`, `HJWN/Assemble.lean`: `hjwCert_of_N : HJWCertN → HJW.HJWCert`).

**Source** (`s1spec/step3nl_v4c_hjw/out/hjw_export.json`, `bb.py`): `bb.bound_cell(0, aup, Ly, Ly)` parametrises the
shell by `(w, t, tI, u) ∈ [0,1]⁴` and the normalised `(D₄,V₄)`-radius `q ∈ [0, q*]`:
`D₄ = s q c_u/√ε`, `V₄ = s q s_u/√(μ ε_I)`, so `ε D₄² + μ ε_I V₄² = s² q²`, i.e. `rad2 x = q²·Lyap(x)`.
* `HJWBoxBound` is the B&B rate bound `sup (H − (1−δ)(NEG − θ·NEGV))/s² ≤ r₁` (`optionU.r1`, `tail.r1_star`)
  restricted to `q ≤ q*`.
* `HJWRadialTest` is `find_qstar`'s test at `q = q*` (`optionU.qstar`, `tail.qstar` `= 256`):
  `POS/s² ≤ ½ q*²·0.999·(1−δ)(1−θ)(1 − 10⁻¹²)` for all shapes and all `α` of the cell (`L` dropped, so `POS = H`);
  the Lean field uses the weaker factor `(1−δ)(1−θ)/2`.

**Two caveats on provenance** (they concern how the stage evaluated, not what is stated):
1. The B&B evaluated `H` and `NEG` at the outward point `s_hi = nextafter(√Ly_hi) ≥ √hi` (`bb._s_pts`); the fields
   are stated at `Lyap = hi` (the Lean literal, `≤` the double). The two agree by the `x`-scaling monotonicity
   `H/s²` nondecreasing, `NEG/s²` constant — the same fact `HJWN/XScale.lean` proves in Lean.
2. Inside the B&B, `bb.qcut` trims `q` per box using the radial lemma on that box (`HJWN/Radial*.lean` proves the
   lemma in Lean). A rerun of both cells with `qcut` disabled (SCOPE_CERTA §1, optional python stage; **not run**)
   would certify `HJWBoxBound` without that step.

No sorry/axiom.
-/

open Set Real

noncomputable section

namespace CWFlow.Hairclip.HJWN

open CWFlow.Hairclip.EIS CWFlow.Hairclip.E02S CWFlow.Hairclip.Cells CWFlow.Hairclip.HJW

/-- The `(D₄, V₄)`-radius² in the metric of `NEG`: `ε D₄² + μ ε_I V₄²` (`= s² q²` in `bb.py`'s shell coordinates). -/
def rad2 (x : VState) : ℝ := (epsQ : ℝ) * x.D4 ^ 2 + (muQ : ℝ) * (epsIQ : ℝ) * x.V4 ^ 2

/-- Scaling of the unbounded directions only: `(A, B, λD₄, V₀, V₂, λV₄)` (`tail_cert.py` mode `radial`). -/
def radSmul (lam : ℝ) (x : VState) : VState := ⟨x.A, x.B, lam * x.D4, x.V0, x.V2, lam * x.V4⟩

/-- The positive part `H` of the verifier RHS at the state `x` (the verifier's sups). -/
def hH (a : ℝ) (x : VState) : ℝ :=
  let N := normsOfVState x
  totS_H a N (supsV eiC N) (ssetSup e02C eiC N)

/-- A `θ/δ` cell with its certified radial cut `q*` (normalised radius). -/
structure HJWCellQ extends HJWCell where
  qs : ℚ

/-- `rad2` at the radial cut on the shell `Lyap = hi`: `q*²·hi`. -/
def HJWCellQ.Q2 (c : HJWCellQ) : ℝ := (c.qs : ℝ) ^ 2 * (c.hi : ℝ)

/-- **[N] Box bound** on the compact piece `Lyap = hi`, `rad2 ≤ q*²·hi` of the certified shell
(`bb.bound_cell`, `θ = 0.05`, `δ = 0.2`, `L` dropped; rate `r₁`, stated in the weak form `max(r₁, 0)·hi`). -/
def HJWBoxBound (c : HJWCellQ) : Prop :=
  ∀ (a : ℝ) (x : VState), 0 ≤ a → a ≤ (c.aup : ℝ) → x.Nonneg → lyap x = (c.hi : ℝ) → rad2 x ≤ c.Q2 →
    hPart a x ≤ max (c.r1 : ℝ) 0 * (c.hi : ℝ)

/-- **[N] Radial test** at the cut (`bb.find_qstar`): on `Lyap = hi`, `rad2 = q*²·hi`,
`H ≤ ½(1 − δ)(1 − θ)·q*²·hi`. -/
def HJWRadialTest (c : HJWCellQ) : Prop :=
  ∀ (a : ℝ) (x : VState), 0 ≤ a → a ≤ (c.aup : ℝ) → x.Nonneg → lyap x = (c.hi : ℝ) → rad2 x = c.Q2 →
    hH a x ≤ (1 - deltaH) * (1 - thetaH) / 2 * c.Q2

/-- Option U: the radial cut `q*` of the B&B run (`find_qstar`, doubling from 1).
@cert file=s1spec/step3nl_v4c_hjw/out/hjw_export.json key=optionU.qstar raw=256.0 lit=256 dir=exact kind=b -/
def qU : ℚ := 256

/-- Tail anchor: the radial cut `q*` of the B&B run.
@cert file=s1spec/step3nl_v4c_hjw/out/hjw_export.json key=tail.qstar raw=256.0 lit=256 dir=exact kind=b -/
def qT : ℚ := 256

/-- The option-U march cell with its cut (aup, hi, r₁ are `HJW.cellU`'s certified literals). -/
def cellUQ : HJWCellQ := { cellU with qs := qU }
/-- The tail anchor cell with its cut. -/
def cellTQ : HJWCellQ := { cellT with qs := qT }

theorem cellUQ_toHJWCell : cellUQ.toHJWCell = cellU := rfl
theorem cellTQ_toHJWCell : cellTQ.toHJWCell = cellT := rfl

/-- **The pure-numerics H-J-W certificate.** Four fixed-number facts about the fixed functions `HJW.hPart`, `hH`
on compact pieces of the two certified shells (`hjw_export.json` `optionU`, `tail`). Everything else that
`HJW.HJWCert` contains is proved: `HJWN.hjwCert_of_N`. -/
structure HJWCertN : Prop where
  marchBox : HJWBoxBound cellUQ
  marchRad : HJWRadialTest cellUQ
  anchorBox : HJWBoxBound cellTQ
  anchorRad : HJWRadialTest cellTQ

set_option pp.parens true in
#print HJWBoxBound
set_option pp.parens true in
#print HJWRadialTest
set_option pp.parens true in
#print HJWCertN

end CWFlow.Hairclip.HJWN
