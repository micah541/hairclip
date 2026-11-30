#!/usr/bin/env python3
"""Generate SAD1/DivCut.lean: divForm_j_i instantiated with the real cutoff jets (XiJ, epsF, brk).
Usage: nice -n 19 python3 -B gen_divcut.py OUT.lean   (no inputs; pure text generation)."""
import sys
CASES = [(0,0),(0,1),(0,2),(1,0),(1,1),(1,2)]
X3 = {(0,2): "2 * (a 0) * e * (z 0) * (z 1)", (1,2): "2 * (a 0) * e * (z 1) * (z 2)"}
hdr = r'''import CWFlow.Hairclip.SAD1.Xi3
import CWFlow.Hairclip.SAD1.DivAlg

/-!
# WP-23a unit U5/U4 join: the divergence forms with the real cutoff

**Generated** by `writeup/lean_wp/WP23a_L2/tools/gen_divcut.py`. Do not edit.

`Div.divForm_j_i` (`DivAlg.lean`) instantiated with `e = ε = e^{−4s}`, `X = XiJ = (Ξ₀, Ξ₁, Ξ₂, Ξ₃) = (wA, Xi1, Xi2, Xi3)`
(`Cutoff.lean`, `Xi3.lean`), `[lo, hi] = [ln 14, ln 700]`, break set `brk = {ln 14, ln 28, ln 350, ln 700}`.
Every hypothesis of `divForm_j_i` that concerns `ε` or `Ξ` is discharged here:
`Dε = −4ε`, `DΞ_m = Ξ_{m+1}` off `brk` (`m ≤ 2`), continuity of `Ξ_m` (`m ≤ 2`), `Ξ_m = 0` at both ends (`m ≤ 2`),
and the integrability of `T_j_i` (continuous) and of `CZ_j_i` (continuous, plus `Ξ₃ ·` continuous for `i = 2`,
`CZ_j_2 = CZ_j_2(XiC) + Ξ₃ · 2a₀εz_jz_{j+1}`, `czSplit_j_2`).

What remains are the jets `a` (of one coefficient `A_i`) and `z`: `JetOn a 3`, `JetOn z 5` (continuous on the closed
interval up to that order, `D f_k = f_{k+1}` inside). These are stronger than each single case needs (uniform
orders); the jets of U1/U3 supply every order.
-/

open Set Real MeasureTheory

noncomputable section

namespace CWFlow.Hairclip.Step3.SA.D1.Cut

open CWFlow.Hairclip.Step3.SA.D1.Div

/-- The cutoff jets `(Ξ₀, Ξ₁, Ξ₂, Ξ₃)`, `0` beyond. -/
def XiJ : ℕ → ℝ → ℝ
  | 0 => wA
  | 1 => Xi1
  | 2 => Xi2
  | 3 => Xi3
  | _ => fun _ => 0

/-- The continuous jets `(Ξ₀, Ξ₁, Ξ₂)`, `0` beyond (used for the `Ξ₃`-free part of `CZ_j_2`). -/
def XiC : ℕ → ℝ → ℝ
  | 0 => wA
  | 1 => Xi1
  | 2 => Xi2
  | _ => fun _ => 0

/-- `ε = e^{−4s}`. -/
def epsF (s : ℝ) : ℝ := Real.exp (-(4 * s))

/-- Jets on `[lo, hi]` to order `n`: `f_k` continuous on the closed interval for `k ≤ n`, `D f_k = f_{k+1}` inside. -/
def JetOn (f : ℕ → ℝ → ℝ) (n : ℕ) (lo hi : ℝ) : Prop :=
  (∀ k ≤ n, ContinuousOn (f k) (Icc lo hi)) ∧ ∀ k < n, ∀ s ∈ Ioo lo hi, HasDerivAt (f k) (f (k + 1) s) s

theorem hasDerivAt_epsF (s : ℝ) : HasDerivAt epsF (-4 * epsF s) s := by
  have h := ((hasDerivAt_id s).const_mul (-4 : ℝ)).exp
  have e : epsF = fun x => Real.exp (-4 * id x) := by
    funext x; simp only [epsF, id]; congr 1; ring
  rw [e]
  convert h using 1
  simp only [id]; ring

theorem continuous_epsF : Continuous epsF := by unfold epsF; fun_prop

theorem XiJ_hasDerivAt {s : ℝ} (hs : s ∉ brk) : ∀ m < 3, HasDerivAt (XiJ m) (XiJ (m + 1) s) s := by
  intro m hm
  interval_cases m
  · exact hasDerivAt_Xi0 s
  · exact hasDerivAt_Xi1 s
  · exact hasDerivAt_Xi2 hs

theorem XiC_continuous : ∀ m, Continuous (XiC m)
  | 0 => continuous_wA
  | 1 => continuous_Xi1
  | 2 => continuous_Xi2
  | (_ + 3) => continuous_const

theorem XiJ_continuous : ∀ m < 3, Continuous (XiJ m) := by
  intro m hm
  interval_cases m
  · exact continuous_wA
  · exact continuous_Xi1
  · exact continuous_Xi2

theorem XiJ_lo : ∀ m < 3, XiJ m (Real.log 14) = 0 := by
  intro m hm
  interval_cases m
  · exact Xi_end_14.1
  · exact Xi_end_14.2.1
  · exact Xi_end_14.2.2

theorem XiJ_hi : ∀ m < 3, XiJ m (Real.log 700) = 0 := by
  intro m hm
  interval_cases m
  · exact Xi_end_700.1
  · exact Xi_end_700.2.1
  · exact Xi_end_700.2.2

theorem lohi : Real.log 14 ≤ Real.log 700 := log14_lt_log700.le

/-- `Ξ₃ · g` is interval integrable on `[ln 14, ln 700]` for `g` continuous there. -/
theorem Xi3_mul_intervalIntegrable {g : ℝ → ℝ} (hg : ContinuousOn g (Icc (Real.log 14) (Real.log 700))) :
    IntervalIntegrable (fun s => Xi3 s * g s) volume (Real.log 14) (Real.log 700) :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le lohi).2
    ((integrableOn_Xi3 _ _).mul_continuousOn hg isCompact_Icc)

'''
def ctx_lines(ind):
    L = []
    L.append(f"{ind}have := continuous_epsF.continuousOn (s := Icc (Real.log 14) (Real.log 700))")
    for m in range(3):
        L.append(f"{ind}have := (XiJ_continuous {m} (by norm_num)).continuousOn (s := Icc (Real.log 14) (Real.log 700))")
    for r in range(4):
        L.append(f"{ind}have := ha.1 {r} (by norm_num)")
    for k in range(6):
        L.append(f"{ind}have := hz.1 {k} (by norm_num)")
    return L
def ctxC_lines(ind):
    L = []
    for m in range(4):
        L.append(f"{ind}have := (XiC_continuous {m}).continuousOn (s := Icc (Real.log 14) (Real.log 700))")
    return L

out = [hdr]
for (j,i) in CASES:
    n = f"{j}_{i}"
    args = "(epsF s) (fun m => XiJ m s) (fun r => a r s) (fun k => z k s)"
    if (j,i) in X3:
        c = X3[(j,i)]
        out.append(f'''/-- The `Ξ₃`-split of `CZ_{n}`. -/
theorem czSplit_{n} (e : ℝ) (a z : ℕ → ℝ) (s : ℝ) :
    CZ_{n} e (fun m => XiJ m s) a z = CZ_{n} e (fun m => XiC m s) a z + Xi3 s * ({c}) := by
  simp only [CZ_{n}, XiJ, XiC]; ring

''')
    out.append(f'''/-- `T_{n}` with the real cutoff is interval integrable on `[ln 14, ln 700]` (continuous). -/
theorem tInt_{n} {{a z : ℕ → ℝ → ℝ}} (ha : JetOn a 3 (Real.log 14) (Real.log 700))
    (hz : JetOn z 5 (Real.log 14) (Real.log 700)) :
    IntervalIntegrable (fun s => T_{n} {args}) volume (Real.log 14) (Real.log 700) := by
  refine ContinuousOn.intervalIntegrable_of_Icc lohi ?_
  simp only [T_{n}]
''')
    out.append("\n".join(ctx_lines("  ")) + "\n  fun_prop\n\n")
    out.append(f'''/-- **`∫ T_{n} = ∫ CZ_{n}` with the real cutoff** on `[ln 14, ln 700]`. -/
theorem divCut_{n} {{a z : ℕ → ℝ → ℝ}} (ha : JetOn a 3 (Real.log 14) (Real.log 700))
    (hz : JetOn z 5 (Real.log 14) (Real.log 700)) :
    ∫ s in (Real.log 14)..(Real.log 700), T_{n} {args}
      = ∫ s in (Real.log 14)..(Real.log 700), CZ_{n} {args} := by
  refine divForm_{n} lohi brk (fun s hs hb => ⟨hasDerivAt_epsF s, fun m hm => XiJ_hasDerivAt hb m (by omega),
      fun r hr => ha.2 r (by omega) s hs, fun k hk => hz.2 k (by omega) s hs⟩)
    continuous_epsF.continuousOn (fun m hm => (XiJ_continuous m (by omega)).continuousOn)
    (fun r hr => ha.1 r (by omega)) (fun k hk => hz.1 k (by omega)) (fun m hm => XiJ_lo m (by omega))
    (fun m hm => XiJ_hi m (by omega)) (tInt_{n} ha hz) ?_
''')
    if (j,i) in X3:
        c = X3[(j,i)].replace("(a 0)","(a 0 s)").replace("e *","epsF s *")
        for k in range(6):
            c = c.replace(f"(z {k})", f"(z {k} s)")
        out.append(f'''  · have e : (fun s => CZ_{n} {args}) = fun s =>
        CZ_{n} (epsF s) (fun m => XiC m s) (fun r => a r s) (fun k => z k s) + Xi3 s * ({c}) := by
      funext s; exact czSplit_{n} _ _ _ s
    rw [e]
    refine IntervalIntegrable.add (ContinuousOn.intervalIntegrable_of_Icc lohi ?_) (Xi3_mul_intervalIntegrable ?_)
    · simp only [CZ_{n}]
''')
        out.append("\n".join(ctx_lines("      ") + ctxC_lines("      ")) + "\n      fun_prop\n")
        out.append("\n".join(ctx_lines("    ")) + "\n    fun_prop\n\n")
    else:
        out.append(f'''  · refine ContinuousOn.intervalIntegrable_of_Icc lohi ?_
    simp only [CZ_{n}]
''')
        out.append("\n".join(ctx_lines("    ")) + "\n    fun_prop\n\n")
for (j,i) in CASES:
    out.append(f"/-- info: 'CWFlow.Hairclip.Step3.SA.D1.Cut.divCut_{j}_{i}' depends on axioms: [propext, Classical.choice, Quot.sound] -/\n#guard_msgs in #print axioms divCut_{j}_{i}\n")
out.append("\nend CWFlow.Hairclip.Step3.SA.D1.Cut\n")
open(sys.argv[1],"w").write("".join(out))
