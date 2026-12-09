import CWFlow.Hairclip.TipRay.CanonBS

/-!
# TipRay wave 3A, review C-2 (`TAKEOVER/R_W2A/REVIEW_W2A.md` §2.3): joint `(τ, σ)` continuity of the shell objects

For the window bounds of the flux lemma (Minkowski in `L²(S × I)`) the shell quantities along the path must be
measurable in `(τ, σ)`. `Canon.lean` proves continuity in `σ` at fixed `τ`. Here, for a chart `uC` that is `C^∞` on an
open `W ⊇ [τ₁, τ′] × ℝ` (`U1ConclX.W_open`, `u_smooth`, `W_full`) and an amplitude `α` continuous on `[τ₁, τ′]`, with
`ū = uC(τ, ·)`, `α = α(τ)`, continuity on `Ω = [τ₁, τ′] × ℝ` in `(τ, σ)` of:

* `iteratedDeriv k ū (σ)` (every `k`), the remainder jets `wj i` (`i ≤ 4`), every atom of `cv` (`continuousOn_cvJ_atom`);
* `Ek k ∘ setB` and `EA, EB2, EB3, EB4, EQ`, `Ak`, `Bk2`, `Bk3`, `Bk4`, the `U`-term `pExp^k (U(α, σ) − U(α, Y))`, the
  chart `Y`, `Y′` (on any `s ⊆ Ω` where `Y′ ≠ 0`; on the shell `Y′ > 0` by `ShellData`).

`U1ConclX` forms (`*_U1X`), and `alpha_continuousOn_of_sol` (continuity of `α = (P ·).2.2.2` from the modulation
solution clause). Generic over the base space (`continuousOn_eval_gen`, `continuousOn_Ek_gen`).

No sorry/admit/axiom/native_decide; no new fixed-number fact. Records `writeup/lean_wp/TAKEOVER/W3A/`.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.TipRay

open CWFlow.Curve CWFlow.Hairclip Step3 Glue CE U1 U1P

namespace J2

/-! ### Atomised objects over a general base -/

theorem continuousOn_eval_gen {X : Type*} [TopologicalSpace X] {β : Type} (e : CE β) {m : X → β → ℝ}
    {s : Set X} (h : ∀ a, ContinuousOn (fun q => m q a) s) : ContinuousOn (fun q => e.eval (m q)) s := by
  induction e with
  | atom a => exact h a
  | const c => exact continuousOn_const
  | add e f he hf => exact he.add hf
  | mul e f he hf => exact he.mul hf

theorem continuousOn_Ek_gen {X : Type*} [TopologicalSpace X] (k : ℕ) {V : X → BA → ℝ} {s : Set X}
    (hV : ∀ a, ContinuousOn (fun q => V q a) s) (h0 : ∀ q ∈ s, (PJ 0).eval (V q) ≠ 0) :
    ContinuousOn (fun q => Ek k (V q)) s := by
  refine continuousOn_eval_gen (ECE k) (m := fun q => menvOf (V q)) ?_
  intro a
  cases a with
  | Y => exact hV .Y
  | iq => exact continuousOn_const.div (continuousOn_eval_gen (PJ 0) hV) h0
  | N i => exact continuousOn_eval_gen (NJ i) hV
  | P i => exact continuousOn_eval_gen (PJ i) hV

/-! ### The slice jets -/

section joint

variable {W : Set (ℝ × ℝ)} {uC : ℝ × ℝ → ℝ} {α : ℝ → ℝ} {τ₁ τ' : ℝ}

/-- The strip `[τ₁, τ′] × ℝ` in `(τ, σ)`. -/
abbrev Om (τ₁ τ' : ℝ) : Set (ℝ × ℝ) := Icc τ₁ τ' ×ˢ (univ : Set ℝ)

theorem shift_mapsTo (hfull : Om τ₁ τ' ⊆ W) (cs : ℝ) :
    MapsTo (fun q : ℝ × ℝ => (q.1, q.2 + cs)) (Om τ₁ τ') W :=
  fun _ hq => hfull ⟨hq.1, mem_univ _⟩

theorem continuous_shift (cs : ℝ) : Continuous (fun q : ℝ × ℝ => (q.1, q.2 + cs)) :=
  continuous_fst.prodMk (continuous_snd.add continuous_const)

theorem continuous_snd_shift (cs : ℝ) : Continuous (fun q : ℝ × ℝ => q.2 + cs) :=
  continuous_snd.add continuous_const

theorem continuousOn_alpha (hαc : ContinuousOn α (Icc τ₁ τ')) :
    ContinuousOn (fun q : ℝ × ℝ => α q.1) (Om τ₁ τ') :=
  hαc.comp continuous_fst.continuousOn fun _ hq => hq.1

/-- **Joint continuity of the slice derivatives** `(τ, σ) ↦ ū_τ⁽ᵏ⁾(σ + cs)`, every `k`. -/
theorem continuousOn_iteratedDeriv_slice (hW : IsOpen W) (hF : ContDiffOn ℝ ∞ uC W) (hfull : Om τ₁ τ' ⊆ W)
    (cs : ℝ) (k : ℕ) :
    ContinuousOn (fun q : ℝ × ℝ => iteratedDeriv k (fun x => uC (q.1, x)) (q.2 + cs)) (Om τ₁ τ') := by
  refine ((continuousOn_pxk hW hF k).comp (continuous_shift cs).continuousOn (shift_mapsTo hfull cs)).congr ?_
  intro q hq
  exact iteratedDeriv_slice hW hF k q.1 (q.2 + cs) (shift_mapsTo hfull cs hq)

/-- **Joint continuity of the remainder jets** `wj i`, `i ≤ 4`. -/
theorem continuousOn_wjJ (D : SlowData) (hW : IsOpen W) (hF : ContDiffOn ℝ ∞ uC W) (hfull : Om τ₁ τ' ⊆ W)
    (hαc : ContinuousOn α (Icc τ₁ τ')) (cs : ℝ) {i : ℕ} (hi : i ≤ 4) :
    ContinuousOn (fun q : ℝ × ℝ => wj D cs (α q.1) (fun x => uC (q.1, x)) i q.2) (Om τ₁ τ') := by
  have hA := continuousOn_alpha hαc
  have hψ : Continuous (fun q : ℝ × ℝ => iteratedDeriv i D.psi3 (q.2 + cs)) :=
    (continuous_iteratedDeriv_psi3 D hi).comp (continuous_snd_shift cs)
  have hh : Continuous (fun q : ℝ × ℝ => iteratedDeriv i D.h2 (q.2 + cs)) :=
    (continuous_iteratedDeriv_h2 D hi).comp (continuous_snd_shift cs)
  refine (((continuousOn_iteratedDeriv_slice hW hF hfull cs i).sub (hA.mul hψ.continuousOn)).sub
    ((hA.pow 2).mul hh.continuousOn)).congr ?_
  intro q hq
  have hm := shift_mapsTo hfull cs hq
  have hu : ContDiffAt ℝ i (fun x => uC (q.1, x)) (q.2 + cs) :=
    (contDiffAt_slice hW hF hm).of_le (by exact_mod_cast le_top)
  simp only [wj]
  exact Glue.iteratedDeriv_wOf hu (psi3_cd D hi _) (h2_cd D hi _)

/-- The base jet along the chart, as a function of `(τ, σ)`. -/
def cvJ (S : Shrinker) (D : SlowData) (cs : ℝ) (α : ℝ → ℝ) (uC : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : BA → ℝ :=
  cv S D cs (α q.1) (fun x => uC (q.1, x)) q.2

theorem continuousOn_u0J (D : SlowData) (hαc : ContinuousOn α (Icc τ₁ τ')) (cs : ℝ) :
    ContinuousOn (fun q : ℝ × ℝ => u0 D (α q.1) (q.2 + cs)) (Om τ₁ τ') := by
  have hA := continuousOn_alpha hαc
  exact (hA.mul (D.psi3_contDiff.continuous.comp (continuous_snd_shift cs)).continuousOn).add
    ((hA.pow 2).mul (D.h2_contDiff.continuous.comp (continuous_snd_shift cs)).continuousOn)

theorem continuousOn_PjJ (D : SlowData) (hαc : ContinuousOn α (Icc τ₁ τ')) (cs : ℝ) {j : ℕ} (hj : j ≤ 3) :
    ContinuousOn (fun q : ℝ × ℝ => Pj D (α q.1) j (q.2 + cs)) (Om τ₁ τ') := by
  have hA := continuousOn_alpha hαc
  exact (hA.mul ((continuous_iteratedDeriv_psi3 D (by omega)).comp (continuous_snd_shift cs)).continuousOn).add
    ((hA.pow 2).mul ((continuous_iteratedDeriv_h2 D (by omega)).comp (continuous_snd_shift cs)).continuousOn)

/-- **Joint continuity of every atom of the base jet** `cv`. -/
theorem continuousOn_cvJ_atom (S : Shrinker) (D : SlowData) (hW : IsOpen W) (hF : ContDiffOn ℝ ∞ uC W)
    (hfull : Om τ₁ τ' ⊆ W) (hαc : ContinuousOn α (Icc τ₁ τ')) (cs : ℝ) (a : BA) :
    ContinuousOn (fun q => cvJ S D cs α uC q a) (Om τ₁ τ') := by
  have hsh := continuous_snd_shift cs
  have w0 := continuousOn_wjJ D hW hF hfull hαc cs (i := 0) (by norm_num)
  have hu0 := continuousOn_u0J D hαc cs
  cases a with
  | Y =>
    exact ((contDiff_rayY_comp S S.smooth).continuous.comp hsh).continuousOn.sub
      ((w0.add hu0).mul ((contDiff_rayH_comp S S.contDiff_T).continuous.comp hsh).continuousOn)
  | rY => exact ((contDiff_rayY_comp S S.contDiff_T).continuous.comp hsh).continuousOn
  | rH => exact ((contDiff_rayH_comp S S.contDiff_T).continuous.comp hsh).continuousOn
  | u => exact w0.add hu0
  | k i =>
    exact (((GraphOp.Fr.contDiff_k S).continuous_iteratedDeriv i (by exact_mod_cast le_top)).comp hsh).continuousOn
  | b i =>
    rcases i with _ | _ | i
    · exact (continuousOn_wjJ D hW hF hfull hαc cs (i := 1) (by norm_num)).add
        (continuousOn_PjJ D hαc cs (j := 0) (by norm_num))
    · exact (continuousOn_wjJ D hW hF hfull hαc cs (i := 2) (by norm_num)).add
        (continuousOn_PjJ D hαc cs (j := 1) (by norm_num))
    · exact continuousOn_const

theorem continuousOn_setB_cvJ_atom (S : Shrinker) (D : SlowData) (hW : IsOpen W) (hF : ContDiffOn ℝ ∞ uC W)
    (hfull : Om τ₁ τ' ⊆ W) (hαc : ContinuousOn α (Icc τ₁ τ')) (cs t2 t3 t4 : ℝ) (a : BA) :
    ContinuousOn (fun q => setB (cvJ S D cs α uC q) t2 t3 t4 a) (Om τ₁ τ') := by
  have C := continuousOn_cvJ_atom S D hW hF hfull hαc cs
  cases a with
  | Y => exact C .Y
  | rY => exact C .rY
  | rH => exact C .rH
  | u => exact C .u
  | k i => exact C (.k i)
  | b i =>
    rcases i with _ | _ | _ | _ | _ | i
    · exact C (.b 0)
    · exact C (.b 1)
    · exact continuousOn_const
    · exact continuousOn_const
    · exact continuousOn_const
    · exact C (.b (i + 5))

/-- **Joint continuity of `Ek k ∘ setB`** on any `s ⊆ Ω` where `Y′ = (PJ 0)(cv) ≠ 0`. -/
theorem continuousOn_Ek_setB_cvJ (S : Shrinker) (D : SlowData) (hW : IsOpen W) (hF : ContDiffOn ℝ ∞ uC W)
    (hfull : Om τ₁ τ' ⊆ W) (hαc : ContinuousOn α (Icc τ₁ τ')) (cs : ℝ) (k : ℕ) (t2 t3 t4 : ℝ)
    {s : Set (ℝ × ℝ)} (hs : s ⊆ Om τ₁ τ') (hP : ∀ q ∈ s, (PJ 0).eval (cvJ S D cs α uC q) ≠ 0) :
    ContinuousOn (fun q => Ek k (setB (cvJ S D cs α uC q) t2 t3 t4)) s :=
  continuousOn_Ek_gen k (fun a => (continuousOn_setB_cvJ_atom S D hW hF hfull hαc cs t2 t3 t4 a).mono hs)
    (fun q hq => by rw [PJ_setB_0]; exact hP q hq)

/-- **Joint continuity of the shell coefficient functions** `Ak` (with the `U`-term), `Bk2`, `Bk3`, `Bk4`, `EQ`
(`k ≤ 4`), and of `EA`, `EB2`, `EB3`, `EB4`, on any `s ⊆ Ω` where `Y′ ≠ 0`. -/
theorem continuousOn_coef_cvJ (S : Shrinker) (D : SlowData) (hW : IsOpen W) (hF : ContDiffOn ℝ ∞ uC W)
    (hfull : Om τ₁ τ' ⊆ W) (hαc : ContinuousOn α (Icc τ₁ τ')) (cs : ℝ) {k : ℕ} (hk : k ≤ 4)
    {s : Set (ℝ × ℝ)} (hs : s ⊆ Om τ₁ τ') (hP : ∀ q ∈ s, (PJ 0).eval (cvJ S D cs α uC q) ≠ 0) :
    ContinuousOn (fun q => EA k (cvJ S D cs α uC q)) s ∧
    ContinuousOn (fun q => EB2 k (cvJ S D cs α uC q)) s ∧
    ContinuousOn (fun q => EB3 k (cvJ S D cs α uC q)) s ∧
    ContinuousOn (fun q => EB4 k (cvJ S D cs α uC q)) s ∧
    ContinuousOn (fun q => EQ k (cvJ S D cs α uC q)) s ∧
    ContinuousOn (fun q => Ak k q.2 (cvJ S D cs α uC q)
      + pExp ^ k * (Uprof (α q.1) q.2 - Uprof (α q.1) (cvJ S D cs α uC q .Y))) s ∧
    ContinuousOn (fun q => Bk2 k q.2 (cvJ S D cs α uC q)) s ∧
    ContinuousOn (fun q => Bk3 k q.2 (cvJ S D cs α uC q)) s ∧
    ContinuousOn (fun q => Bk4 k q.2 (cvJ S D cs α uC q)) s := by
  have E := fun t2 t3 t4 => continuousOn_Ek_setB_cvJ S D hW hF hfull hαc cs k t2 t3 t4 hs hP
  have hEA : ContinuousOn (fun q => EA k (cvJ S D cs α uC q)) s := E 0 0 0
  have hEB2 : ContinuousOn (fun q => EB2 k (cvJ S D cs α uC q)) s := ((E 1 0 0).sub (E (-1) 0 0)).div_const 2
  have hEB3 : ContinuousOn (fun q => EB3 k (cvJ S D cs α uC q)) s := (E 0 1 0).sub (E 0 0 0)
  have hEB4 : ContinuousOn (fun q => EB4 k (cvJ S D cs α uC q)) s := (E 0 0 1).sub (E 0 0 0)
  have hEQ : ContinuousOn (fun q => EQ k (cvJ S D cs α uC q)) s :=
    (((E 1 0 0).add (E (-1) 0 0)).div_const 2).sub (E 0 0 0)
  have hσ : ContinuousOn (fun q : ℝ × ℝ => q.2) s := continuous_snd.continuousOn
  have hb0 := (continuousOn_cvJ_atom S D hW hF hfull hαc cs (.b 0)).mono hs
  have hb1 := (continuousOn_cvJ_atom S D hW hF hfull hαc cs (.b 1)).mono hs
  have hDat : ContinuousOn (fun q : ℝ × ℝ =>
      ChartSys.Dat k q.2 (fun m => setB (cvJ S D cs α uC q) 0 0 0 (.b m))) s := by
    interval_cases k <;> simp only [ChartSys.Dat, setB_b0, setB_b1, setB_b2, setB_b3, setB_b4]
    · exact hb0
    · exact hσ.mul hb1
    · exact (hσ.mul hb1).add ((hσ.pow 2).mul continuousOn_const)
    · exact ((hσ.mul hb1).add ((continuousOn_const.mul (hσ.pow 2)).mul
        continuousOn_const)).add ((hσ.pow 3).mul continuousOn_const)
    · exact (((hσ.mul hb1).add ((continuousOn_const.mul (hσ.pow 2)).mul
        continuousOn_const)).add ((continuousOn_const.mul (hσ.pow 3)).mul continuousOn_const)).add
        ((hσ.pow 4).mul continuousOn_const)
  have hA : ContinuousOn (fun q : ℝ × ℝ => α q.1) s := (continuousOn_alpha hαc).mono hs
  have hrp : Continuous (fun y : ℝ => y ^ pExp) := Real.continuous_rpow_const (by norm_num [pExp])
  have hY := (continuousOn_cvJ_atom S D hW hF hfull hαc cs .Y).mono hs
  have hU1 : ContinuousOn (fun q : ℝ × ℝ => Uprof (α q.1) q.2) s := by
    simp only [Uprof]; exact (continuousOn_const.mul hA).mul (hrp.comp continuous_snd).continuousOn
  have hU2 : ContinuousOn (fun q : ℝ × ℝ => Uprof (α q.1) (cvJ S D cs α uC q .Y)) s := by
    simp only [Uprof]; exact (continuousOn_const.mul hA).mul (hrp.comp_continuousOn hY)
  refine ⟨hEA, hEB2, hEB3, hEB4, hEQ, ?_, ?_, ?_, ?_⟩
  · exact (hEA.sub hDat).add (continuousOn_const.mul (hU1.sub hU2))
  · exact hEB2.sub (continuousOn_const.mul (hσ.pow 2))
  · exact hEB3.sub (continuousOn_const.mul (hσ.pow 3))
  · exact hEB4.sub (continuousOn_const.mul (hσ.pow 4))

/-- **Joint continuity of the chart `Y`, `Y′`** along the slices. -/
theorem continuousOn_chartW_YdY (S : Shrinker) (D : SlowData) (hW : IsOpen W) (hF : ContDiffOn ℝ ∞ uC W)
    (hfull : Om τ₁ τ' ⊆ W) (hαc : ContinuousOn α (Icc τ₁ τ')) (cs : ℝ) :
    ContinuousOn (fun q : ℝ × ℝ => (chartW S D cs (α q.1) (fun x => uC (q.1, x))).Y q.2) (Om τ₁ τ') ∧
    ContinuousOn (fun q : ℝ × ℝ => (chartW S D cs (α q.1) (fun x => uC (q.1, x))).dY q.2) (Om τ₁ τ') := by
  have hsl : ∀ q ∈ Om τ₁ τ', ContDiff ℝ ∞ (fun x => uC (q.1, x)) := fun q hq =>
    contDiff_iff_contDiffAt.2 fun x => contDiffAt_slice hW hF (hfull ⟨hq.1, mem_univ x⟩)
  constructor
  · refine (continuousOn_cvJ_atom S D hW hF hfull hαc cs .Y).congr fun q hq => ?_
    exact chartW_Y S D (hsl q hq) q.2
  · refine (continuousOn_eval_gen (PJ 0) (continuousOn_cvJ_atom S D hW hF hfull hαc cs)).congr fun q hq => ?_
    exact chartW_dY S D (hsl q hq) q.2

end joint

/-! ### `U1ConclX` forms -/

section U1X

variable {S : Shrinker} {D : SlowData5} {γ : ℝ × ℝ → ℂ} {θtip : ℝ} {Aa Ab Aβ : P4 → ℝ}
  {t lam xi α : ℝ → ℝ} {τ₁ τ' : ℝ} {W : Set (ℝ × ℝ)} {uC : ℝ × ℝ → ℝ}

theorem continuousOn_cvJ_atom_U1X (hU : U1ConclX S D γ θtip Aa Ab Aβ t lam xi α τ₁ τ' W uC)
    (hαc : ContinuousOn α (Icc τ₁ τ')) (cs : ℝ) (a : BA) :
    ContinuousOn (fun q => cvJ S D.toSlowData cs α uC q a) (Om τ₁ τ') :=
  continuousOn_cvJ_atom S D.toSlowData hU.W_open hU.u_smooth hU.W_full hαc cs a

theorem continuousOn_coef_cvJ_U1X (hU : U1ConclX S D γ θtip Aa Ab Aβ t lam xi α τ₁ τ' W uC)
    (hαc : ContinuousOn α (Icc τ₁ τ')) (cs : ℝ) {k : ℕ} (hk : k ≤ 4) {s : Set (ℝ × ℝ)} (hs : s ⊆ Om τ₁ τ')
    (hP : ∀ q ∈ s, (PJ 0).eval (cvJ S D.toSlowData cs α uC q) ≠ 0) :
    ContinuousOn (fun q => EA k (cvJ S D.toSlowData cs α uC q)) s ∧
    ContinuousOn (fun q => EB2 k (cvJ S D.toSlowData cs α uC q)) s ∧
    ContinuousOn (fun q => EB3 k (cvJ S D.toSlowData cs α uC q)) s ∧
    ContinuousOn (fun q => EB4 k (cvJ S D.toSlowData cs α uC q)) s ∧
    ContinuousOn (fun q => EQ k (cvJ S D.toSlowData cs α uC q)) s ∧
    ContinuousOn (fun q => Ak k q.2 (cvJ S D.toSlowData cs α uC q)
      + pExp ^ k * (Uprof (α q.1) q.2 - Uprof (α q.1) (cvJ S D.toSlowData cs α uC q .Y))) s ∧
    ContinuousOn (fun q => Bk2 k q.2 (cvJ S D.toSlowData cs α uC q)) s ∧
    ContinuousOn (fun q => Bk3 k q.2 (cvJ S D.toSlowData cs α uC q)) s ∧
    ContinuousOn (fun q => Bk4 k q.2 (cvJ S D.toSlowData cs α uC q)) s :=
  continuousOn_coef_cvJ S D.toSlowData hU.W_open hU.u_smooth hU.W_full hαc cs hk hs hP

theorem continuousOn_iteratedDeriv_slice_U1X (hU : U1ConclX S D γ θtip Aa Ab Aβ t lam xi α τ₁ τ' W uC)
    (cs : ℝ) (k : ℕ) :
    ContinuousOn (fun q : ℝ × ℝ => iteratedDeriv k (fun x => uC (q.1, x)) (q.2 + cs)) (Om τ₁ τ') :=
  continuousOn_iteratedDeriv_slice hU.W_open hU.u_smooth hU.W_full cs k

theorem continuousOn_chartW_YdY_U1X (hU : U1ConclX S D γ θtip Aa Ab Aβ t lam xi α τ₁ τ' W uC)
    (hαc : ContinuousOn α (Icc τ₁ τ')) (cs : ℝ) :
    ContinuousOn (fun q : ℝ × ℝ => (chartW S D.toSlowData cs (α q.1) (fun x => uC (q.1, x))).Y q.2)
      (Om τ₁ τ') ∧
    ContinuousOn (fun q : ℝ × ℝ => (chartW S D.toSlowData cs (α q.1) (fun x => uC (q.1, x))).dY q.2)
      (Om τ₁ τ') :=
  continuousOn_chartW_YdY S D.toSlowData hU.W_open hU.u_smooth hU.W_full hαc cs

end U1X

/-- **`α = (P ·).2.2.2` is continuous on a window** of the modulation solution clause. -/
theorem alpha_continuousOn_of_sol {S : Shrinker} {D : SlowData} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θtip τ₁ σ : ℝ}
    {P : ℝ → P4}
    (hsol : ∀ τ ∈ Icc τ₁ σ, P τ ∈ OMod S D I γ θtip ∧
      HasDerivWithinAt P (modField S D γ θtip (P τ)) (Ici τ₁) τ) :
    ContinuousOn (fun τ => (P τ).2.2.2) (Icc τ₁ σ) := fun τ hτ =>
  (continuous_snd.comp (continuous_snd.comp continuous_snd)).continuousAt.comp_continuousWithinAt
    (((hsol τ hτ).2.continuousWithinAt).mono Icc_subset_Ici_self)

end J2

/-! ### Axiom checks -/

/-- info: 'CWFlow.Hairclip.TipRay.J2.continuousOn_wjJ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms J2.continuousOn_wjJ

/-- info: 'CWFlow.Hairclip.TipRay.J2.continuousOn_cvJ_atom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms J2.continuousOn_cvJ_atom

/-- info: 'CWFlow.Hairclip.TipRay.J2.continuousOn_coef_cvJ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms J2.continuousOn_coef_cvJ

/-- info: 'CWFlow.Hairclip.TipRay.J2.continuousOn_chartW_YdY' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms J2.continuousOn_chartW_YdY

/-- info: 'CWFlow.Hairclip.TipRay.J2.continuousOn_coef_cvJ_U1X' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms J2.continuousOn_coef_cvJ_U1X

/-- info: 'CWFlow.Hairclip.TipRay.J2.alpha_continuousOn_of_sol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms J2.alpha_continuousOn_of_sol

end CWFlow.Hairclip.TipRay
