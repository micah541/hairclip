import CWFlow.Hairclip.LemmaU.QLinkOuter

/-!
# REDUX2: closed form of the logarithmic derivatives of the Lemma U weights

`f(s) = W(s − a)(1 + g e^{−4s}) φ(s)`. With `W = (A + 1 + B)⁻¹`, `P = AW`, `Q = BW`, `R = g e^{−4s}/(1 + g e^{−4s})`, `F = K_b e^{−s}`:
`f'/f = 4(P − Q) − 4R − F` and `P, Q, R, F` satisfy an autonomous system, so `f^{(k)}/f`, `k ≤ 3`, are polynomials in `P, Q, R, F`.
The same for the square of a cutoff `h(s)` given by three derivatives. This replaces the symbolic step of the programs (`id_kernel.py`).
-/

open Set Filter Topology

noncomputable section

namespace CWFlow.Hairclip.Redux2
open CWFlow.Hairclip.Step3 CWFlow.Hairclip.Step3.LemmaU CWFlow.Hairclip.Step3.LemmaU.NumUHair

/-! ### The system -/

def r1 (P Q R F : ℝ) : ℝ := 4 * (P - Q) - 4 * R - F
def rP (P Q : ℝ) : ℝ := P * (4 * (P - Q) - 4)
def rQ (P Q : ℝ) : ℝ := Q * (4 * (P - Q) + 4)
def rR (R : ℝ) : ℝ := R * (4 * R - 4)
def r1d (P Q R F : ℝ) : ℝ := 4 * (rP P Q - rQ P Q) - 4 * rR R + F
def rPd (P Q : ℝ) : ℝ := rP P Q * (4 * (P - Q) - 4) + P * (4 * (rP P Q - rQ P Q))
def rQd (P Q : ℝ) : ℝ := rQ P Q * (4 * (P - Q) + 4) + Q * (4 * (rP P Q - rQ P Q))
def rRd (R : ℝ) : ℝ := rR R * (4 * R - 4) + R * (4 * rR R)
def r1dd (P Q R F : ℝ) : ℝ := 4 * (rPd P Q - rQd P Q) - 4 * rRd R - F
def r2 (P Q R F : ℝ) : ℝ := r1d P Q R F + r1 P Q R F ^ 2
def r3 (P Q R F : ℝ) : ℝ := r1dd P Q R F + 3 * r1 P Q R F * r1d P Q R F + r1 P Q R F ^ 3

/-- `f^{(k)}/f`, `k ≤ 3`. -/
def rk (k : ℕ) (P Q R F : ℝ) : ℝ :=
  match k with
  | 0 => 1
  | 1 => r1 P Q R F
  | 2 => r2 P Q R F
  | 3 => r3 P Q R F
  | _ => 0

structure LSys (f P Q R F : ℝ → ℝ) : Prop where
  df : ∀ s, HasDerivAt f (f s * r1 (P s) (Q s) (R s) (F s)) s
  dP : ∀ s, HasDerivAt P (rP (P s) (Q s)) s
  dQ : ∀ s, HasDerivAt Q (rQ (P s) (Q s)) s
  dR : ∀ s, HasDerivAt R (rR (R s)) s
  dF : ∀ s, HasDerivAt F (-F s) s

variable {f P Q R F : ℝ → ℝ}

theorem LSys.d1 (h : LSys f P Q R F) (s : ℝ) :
    HasDerivAt (fun s => r1 (P s) (Q s) (R s) (F s)) (r1d (P s) (Q s) (R s) (F s)) s := by
  have := ((((h.dP s).sub (h.dQ s)).const_mul 4).sub ((h.dR s).const_mul 4)).sub (h.dF s)
  exact this.congr_deriv (by unfold r1d; ring)

theorem LSys.d2 (h : LSys f P Q R F) (s : ℝ) :
    HasDerivAt (fun s => r1d (P s) (Q s) (R s) (F s)) (r1dd (P s) (Q s) (R s) (F s)) s := by
  have d := ((h.dP s).sub (h.dQ s)).const_mul 4
  have p := (h.dP s).mul (d.sub_const 4)
  have q := (h.dQ s).mul (d.add_const 4)
  have r := (h.dR s).mul (((h.dR s).const_mul 4).sub_const 4)
  have := (((p.sub q).const_mul 4).sub (r.const_mul 4)).add (h.dF s)
  exact this.congr_deriv (by simp only [r1dd, rPd, rQd, rRd, Pi.sub_apply]; ring)

theorem LSys.iter1 (h : LSys f P Q R F) : iteratedDeriv 1 f = fun s => f s * r1 (P s) (Q s) (R s) (F s) := by
  rw [iteratedDeriv_one]; exact funext fun s => (h.df s).deriv

theorem LSys.iter2 (h : LSys f P Q R F) : iteratedDeriv 2 f = fun s => f s * r2 (P s) (Q s) (R s) (F s) := by
  rw [iteratedDeriv_succ, h.iter1]
  exact funext fun s => ((h.df s).mul (h.d1 s)).deriv.trans (by unfold r2; ring)

theorem LSys.iter3 (h : LSys f P Q R F) : iteratedDeriv 3 f = fun s => f s * r3 (P s) (Q s) (R s) (F s) := by
  rw [iteratedDeriv_succ, h.iter2]
  exact funext fun s => ((h.df s).mul ((h.d2 s).add ((h.d1 s).pow 2))).deriv.trans (by
    simp only [r3, r2, Pi.add_apply, Pi.pow_apply]; push_cast; ring)

theorem LSys.iter (h : LSys f P Q R F) {k : ℕ} (hk : k ≤ 3) (s : ℝ) :
    iteratedDeriv k f s = f s * rk k (P s) (Q s) (R s) (F s) := by
  interval_cases k
  · simp [rk]
  · rw [h.iter1]; rfl
  · rw [h.iter2]; rfl
  · rw [h.iter3]; rfl

theorem LSys.ratio (h : LSys f P Q R F) {k : ℕ} (hk : k ≤ 3) {s : ℝ} (h0 : f s ≠ 0) :
    iteratedDeriv k f s / f s = rk k (P s) (Q s) (R s) (F s) := by
  rw [h.iter hk, mul_div_cancel_left₀ _ h0]

/-- `Ξ = e^{−4s} f`: first and second logarithmic derivative. -/
theorem LSys.xi (h : LSys f P Q R F) (s : ℝ) :
    deriv (fun s => Real.exp (-(4 * s)) * f s) s = Real.exp (-(4 * s)) * f s * (r1 (P s) (Q s) (R s) (F s) - 4) ∧
      iteratedDeriv 2 (fun s => Real.exp (-(4 * s)) * f s) s
        = Real.exp (-(4 * s)) * f s * (r2 (P s) (Q s) (R s) (F s) - 8 * r1 (P s) (Q s) (R s) (F s) + 16) := by
  have e : ∀ s : ℝ, HasDerivAt (fun s => Real.exp (-(4 * s))) (Real.exp (-(4 * s)) * -4) s := fun s =>
    ((((hasDerivAt_id s).const_mul 4).neg).exp).congr_deriv (by simp)
  have a : ∀ s, HasDerivAt (fun s => Real.exp (-(4 * s)) * f s) (Real.exp (-(4 * s)) * f s * (r1 (P s) (Q s) (R s) (F s) - 4)) s :=
    fun s => ((e s).mul (h.df s)).congr_deriv (by ring)
  refine ⟨(a s).deriv, ?_⟩
  rw [iteratedDeriv_succ, iteratedDeriv_one, show deriv (fun s => Real.exp (-(4 * s)) * f s) = _ from funext fun s => (a s).deriv]
  exact ((a s).mul ((h.d1 s).sub_const 4)).deriv.trans (by unfold r2; ring)

/-! ### The weights -/

def wA (a s : ℝ) : ℝ := Real.exp (-(4 * (s - a + 3 / 10)))
def wB (a s : ℝ) : ℝ := Real.exp (4 * (s - a - ell1 - 3 / 10))
def wP (a s : ℝ) : ℝ := wA a s / (wA a s + 1 + wB a s)
def wQ (a s : ℝ) : ℝ := wB a s / (wA a s + 1 + wB a s)
def wR (g s : ℝ) : ℝ := g * Real.exp (-(4 * s)) / (1 + g * Real.exp (-(4 * s)))
def wF (s : ℝ) : ℝ := Kb * Real.exp (-s)

theorem lsys_W (a : ℝ) {g : ℝ} (hg : 0 ≤ g) :
    LSys (fun s => WU (s - a) * (1 + g * Real.exp (-(4 * s))) * phiU s) (wP a) (wQ a) (wR g) wF ∧
      LSys (fun s => WU (s - a) * (1 + g * Real.exp (-(4 * s)))) (wP a) (wQ a) (wR g) fun _ => 0 := by
  have hA : ∀ s, HasDerivAt (wA a) (wA a s * -4) s := fun s =>
    (((((hasDerivAt_id s).sub_const a).add_const (3 / 10)).const_mul 4).neg.exp).congr_deriv (by simp [wA])
  have hB : ∀ s, HasDerivAt (wB a) (wB a s * 4) s := fun s =>
    ((((((hasDerivAt_id s).sub_const a).sub_const ell1).sub_const (3 / 10)).const_mul 4).exp).congr_deriv (by simp [wB])
  have hE : ∀ s : ℝ, HasDerivAt (fun s => Real.exp (-(4 * s))) (Real.exp (-(4 * s)) * -4) s := fun s =>
    ((((hasDerivAt_id s).const_mul 4).neg).exp).congr_deriv (by simp)
  have pA : ∀ s, 0 < wA a s := fun s => Real.exp_pos _
  have pB : ∀ s, 0 < wB a s := fun s => Real.exp_pos _
  have pE : ∀ s : ℝ, 0 < Real.exp (-(4 * s)) := fun s => Real.exp_pos _
  have hD : ∀ s, HasDerivAt (fun s => wA a s + 1 + wB a s) (wA a s * -4 + wB a s * 4) s := fun s => ((hA s).add_const 1).add (hB s)
  have hF : ∀ s, HasDerivAt wF (-wF s) s := fun s =>
    (((hasDerivAt_id s).neg.exp).const_mul Kb).congr_deriv (by simp [wF])
  have n1 : ∀ s, wA a s + 1 + wB a s ≠ 0 := fun s => by have := pA s; have := pB s; positivity
  have n2 : ∀ s, 1 + g * Real.exp (-(4 * s)) ≠ 0 := fun s => by have := pE s; positivity
  have hP : ∀ s, HasDerivAt (wP a) (rP (wP a s) (wQ a s)) s := fun s =>
    ((hA s).div (hD s) (n1 s)).congr_deriv (by have := n1 s; unfold rP wP wQ; field_simp; ring)
  have hQ : ∀ s, HasDerivAt (wQ a) (rQ (wP a s) (wQ a s)) s := fun s =>
    ((hB s).div (hD s) (n1 s)).congr_deriv (by have := n1 s; unfold rQ wP wQ; field_simp; ring)
  have hR : ∀ s, HasDerivAt (wR g) (rR (wR g s)) s := fun s =>
    (((hE s).const_mul g).div (((hE s).const_mul g).const_add 1) (n2 s)).congr_deriv (by
      have := n2 s; unfold rR wR; field_simp; ring)
  have eW : ∀ s, WU (s - a) = (wA a s + 1 + wB a s)⁻¹ := fun s => rfl
  have hW : ∀ s, HasDerivAt (fun s => WU (s - a)) (WU (s - a) * (4 * (wP a s - wQ a s))) s := fun s => by
    simp only [eW]
    exact ((hD s).inv (n1 s)).congr_deriv (by have := n1 s; unfold wP wQ; field_simp; ring)
  have hG : ∀ s, HasDerivAt (fun s => 1 + g * Real.exp (-(4 * s))) ((1 + g * Real.exp (-(4 * s))) * (-4 * wR g s)) s := fun s =>
    (((hE s).const_mul g).const_add 1).congr_deriv (by have := n2 s; unfold wR; field_simp)
  have hφ : ∀ s, HasDerivAt phiU (phiU s * -wF s) s := fun s => ((hF s).exp).congr_deriv (by rfl)
  exact ⟨⟨fun s => (((hW s).mul (hG s)).mul (hφ s)).congr_deriv (by simp only [r1, Pi.mul_apply]; ring), hP, hQ, hR, hF⟩,
    ⟨fun s => ((hW s).mul (hG s)).congr_deriv (by unfold r1; ring), hP, hQ, hR, fun s => (hasDerivAt_const s (0 : ℝ)).congr_deriv (by simp)⟩⟩

/-! ### Squares of cutoffs -/

/-- `h`, `h'`, `h''`, `h'''`. -/
structure CutJ (h h1 h2 h3 : ℝ → ℝ) : Prop where
  d0 : ∀ s, HasDerivAt h (h1 s) s
  d1 : ∀ s, HasDerivAt h1 (h2 s) s
  d2 : ∀ s, HasDerivAt h2 (h3 s) s

/-- `(h²)^{(l)}` from the four values. -/
def sqk (l : ℕ) (a b c d : ℝ) : ℝ :=
  match l with
  | 0 => a ^ 2
  | 1 => 2 * a * b
  | 2 => 2 * (b ^ 2 + a * c)
  | 3 => 2 * (3 * b * c + a * d)
  | _ => 0

variable {h h1 h2 h3 : ℝ → ℝ}

theorem CutJ.sq (H : CutJ h h1 h2 h3) {l : ℕ} (hl : l ≤ 3) (s : ℝ) :
    iteratedDeriv l (fun s => h s ^ 2) s = sqk l (h s) (h1 s) (h2 s) (h3 s) := by
  have a : ∀ s, HasDerivAt (fun s => h s ^ 2) (sqk 1 (h s) (h1 s) (h2 s) (h3 s)) s := fun s =>
    ((H.d0 s).pow 2).congr_deriv (by simp [sqk])
  have b : ∀ s, HasDerivAt (fun s => sqk 1 (h s) (h1 s) (h2 s) (h3 s)) (sqk 2 (h s) (h1 s) (h2 s) (h3 s)) s := fun s =>
    (((H.d0 s).const_mul 2).mul (H.d1 s)).congr_deriv (by simp only [sqk]; ring)
  have c : ∀ s, HasDerivAt (fun s => sqk 2 (h s) (h1 s) (h2 s) (h3 s)) (sqk 3 (h s) (h1 s) (h2 s) (h3 s)) s := fun s =>
    ((((H.d1 s).pow 2).add ((H.d0 s).mul (H.d2 s))).const_mul 2).congr_deriv (by simp only [sqk]; push_cast; ring)
  have e1 : iteratedDeriv 1 (fun s => h s ^ 2) = fun s => sqk 1 (h s) (h1 s) (h2 s) (h3 s) := by
    rw [iteratedDeriv_one]; exact funext fun s => (a s).deriv
  have e2 : iteratedDeriv 2 (fun s => h s ^ 2) = fun s => sqk 2 (h s) (h1 s) (h2 s) (h3 s) := by
    rw [iteratedDeriv_succ, e1]; exact funext fun s => (b s).deriv
  have e3 : iteratedDeriv 3 (fun s => h s ^ 2) = fun s => sqk 3 (h s) (h1 s) (h2 s) (h3 s) := by
    rw [iteratedDeriv_succ, e2]; exact funext fun s => (c s).deriv
  interval_cases l
  · simp [sqk]
  · rw [e1]
  · rw [e2]
  · rw [e3]

def uS2 (t : ℝ) : ℝ := 60 * t - 180 * t ^ 2 + 120 * t ^ 3
def uS3 (t : ℝ) : ℝ := 60 - 360 * t + 360 * t ^ 2

/-- The polynomial step in the variable `(s − c)/l`. -/
theorem cutJ_step (c l : ℝ) : CutJ (fun s => uS ((s - c) / l)) (fun s => uS1 ((s - c) / l) / l) (fun s => uS2 ((s - c) / l) / l ^ 2)
    (fun s => uS3 ((s - c) / l) / l ^ 3) := by
  have hx : ∀ s, HasDerivAt (fun s => (s - c) / l) (1 / l) s := fun s => ((hasDerivAt_id s).sub_const c).div_const l
  have p : ∀ (n : ℕ) (s : ℝ), HasDerivAt (fun s => ((s - c) / l) ^ n) ((n : ℝ) * ((s - c) / l) ^ (n - 1) * (1 / l)) s := fun n s => (hx s).pow n
  refine ⟨fun s => ?_, fun s => ?_, fun s => ?_⟩
  · exact ((((p 3 s).const_mul 10).sub ((p 4 s).const_mul 15)).add ((p 5 s).const_mul 6)).congr_deriv (by unfold uS1; push_cast; ring)
  · exact (((((p 2 s).const_mul 30).sub ((p 3 s).const_mul 60)).add ((p 4 s).const_mul 30)).div_const l).congr_deriv (by
      unfold uS2; push_cast; ring)
  · exact (((((hx s).const_mul 60).sub ((p 2 s).const_mul 180)).add ((p 3 s).const_mul 120)).div_const (l ^ 2)).congr_deriv (by
      unfold uS3; push_cast; ring)

theorem CutJ.oneSub (H : CutJ h h1 h2 h3) : CutJ (fun s => 1 - h s) (fun s => -h1 s) (fun s => -h2 s) (fun s => -h3 s) :=
  ⟨fun s => ((H.d0 s).const_sub 1), fun s => (H.d1 s).neg, fun s => (H.d2 s).neg⟩

theorem CutJ.iter2 (H : CutJ h h1 h2 h3) (s : ℝ) : deriv h s = h1 s ∧ iteratedDeriv 2 h s = h2 s := by
  refine ⟨(H.d0 s).deriv, ?_⟩
  rw [iteratedDeriv_succ, iteratedDeriv_one, show deriv h = h1 from funext fun s => (H.d0 s).deriv]
  exact (H.d1 s).deriv

/-- info: 'CWFlow.Hairclip.Redux2.lsys_W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lsys_W
end CWFlow.Hairclip.Redux2
