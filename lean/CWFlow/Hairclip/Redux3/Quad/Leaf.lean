import CWFlow.Hairclip.Redux3.Quad.Eval

/-!
# REDUX3 item 5 (3/n): a box of the branch and bound, checked with integers

A leaf stores tangents `√(a(b + c a)) ≤ (α a + β b)/S` for the four interpolated norms, two multipliers for `lo ≤ Λ ≤ hi` and six for the
sides of the box. `leafB` forms the 7x7 integer matrix (variables `A, B, D₄, V₀, V₂, V₄, 1`) and runs the elimination test `psd`.
`leaf_sound`: then `totS_H (+ totS_L) ≤ k₀ + Σ nᵢ xᵢ²` on the box. `tree_sound`: the same for a box cut into leaves.
-/

namespace CWFlow.Hairclip.Redux3.Qd
open CWFlow.Hairclip.EIS CWFlow.Hairclip.E02S CWFlow.Hairclip.Cells

/-! ### Integer linear forms and sums of products -/
def addI : List ℤ → List ℤ → List ℤ
  | [], o => o
  | a :: s, [] => a :: s
  | a :: s, b :: o => (a + b) :: addI s o
def maddI : List (List ℤ) → List (List ℤ) → List (List ℤ)
  | [], o => o
  | a :: s, [] => a :: s
  | a :: s, b :: o => addI a b :: maddI s o
def outerI : List ℤ → List ℤ → List (List ℤ)
  | [], _ => []
  | _ :: _, [] => []
  | a :: t, b :: r => (a * b :: addI (sc a r) (sc b t)) :: outerI t r
def comb : List ℕ → List (List ℤ) → List ℤ
  | [], _ => []
  | _ :: _, [] => []
  | b :: l, t :: T => addI (sc b t) (comb l T)
theorem linI_addI (s o : List ℤ) (xs : List ℝ) : linI (addI s o) xs = linI s xs + linI o xs := by
  induction s generalizing o xs with
  | nil => simp [addI]
  | cons a s ih =>
    cases o with
    | nil => simp [addI]
    | cons b o => cases xs with
      | nil => simp
      | cons x xs => simp only [addI, linI, ih]; push_cast; ring
theorem qf_maddI (s o : List (List ℤ)) (xs : List ℝ) : qf (maddI s o) xs = qf s xs + qf o xs := by
  induction s generalizing o xs with
  | nil => simp [maddI]
  | cons a s ih =>
    cases o with
    | nil => simp [maddI]
    | cons b o => cases xs with
      | nil => simp
      | cons x xs => simp only [maddI, qf, ih, linI_addI]; ring
theorem qf_outerI (t r : List ℤ) (xs : List ℝ) : qf (outerI t r) xs = linI t xs * linI r xs := by
  induction t generalizing r xs with
  | nil => simp [outerI]
  | cons a t ih =>
    cases r with
    | nil => simp [outerI]
    | cons b r => cases xs with
      | nil => simp
      | cons x xs => simp only [outerI, qf, linI, ih, linI_addI, linI_sc]; push_cast; ring

/-- `Sᵢ xᵢ ≤ Tᵢ(y)`. -/
def Dom (ys : List ℝ) : List ℝ → List (List ℤ) → Prop := List.Forall₂ fun x t => 0 ≤ x ∧ x * S ≤ linI t ys
theorem comb_le {ys xs : List ℝ} {T : List (List ℤ)} (h : Dom ys xs T) (b : List ℕ) :
    0 ≤ lin b xs ∧ S * lin b xs ≤ linI (comb b T) ys := by
  induction h generalizing b with
  | nil => cases b <;> simp [comb]
  | @cons x t xs T hx _ ih => cases b with
    | nil => simp [comb]
    | cons a b =>
      obtain ⟨i1, i2⟩ := ih b
      have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
      have := mul_le_mul_of_nonneg_left hx.2 ha
      simp only [comb, lin, linI_addI, linI_sc]
      refine ⟨add_nonneg (mul_nonneg ha hx.1) i1, ?_⟩
      push_cast; nlinarith
/-- `Σᵢ (Tᵢ, -comb cᵢ T)`. -/
def qpart (T : List (List ℤ)) : List (List ℕ) → List (List ℤ) → List (List ℤ)
  | [], _ => []
  | _ :: _, [] => []
  | r :: c, t :: U => maddI (outerI t (sc (-1) (comb r T))) (qpart T c U)
theorem qpart_le {ys xs zs : List ℝ} {T U : List (List ℤ)} (h : Dom ys xs T) (hz : Dom ys zs U) (c : List (List ℕ)) :
    qf (qpart T c U) ys ≤ -(S * S * quad c zs xs) := by
  induction hz generalizing c with
  | nil => cases c <;> simp [qpart]
  | @cons z u zs U hx _ ih => cases c with
    | nil => simp [qpart]
    | cons r c =>
      have h1 := comb_le h r
      have h2 : (z * S) * (S * lin r xs) ≤ linI u ys * linI (comb r T) ys :=
        mul_le_mul hx.2 h1.2 (mul_nonneg S_pos.le h1.1) ((mul_nonneg hx.1 S_pos.le).trans hx.2)
      have := ih c
      simp only [qpart, quad, qf_maddI, qf_outerI, linI_sc]; push_cast; nlinarith

/-! ### Tangents -/
theorem tangent {a b c : ℝ} {cI al be t : ℕ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc0 : 0 ≤ c) (hc : c * S ≤ cI) (ht : 0 < t)
    (h1 : t * t + cI * S ≤ 2 * al * t) (h2 : S * S ≤ 2 * be * t) :
    Real.sqrt (a * (b + c * a)) * S ≤ al * a + be * b := by
  have h1' : (t : ℝ) * t + cI * S ≤ 2 * al * t := by exact_mod_cast h1
  have h2' : (S : ℝ) * S ≤ 2 * be * t := by exact_mod_cast h2
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have hS := S_pos
  set Y := al * a + be * b
  have hY : 0 ≤ Y := by positivity
  have hz : 0 ≤ b + c * a := by positivity
  have e1 : (t : ℝ) * t * a + S * S * (b + c * a) ≤ 2 * t * Y := by
    have i1 := mul_le_mul_of_nonneg_right h1' ha
    have i2 := mul_le_mul_of_nonneg_right h2' hb
    have i3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hS.le) ha
    simp only [Y]; nlinarith
  have e2 : (S : ℝ) * S * (a * (b + c * a)) ≤ Y * Y := by
    have i0 : 0 ≤ (t : ℝ) * t * a + S * S * (b + c * a) := by positivity
    have i1 := mul_le_mul e1 e1 i0 (by positivity)
    have i2 := sq_nonneg ((t : ℝ) * t * a - S * S * (b + c * a))
    have i3 : (4 * (t * t : ℝ)) * (S * S * (a * (b + c * a))) ≤ (4 * (t * t)) * (Y * Y) := by nlinarith
    exact le_of_mul_le_mul_left i3 (by positivity)
  have : Real.sqrt (a * (b + c * a)) ≤ Y / S := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [div_pow, le_div_iff₀ (by positivity)]; nlinarith
  rwa [le_div_iff₀ hS] at this

/-! ### The leaf -/
/-- Stored numbers of a leaf: tangents `(t, α, β)` for `W₁, W₃, V₁, V₃`; multipliers of `Λ ≥ lo`, `Λ ≤ hi`; multipliers of the sides. -/
structure Ld where
  t1 : ℕ × ℕ × ℕ
  t2 : ℕ × ℕ × ℕ
  t3 : ℕ × ℕ × ℕ
  t4 : ℕ × ℕ × ℕ
  m1 : ℕ
  m2 : ℕ
  lam : List ℕ
/-- The statement: `H (+ L) ≤ (K0 + Σ Nᵢ xᵢ²)/S` for `lo7 ≤ 10⁷ S Λ ≤ hi7`, `α ≤ au / S`. -/
structure Goal where
  L : Bool
  au : ℕ
  N : List ℤ
  K0 : ℤ
  lo7 : ℕ
  hi7 : ℕ
def c1I : ℕ := 848255550306856199875582409998822484976786519572
def cWI : ℕ := 1238914937965406549911427365783884936130817288310
/-- `10⁷ · 2⁴⁰`. -/
def qF : ℤ := 10995116277760000000
def SI : ℤ := 1461501637330902918203684832716283019655932542976
theorem SI_eq : ((SI : ℤ) : ℝ) = (S : ℝ) := by norm_num [SI, S]

def un : ℕ → ℤ → List ℤ
  | 0, a => [a]
  | i + 1, a => 0 :: un i a
def tanB (c : ℕ) (d : ℕ × ℕ × ℕ) : Bool :=
  match d with
  | (t, a, b) => Nat.ble 1 t && (Nat.ble (t * t + c * S) (2 * a * t) && Nat.ble (S * S) (2 * b * t))
noncomputable def gr (L : Bool) (us : List ℕ) (au : ℕ) : Gr :=
  match L with | true => (tH us au).add (tL us au) | false => tH us au
def nth {α : Type} (d : α) : List α → ℕ → α
  | [], _ => d
  | a :: _, 0 => a
  | _ :: l, n + 1 => nth d l n

/-- Computes the form once. -/
noncomputable def fG {α : Type} (g : Gr) (f : Gr → α) : α := Gr.rec (fun a b c => fN a fun a => fL b fun b => fLL c fun c => f ⟨a, b, c⟩) g
@[simp] theorem fG_eq {α : Type} (g : Gr) (f : Gr → α) : fG g f = f g := by cases g; simp [fG]

/-- Coordinates: `T i · y = S · (the i-th of the ten norms, or its tangent)`, `y = (A, B, D₄, V₀, V₂, V₄, 1)`. -/
def Tl (d : Ld) : List (List ℤ) :=
  [[SI], [d.t1.2.1, d.t1.2.2], [0, SI], [0, d.t2.2.1, d.t2.2.2], [0, 0, SI], [0, 0, 0, SI],
    [0, 0, 0, d.t3.2.1, d.t3.2.2], [0, 0, 0, 0, SI], [0, 0, 0, 0, d.t4.2.1, d.t4.2.2], [0, 0, 0, 0, 0, SI]]
/-- `(nᵢ + (m₂ - m₁) z) xᵢ²`. -/
def dg (d : Ld) (i : ℕ) (n z : ℤ) : List (List ℤ) :=
  outerI (un i SI) (un i (SI * (qF * n + ((d.m2 : ℤ) - d.m1) * z * SI)))
/-- `λ (S xᵢ - l)(S xᵢ - u)`. -/
def sd (i : ℕ) (k l u : ℕ) : List (List ℤ) :=
  outerI (addI (un i SI) (un 6 (-(l : ℤ)))) (sc k (addI (un i SI) (un 6 (-(u : ℤ)))))
/-- The matrix of `RHS - H` minus nonnegative multiples of the constraints. -/
def mat (G : Goal) (g : Gr) (d : Ld) (l u : List ℕ) : List (List ℤ) :=
  maddI (msc qF (qpart (Tl d) g.c (Tl d)))
    (maddI (outerI (un 6 SI) (sc (-qF) (addI (comb g.b (Tl d)) (un 6 (SI * g.a)))))
    (maddI (outerI (un 6 SI) (un 6 (SI * (qF * G.K0 + d.m1 * G.lo7 - d.m2 * G.hi7))))
    (maddI (dg d 0 (nth 0 G.N 0) 10000000) (maddI (dg d 1 (nth 0 G.N 1) 100) (maddI (dg d 2 (nth 0 G.N 2) 0)
    (maddI (dg d 3 (nth 0 G.N 3) 800000) (maddI (dg d 4 (nth 0 G.N 4) 24) (maddI (dg d 5 (nth 0 G.N 5) 0)
    (maddI (sd 0 (nth 0 d.lam 0) (nth 0 l 0) (nth 0 u 0)) (maddI (sd 1 (nth 0 d.lam 1) (nth 0 l 1) (nth 0 u 1))
    (maddI (sd 2 (nth 0 d.lam 2) (nth 0 l 2) (nth 0 u 2)) (maddI (sd 3 (nth 0 d.lam 3) (nth 0 l 3) (nth 0 u 3))
    (maddI (sd 4 (nth 0 d.lam 4) (nth 0 l 4) (nth 0 u 4)) (sd 5 (nth 0 d.lam 5) (nth 0 l 5) (nth 0 u 5)))))))))))))))

/-- Sups of the four interpolated norms: `√(a(b + c a)) ≤ w/S`. -/
def upB (c a b w : ℕ) : Bool := Nat.ble (a * (b * S + c * a)) (w * w * S)
/-- The sups: the four interpolated norms are stored. -/
def usOf (u w : List ℕ) : List ℕ :=
  [nth 0 u 0, nth 0 w 0, nth 0 u 1, nth 0 w 1, nth 0 u 2, nth 0 u 3, nth 0 w 2, nth 0 u 4, nth 0 w 3, nth 0 u 5]
noncomputable def leafB (G : Goal) (d : Ld) (w l u : List ℕ) : Bool :=
  (upB c1I (nth 0 u 0) (nth 0 u 1) (nth 0 w 0) && (upB c1I (nth 0 u 1) (nth 0 u 2) (nth 0 w 1) &&
    (upB cWI (nth 0 u 3) (nth 0 u 4) (nth 0 w 2) && upB cWI (nth 0 u 4) (nth 0 u 5) (nth 0 w 3)))) &&
  ((tanB c1I d.t1 && (tanB c1I d.t2 && (tanB cWI d.t3 && tanB cWI d.t4))) &&
  fL (usOf u w) fun us => fG (gr G.L us G.au) fun g => fLLI (mat G g d l u) fun M => psd 8 M)

/-- The six variables. -/
def vars (x : VState) : List ℝ := [x.A, x.B, x.D4, x.V0, x.V2, x.V4]
def InB (l u : List ℕ) (x : VState) : Prop := ∀ i < 6, ((nth 0 l i : ℕ) : ℝ) ≤ nth 0 (vars x) i * S ∧ nth 0 (vars x) i * S ≤ ((nth 0 u i : ℕ) : ℝ)
def NegF (G : Goal) (x : VState) : ℝ :=
  ((nth 0 G.N 0 : ℤ) : ℝ) * x.A ^ 2 + ((nth 0 G.N 1 : ℤ) : ℝ) * x.B ^ 2 + ((nth 0 G.N 2 : ℤ) : ℝ) * x.D4 ^ 2 + ((nth 0 G.N 3 : ℤ) : ℝ) * x.V0 ^ 2
    + ((nth 0 G.N 4 : ℤ) : ℝ) * x.V2 ^ 2 + ((nth 0 G.N 5 : ℤ) : ℝ) * x.V4 ^ 2
noncomputable def HL (L : Bool) (a : ℝ) (x : VState) : ℝ :=
  totS_H a (normsOfVState x) (supsV eiC (normsOfVState x)) (ssetSup e02C eiC (normsOfVState x))
    + match L with | true => totS_L a (normsOfVState x) | false => 0
def Goal.Holds (G : Goal) (x : VState) : Prop :=
  ∀ a : ℝ, 0 ≤ a → a * S ≤ G.au → HL G.L a x * S ≤ G.K0 + NegF G x

theorem c1_le : eiC.c1 * S ≤ (c1I : ℝ) := by norm_num [eiC, S, c1I]
theorem cW_le : eiC.C1W * S ≤ (cWI : ℝ) := by norm_num [eiC, S, cWI]

theorem upB_sound {c a b w : ℕ} (h : upB c a b w = true) {x y k : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hk : 0 ≤ k)
    (kx : x * S ≤ a) (ky : y * S ≤ b) (kk : k * S ≤ c) : Real.sqrt (x * (y + k * x)) * S ≤ w := by
  have h1 : (a : ℝ) * (b * S + c * a) ≤ w * w * S := by exact_mod_cast Nat.ble_eq.mp h
  have hS := S_pos
  have e1 : (x * S) * ((y * S) * S + (k * S) * (x * S)) ≤ (a : ℝ) * (b * S + c * a) := by gcongr
  have e2 : x * (y + k * x) * S ^ 2 ≤ (w : ℝ) ^ 2 := by
    refine le_of_mul_le_mul_right ?_ hS
    calc _ = (x * S) * ((y * S) * S + (k * S) * (x * S)) := by ring
      _ ≤ _ := e1.trans (h1.trans (by ring_nf; exact le_rfl))
  have : Real.sqrt (x * (y + k * x)) ≤ w / S := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [div_pow, le_div_iff₀ (by positivity)]; exact e2
  rwa [le_div_iff₀ hS] at this
theorem tanB_sound {c : ℕ} {d : ℕ × ℕ × ℕ} (h : tanB c d = true) {x y k : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hk : 0 ≤ k)
    (kk : k * S ≤ c) : Real.sqrt (x * (y + k * x)) * S ≤ d.2.1 * x + d.2.2 * y := by
  obtain ⟨t, a, b⟩ := d
  simp only [tanB, Bool.and_eq_true] at h
  exact tangent hx hy hk kk (Nat.ble_eq.mp h.1) (Nat.ble_eq.mp h.2.1) (Nat.ble_eq.mp h.2.2)

theorem ub_gr {us : List ℕ} {au : ℕ} (p : Pt us au) (L : Bool) :
    (totS_H p.al p.N (supsV eiC p.N) (ssetSup e02C eiC p.N)
      + match L with | true => totS_L p.al p.N | false => 0) * S ≤ (gr L us au).num p.ctx.xs := by
  cases L
  · simpa [gr] using (inferInstance : Ub p.ctx (totS_H p.al p.N (supsV eiC p.N) (ssetSup e02C eiC p.N)) (tH us au)).le
  · exact (inferInstance : Ub p.ctx (totS_H p.al p.N (supsV eiC p.N) (ssetSup e02C eiC p.N) + totS_L p.al p.N)
      ((tH us au).add (tL us au))).le

theorem side {x l u : ℝ} (k : ℕ) (h1 : l ≤ x * S) (h2 : x * S ≤ u) : (k : ℝ) * ((S * x - l) * (S * x - u)) ≤ 0 := by
  have := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2))
  nlinarith

theorem leaf_sound {G : Goal} {d : Ld} {w l u : List ℕ} (h : leafB G d w l u = true) {x : VState} (hx : x.Nonneg)
    (hb : InB l u x) (hlo : (G.lo7 : ℝ) ≤ 10 ^ 7 * lyap x * S) (hhi : 10 ^ 7 * lyap x * S ≤ G.hi7) : G.Holds x := by
  intro a ha hau
  simp only [leafB, Bool.and_eq_true, fL_eq, fG_eq, fLLI_eq] at h
  obtain ⟨⟨u1, u2, u3, u4⟩, ⟨t1, t2, t3, t4⟩, hp⟩ := h
  obtain ⟨xA, xB, xD, xV0, xV2, xV4⟩ := hx
  have b0 := hb 0 (by norm_num); have b1 := hb 1 (by norm_num); have b2 := hb 2 (by norm_num)
  have b3 := hb 3 (by norm_num); have b4 := hb 4 (by norm_num); have b5 := hb 5 (by norm_num)
  simp only [vars, nth] at b0 b1 b2 b3 b4 b5
  have c1n : 0 ≤ eiC.c1 := by norm_num [eiC]
  have cWn : 0 ≤ eiC.C1W := by norm_num [eiC]
  have bd : Bd [x.A, Real.sqrt (x.A * (x.B + eiC.c1 * x.A)), x.B, Real.sqrt (x.B * (x.D4 + eiC.c1 * x.B)), x.D4,
      x.V0, Real.sqrt (x.V0 * (x.V2 + eiC.C1W * x.V0)), x.V2, Real.sqrt (x.V2 * (x.V4 + eiC.C1W * x.V2)), x.V4] (usOf u w) := by
    refine .cons ⟨xA, b0.2⟩ (.cons ⟨Real.sqrt_nonneg _, upB_sound u1 xA xB c1n b0.2 b1.2 c1_le⟩ (.cons ⟨xB, b1.2⟩
      (.cons ⟨Real.sqrt_nonneg _, upB_sound u2 xB xD c1n b1.2 b2.2 c1_le⟩ (.cons ⟨xD, b2.2⟩ (.cons ⟨xV0, b3.2⟩
      (.cons ⟨Real.sqrt_nonneg _, upB_sound u3 xV0 xV2 cWn b3.2 b4.2 cW_le⟩ (.cons ⟨xV2, b4.2⟩
      (.cons ⟨Real.sqrt_nonneg _, upB_sound u4 xV2 xV4 cWn b4.2 b5.2 cW_le⟩ (.cons ⟨xV4, b5.2⟩ .nil)))))))))
  let p : Pt (usOf u w) G.au := ⟨normsOfVState x, a, bd, ha, hau⟩
  have hU := ub_gr p G.L
  set g := gr G.L (usOf u w) G.au with hg
  have q1 := tanB_sound t1 xA xB c1n c1_le; have q2 := tanB_sound t2 xB xD c1n c1_le
  have q3 := tanB_sound t3 xV0 xV2 cWn cW_le; have q4 := tanB_sound t4 xV2 xV4 cWn cW_le
  let ys : List ℝ := [x.A, x.B, x.D4, x.V0, x.V2, x.V4, 1]
  have hD : Dom ys p.ctx.xs (Tl d) := by
    refine .cons ⟨xA, ?_⟩ (.cons ⟨Real.sqrt_nonneg _, ?_⟩ (.cons ⟨xB, ?_⟩ (.cons ⟨Real.sqrt_nonneg _, ?_⟩ (.cons ⟨xD, ?_⟩
      (.cons ⟨xV0, ?_⟩ (.cons ⟨Real.sqrt_nonneg _, ?_⟩ (.cons ⟨xV2, ?_⟩ (.cons ⟨Real.sqrt_nonneg _, ?_⟩
      (.cons ⟨xV4, ?_⟩ .nil))))))))) <;> simp only [ys, linI, SI_eq] <;> push_cast <;> first | linarith | (simp only [p, normsOfVState]; linarith)
  have hq := qpart_le hD hD g.c
  have hl := (comb_le hD g.b).2
  have hM := psd_sound 8 _ hp ys
  simp only [mat, dg, sd, qf_maddI, qf_msc, qf_outerI, linI_sc, linI_addI] at hM
  generalize hQ1 : qf (qpart (Tl d) g.c (Tl d)) ys = Q1 at hM hq
  generalize hL1 : linI (comb g.b (Tl d)) ys = L1 at hM hl
  simp only [un, ys, linI] at hM
  push_cast at hM; simp only [SI_eq] at hM
  simp only [Gr.num] at hU
  change HL G.L a x * S ≤ _ at hU
  have hS := S_pos
  have hF : (0 : ℝ) < (qF : ℝ) := by norm_num [qF]
  have nA := b0; have sA := side (nth 0 d.lam 0) b0.1 b0.2; have sB := side (nth 0 d.lam 1) b1.1 b1.2
  have sD := side (nth 0 d.lam 2) b2.1 b2.2; have s0 := side (nth 0 d.lam 3) b3.1 b3.2
  have s2 := side (nth 0 d.lam 4) b4.1 b4.2; have s4 := side (nth 0 d.lam 5) b5.1 b5.2
  have m1 := mul_nonneg (Nat.cast_nonneg (α := ℝ) d.m1) (sub_nonneg.2 hlo)
  have m2 := mul_nonneg (Nat.cast_nonneg (α := ℝ) d.m2) (sub_nonneg.2 hhi)
  have m3 := mul_nonneg (mul_nonneg hS.le hS.le) (add_nonneg m1 m2)
  have hq' := mul_le_mul_of_nonneg_left hq hF.le
  have hl' := mul_le_mul_of_nonneg_left hl (mul_nonneg hF.le hS.le)
  have hU' := mul_le_mul_of_nonneg_left hU (mul_nonneg hF.le (mul_nonneg hS.le hS.le))
  refine le_of_mul_le_mul_left ?_ (mul_pos hF (mul_pos hS hS))
  simp only [lyap, epsQ, muQ, epsIQ] at m3
  push_cast at m3
  simp only [NegF]
  linear_combination hU' + hM + hq' + hl' + sA + sB + sD + s0 + s2 + s4 + m3

/-! ### Trees -/
inductive Tree
  | leaf (d : Ld) (w : List ℕ)
  | cut (i m : ℕ) (a b : Tree)
def upd (v : ℕ) : List ℕ → ℕ → List ℕ
  | [], _ => []
  | _ :: l, 0 => v :: l
  | a :: l, n + 1 => a :: upd v l n
theorem nth_upd (v : ℕ) (l : List ℕ) (i j : ℕ) : nth 0 (upd v l i) j = nth 0 l j ∨ (i = j ∧ nth 0 (upd v l i) j = v) := by
  induction l generalizing i j with
  | nil => left; rfl
  | cons a l ih => cases i with
    | zero => cases j with
      | zero => right; exact ⟨rfl, rfl⟩
      | succ j => left; rfl
    | succ i => cases j with
      | zero => left; rfl
      | succ j => rcases ih i j with h | ⟨h, h'⟩
                  · left; exact h
                  · right; exact ⟨by rw [h], h'⟩
noncomputable def tree (G : Goal) : Tree → List ℕ → List ℕ → Bool
  | .leaf d w, l, u => leafB G d w l u
  | .cut i m a b, l, u => tree G a l (upd m u i) && tree G b (upd m l i) u
theorem tree_sound {G : Goal} {T : Tree} {l u : List ℕ} (h : tree G T l u = true) {x : VState} (hx : x.Nonneg)
    (hb : InB l u x) (hlo : (G.lo7 : ℝ) ≤ 10 ^ 7 * lyap x * S) (hhi : 10 ^ 7 * lyap x * S ≤ G.hi7) : G.Holds x := by
  induction T generalizing l u with
  | leaf d w => exact leaf_sound h hx hb hlo hhi
  | cut i m a b ia ib =>
    simp only [tree, Bool.and_eq_true] at h
    rcases le_total (nth 0 (vars x) i * S) (m : ℝ) with k | k
    · refine ia h.1 fun j hj => ⟨(hb j hj).1, ?_⟩
      rcases nth_upd m u i j with e | ⟨e, e'⟩
      · rw [e]; exact (hb j hj).2
      · rw [e', ← e]; exact k
    · refine ib h.2 fun j hj => ⟨?_, (hb j hj).2⟩
      rcases nth_upd m l i j with e | ⟨e, e'⟩
      · rw [e]; exact (hb j hj).1
      · rw [e', ← e]; exact k

end CWFlow.Hairclip.Redux3.Qd
