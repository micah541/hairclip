import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# REDUX3 item 5 (1/n): certified upper bounds of polynomials in the ten norms, evaluated by the kernel

Numbers are natural numbers at the scale `S = 2^160`, every product is rounded up.
* `Gr` = constant + linear + quadratic form with coefficients `≥ 0` in a list of reals `xs ≥ 0`;
* `Ub c x g` : `0 ≤ x ≤ value of g`; instances for `+ · ^ max sqrt`; in products the degree is cut at 2 by the sups `us`;
* `psd` : elimination test for a quadratic form with integer coefficients (`psd_sound`).
`fN, fL, fI` only force the kernel to compute a number before it is copied; they do not change the value.
No sorry, no axiom beyond the usual three.
-/

namespace CWFlow.Hairclip.Redux3.Qd

/-- The scale `2^160`. -/
def S : ℕ := 1461501637330902918203684832716283019655932542976
theorem S_pos : (0 : ℝ) < (S : ℝ) := by unfold S; norm_num

def fN {α : Type} (n : ℕ) (f : ℕ → α) : α := Nat.rec (f 0) (fun k _ => f (Nat.succ k)) n
@[simp] theorem fN_eq {α : Type} (n : ℕ) (f : ℕ → α) : fN n f = f n := by cases n <;> rfl
noncomputable def fL {α : Type} (l : List ℕ) : (List ℕ → α) → α :=
  List.rec (fun f => f []) (fun x _ ih f => fN x fun x => ih fun l => f (x :: l)) l
@[simp] theorem fL_eq {α : Type} (l : List ℕ) (f : List ℕ → α) : fL l f = f l := by
  induction l generalizing f with
  | nil => rfl
  | cons x l ih => change fN x (fun x => fL l fun l => f (x :: l)) = _; simp [ih]
noncomputable def fLL {α : Type} (l : List (List ℕ)) : (List (List ℕ) → α) → α :=
  List.rec (fun f => f []) (fun x _ ih f => fL x fun x => ih fun l => f (x :: l)) l
@[simp] theorem fLL_eq {α : Type} (l : List (List ℕ)) (f : List (List ℕ) → α) : fLL l f = f l := by
  induction l generalizing f with
  | nil => rfl
  | cons x l ih => change fL x (fun x => fLL l fun l => f (x :: l)) = _; simp [ih]
def fI {α : Type} (z : ℤ) (f : ℤ → α) : α :=
  match z with
  | Int.ofNat n => fN n fun n => f (Int.ofNat n)
  | Int.negSucc n => fN n fun n => f (Int.negSucc n)
@[simp] theorem fI_eq {α : Type} (z : ℤ) (f : ℤ → α) : fI z f = f z := by cases z <;> simp [fI]
def fLI {α : Type} : List ℤ → (List ℤ → α) → α
  | [], f => f []
  | x :: l, f => fI x fun x => fLI l fun l => f (x :: l)
@[simp] theorem fLI_eq {α : Type} (l : List ℤ) (f : List ℤ → α) : fLI l f = f l := by
  induction l generalizing f with
  | nil => rfl
  | cons x l ih => simp [fLI, ih]
def fLLI {α : Type} : List (List ℤ) → (List (List ℤ) → α) → α
  | [], f => f []
  | x :: l, f => fLI x fun x => fLLI l fun l => f (x :: l)
@[simp] theorem fLLI_eq {α : Type} (l : List (List ℤ)) (f : List (List ℤ) → α) : fLLI l f = f l := by
  induction l generalizing f with
  | nil => rfl
  | cons x l ih => simp [fLLI, ih]

/-- `⌈n / S⌉`. -/
def cd (n : ℕ) : ℕ := (n + (S - 1)) / S
/-- `⌈a b / S⌉` with raw literals and the bare operations of `Nat` (speed). -/
def md (a b : ℕ) : ℕ := Nat.div (Nat.add (Nat.mul a b) (nat_lit 1461501637330902918203684832716283019655932542975)) (nat_lit 1461501637330902918203684832716283019655932542976)
theorem md_eq (a b : ℕ) : md a b = cd (a * b) := rfl
theorem cd_le (n : ℕ) : (n : ℝ) ≤ S * (cd n : ℝ) := by
  have : n ≤ S * cd n := by unfold cd S; omega
  exact_mod_cast this
theorem md_le (a b : ℕ) : (a : ℝ) * b ≤ S * (md a b : ℝ) := by
  rw [md_eq]; have := cd_le (a * b); push_cast at this; exact this

/-! ### Linear and quadratic forms -/
def lin : List ℕ → List ℝ → ℝ
  | b :: bs, x :: xs => b * x + lin bs xs
  | _, _ => 0
def quad : List (List ℕ) → List ℝ → List ℝ → ℝ
  | r :: rs, x :: xs, ys => x * lin r ys + quad rs xs ys
  | _, _, _ => 0
/-! The functions that the kernel evaluates are written with `List.rec` directly (faster than compiled structural recursion). -/
noncomputable def add (s : List ℕ) : List ℕ → List ℕ :=
  List.rec (fun o => o) (fun a s ih o => List.rec (a :: s) (fun b o _ => Nat.add a b :: ih o) o) s
noncomputable def madd (s : List (List ℕ)) : List (List ℕ) → List (List ℕ) :=
  List.rec (fun o => o) (fun a s ih o => List.rec (a :: s) (fun b o _ => add a b :: ih o) o) s
noncomputable def smul (k : ℕ) (l : List ℕ) : List ℕ := List.rec [] (fun b _ ih => md k b :: ih) l
noncomputable def msmul (k : ℕ) (l : List (List ℕ)) : List (List ℕ) := List.rec [] (fun b _ ih => smul k b :: ih) l
noncomputable def outer (l o : List ℕ) : List (List ℕ) := List.rec [] (fun b _ ih => smul b o :: ih) l
theorem add_n (o) : add [] o = o := rfl
theorem add_c (a s) : add (a :: s) [] = a :: s := rfl
theorem add_cc (a s b o) : add (a :: s) (b :: o) = (a + b) :: add s o := rfl
theorem madd_n (o) : madd [] o = o := rfl
theorem madd_c (a s) : madd (a :: s) [] = a :: s := rfl
theorem madd_cc (a s b o) : madd (a :: s) (b :: o) = add a b :: madd s o := rfl
theorem smul_n (k) : smul k [] = [] := rfl
theorem smul_c (k b l) : smul k (b :: l) = md k b :: smul k l := rfl
theorem msmul_n (k) : msmul k [] = [] := rfl
theorem msmul_c (k b l) : msmul k (b :: l) = smul k b :: msmul k l := rfl
theorem outer_n (o) : outer [] o = [] := rfl
theorem outer_c (b l o) : outer (b :: l) o = smul b o :: outer l o := rfl

@[simp] theorem lin_nil (xs : List ℝ) : lin [] xs = 0 := by cases xs <;> rfl
@[simp] theorem lin_nil' (b : List ℕ) : lin b [] = 0 := by cases b <;> rfl
@[simp] theorem quad_nil (xs ys : List ℝ) : quad [] xs ys = 0 := by cases xs <;> rfl
@[simp] theorem quad_nil' (b : List (List ℕ)) (ys : List ℝ) : quad b [] ys = 0 := by cases b <;> rfl

theorem lin_add (s o : List ℕ) (xs : List ℝ) : lin (add s o) xs = lin s xs + lin o xs := by
  induction s generalizing o xs with
  | nil => simp [add_n, add_c]
  | cons a s ih =>
    cases o with
    | nil => simp [add_n, add_c]
    | cons b o => cases xs with
      | nil => simp
      | cons x xs => simp only [add_cc, lin, ih]; push_cast; ring
theorem quad_madd (s o : List (List ℕ)) (xs ys : List ℝ) :
    quad (madd s o) xs ys = quad s xs ys + quad o xs ys := by
  induction s generalizing o xs with
  | nil => simp [madd_n, madd_c]
  | cons a s ih =>
    cases o with
    | nil => simp [madd_n, madd_c]
    | cons b o => cases xs with
      | nil => simp
      | cons x xs => simp only [madd_cc, quad, ih, lin_add]; ring

def NN (xs : List ℝ) : Prop := ∀ x ∈ xs, 0 ≤ x
theorem NN.hd {x : ℝ} {xs : List ℝ} (h : NN (x :: xs)) : 0 ≤ x := h x (by simp)
theorem NN.tl {x : ℝ} {xs : List ℝ} (h : NN (x :: xs)) : NN xs := fun y hy => h y (by simp [hy])

theorem lin_nonneg (b : List ℕ) {xs : List ℝ} (h : NN xs) : 0 ≤ lin b xs := by
  induction b generalizing xs with
  | nil => simp
  | cons a b ih => cases xs with
    | nil => simp
    | cons x xs => exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) h.hd) (ih h.tl)
theorem quad_nonneg (b : List (List ℕ)) {xs ys : List ℝ} (h : NN xs) (hy : NN ys) : 0 ≤ quad b xs ys := by
  induction b generalizing xs with
  | nil => simp
  | cons a b ih => cases xs with
    | nil => simp
    | cons x xs => exact add_nonneg (mul_nonneg h.hd (lin_nonneg _ hy)) (ih h.tl)

theorem lin_smul (k : ℕ) (b : List ℕ) {xs : List ℝ} (h : NN xs) : k * lin b xs ≤ S * lin (smul k b) xs := by
  induction b generalizing xs with
  | nil => simp [smul_n]
  | cons a b ih => cases xs with
    | nil => simp
    | cons x xs =>
      have h1 := mul_le_mul_of_nonneg_right (md_le k a) h.hd
      have h2 := ih h.tl
      simp only [smul_c, lin]; nlinarith
theorem quad_msmul (k : ℕ) (b : List (List ℕ)) {xs ys : List ℝ} (h : NN xs) (hy : NN ys) :
    k * quad b xs ys ≤ S * quad (msmul k b) xs ys := by
  induction b generalizing xs with
  | nil => simp [msmul_n]
  | cons a b ih => cases xs with
    | nil => simp
    | cons x xs =>
      have h1 := mul_le_mul_of_nonneg_left (lin_smul k a hy) h.hd
      have h2 := ih h.tl
      simp only [msmul_c, quad]; nlinarith
theorem quad_outer (b o : List ℕ) {xs ys : List ℝ} (h : NN xs) (hy : NN ys) :
    lin b xs * lin o ys ≤ S * quad (outer b o) xs ys := by
  induction b generalizing xs with
  | nil => simp [outer_n]
  | cons a b ih => cases xs with
    | nil => simp
    | cons x xs =>
      have h1 := mul_le_mul_of_nonneg_left (lin_smul a o hy) h.hd
      have h2 := ih h.tl
      simp only [outer_c, quad, lin]; nlinarith

/-! ### Sups on a box `xs ≤ us / S` -/
def Bd : List ℝ → List ℕ → Prop := List.Forall₂ fun x u => 0 ≤ x ∧ x * S ≤ u
theorem Bd.nn {xs : List ℝ} {us : List ℕ} (h : Bd xs us) : NN xs := by
  induction h with
  | nil => intro x hx; simp at hx
  | cons h _ ih => intro y hy; rcases List.mem_cons.1 hy with rfl | h'; exacts [h.1, ih y h']
noncomputable def supL (b : List ℕ) : List ℕ → ℕ :=
  List.rec (fun _ => 0) (fun b _ ih us => List.rec 0 (fun u us _ => Nat.add (md b u) (ih us)) us) b
noncomputable def supQ (b : List (List ℕ)) : List ℕ → List ℕ → ℕ :=
  List.rec (fun _ _ => 0) (fun r _ ih us vs => List.rec 0 (fun u us _ => Nat.add (md u (supL r vs)) (ih us vs)) us) b
theorem supL_cc (b bs u us) : supL (b :: bs) (u :: us) = md b u + supL bs us := rfl
theorem supQ_cc (r rs u us vs) : supQ (r :: rs) (u :: us) vs = md u (supL r vs) + supQ rs us vs := rfl
theorem lin_sup (b : List ℕ) {xs : List ℝ} {us : List ℕ} (h : Bd xs us) : lin b xs ≤ supL b us := by
  induction h generalizing b with
  | nil => simp
  | @cons x u xs us hx _ ih => cases b with
    | nil => simp
    | cons a b =>
      have h1 := md_le a u
      have h2 := mul_le_mul_of_nonneg_left hx.2 (Nat.cast_nonneg (α := ℝ) a)
      have h3 : (a : ℝ) * x ≤ md a u := le_of_mul_le_mul_left (by nlinarith) S_pos
      simp only [lin, supL_cc, Nat.add_eq]; push_cast; exact add_le_add h3 (ih b)
theorem quad_sup (b : List (List ℕ)) {xs ys : List ℝ} {us vs : List ℕ} (h : Bd xs us) (hy : Bd ys vs) :
    quad b xs ys ≤ supQ b us vs := by
  induction h generalizing b with
  | nil => simp
  | @cons x u xs us hx _ ih => cases b with
    | nil => simp
    | cons a b =>
      have h1 := md_le u (supL a vs)
      have h2 := mul_le_mul_of_nonneg_left (lin_sup a hy) hx.1
      have h4 := mul_le_mul_of_nonneg_right hx.2 (Nat.cast_nonneg (α := ℝ) (supL a vs))
      have h3 : x * lin a ys ≤ md u (supL a vs) := le_of_mul_le_mul_left (by nlinarith) S_pos
      simp only [quad, supQ_cc]; push_cast; exact add_le_add h3 (ih b)

/-! ### Graded upper bounds -/
structure Gr where
  a : ℕ
  b : List ℕ
  c : List (List ℕ)
namespace Gr
noncomputable def num (g : Gr) (xs : List ℝ) : ℝ := g.a + lin g.b xs + quad g.c xs xs
noncomputable def mk' (a : ℕ) (b : List ℕ) (c : List (List ℕ)) : Gr := fN a fun a => fL b fun b => fLL c fun c => ⟨a, b, c⟩
@[simp] theorem mk'_eq (a b c) : mk' a b c = ⟨a, b, c⟩ := by simp [mk']
def k (a : ℕ) : Gr := ⟨a, [], []⟩
noncomputable def add (s o : Gr) : Gr :=
  match s, o with
  | ⟨a, b, c⟩, ⟨a', b', c'⟩ => mk' (Nat.add a a') (Qd.add b b') (madd c c')
/-- Upper bound of the whole form on the box. -/
noncomputable def sup (us : List ℕ) (g : Gr) : ℕ := Nat.add (Nat.add g.a (supL g.b us)) (supQ g.c us us)
/-- `n`, or `0` if the form `c` is empty (then `n` is not computed). -/
noncomputable def ifc (c : List (List ℕ)) (n : ℕ) : ℕ := List.rec 0 (fun _ _ _ => n) c
theorem ifc_eq (c : List (List ℕ)) (n : ℕ) : msmul (ifc c n) c = msmul n c := by cases c <;> rfl
noncomputable def mul (us : List ℕ) (s o : Gr) : Gr :=
  match s, o with
  | ⟨a, b, c⟩, ⟨a', b', c'⟩ =>
    fN (ifc c' (Nat.add (Nat.add a (supL b us)) (supQ c us us))) fun p => fN (ifc c (Nat.add a' (supL b' us))) fun q =>
      mk' (md a a') (Qd.add (smul a b') (smul a' b)) (madd (msmul p c') (madd (msmul q c) (outer b b')))
end Gr

theorem num_sup (g : Gr) {xs : List ℝ} {us : List ℕ} (h : Bd xs us) : g.num xs ≤ g.sup us := by
  have h1 := lin_sup g.b h; have h2 := quad_sup g.c h h
  unfold Gr.num Gr.sup; simp only [Nat.add_eq]; push_cast; linarith
theorem num_nonneg (g : Gr) {xs : List ℝ} (h : NN xs) : 0 ≤ g.num xs :=
  add_nonneg (add_nonneg (Nat.cast_nonneg _) (lin_nonneg _ h)) (quad_nonneg _ h h)

/-- The point: reals with bounds `us / S`. -/
structure Ctx (us : List ℕ) where
  xs : List ℝ
  bd : Bd xs us

/-- `0 ≤ x ≤ g(xs) / S`. -/
class Ub {us : List ℕ} (c : Ctx us) (x : ℝ) (g : outParam Gr) : Prop where
  nn : 0 ≤ x
  le : x * S ≤ g.num c.xs

section inst
variable {us : List ℕ} {c : Ctx us} {x y : ℝ} {g h : Gr}

theorem Ub.sup [u : Ub c x g] : x * S ≤ g.sup us := u.le.trans (num_sup g c.bd)
theorem Ub.ofK {n : ℕ} (h0 : 0 ≤ x) (h1 : x * S ≤ n) : Ub c x (.k n) := ⟨h0, by simpa [Gr.num, Gr.k] using h1⟩

instance ub_add [u : Ub c x g] [v : Ub c y h] : Ub c (x + y) (g.add h) := by
  refine ⟨add_nonneg u.nn v.nn, ?_⟩
  have h1 := u.le; have h2 := v.le
  simp only [Gr.add, Gr.mk'_eq, Gr.num, lin_add, quad_madd, Nat.add_eq] at *
  push_cast; linarith
instance ub_mul [u : Ub c x g] [v : Ub c y h] : Ub c (x * y) (Gr.mul us g h) := by
  refine ⟨mul_nonneg u.nn v.nn, ?_⟩
  obtain ⟨a, b, q⟩ := g; obtain ⟨a', b', q'⟩ := h
  have N := c.bd.nn
  have h1 := u.le; have h2 := v.le
  simp only [Gr.mul, Gr.mk'_eq, Gr.num, fN_eq, Gr.ifc_eq, lin_add, quad_madd, Nat.add_eq] at *
  have l0 := lin_nonneg b N; have l1 := lin_nonneg b' N
  have q0 := quad_nonneg q N N; have q1 := quad_nonneg q' N N
  have s0 := lin_sup b c.bd; have s1 := lin_sup b' c.bd; have s2 := quad_sup q c.bd c.bd
  have e1 := md_le a a'
  have e2 := lin_smul a b' N; have e3 := lin_smul a' b N
  have e4 := quad_msmul (a + supL b us + supQ q us us) q' N N
  have e5 := quad_msmul (a' + supL b' us) q N N
  have e6 := quad_outer b b' N N
  push_cast at e4 e5
  have t : (x * S) * (y * S) ≤ (a + lin b c.xs + quad q c.xs c.xs) * (a' + lin b' c.xs + quad q' c.xs c.xs) :=
    mul_le_mul h1 h2 (mul_nonneg v.nn S_pos.le) (by positivity)
  have t1 : (a + lin b c.xs + quad q c.xs c.xs) * quad q' c.xs c.xs
      ≤ (a + supL b us + supQ q us us) * quad q' c.xs c.xs := mul_le_mul_of_nonneg_right (by linarith) q1
  have t2 : quad q c.xs c.xs * (a' + lin b' c.xs) ≤ (a' + supL b' us) * quad q c.xs c.xs := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_right (by linarith) q0
  refine le_of_mul_le_mul_left ?_ S_pos
  nlinarith
instance ub_sq [Ub c x g] : Ub c (x ^ 2) (Gr.mul us g g) := by rw [pow_two]; infer_instance
instance ub_cube [Ub c x g] : Ub c (x ^ 3) (Gr.mul us (Gr.mul us g g) g) := by
  rw [pow_succ, pow_two]; infer_instance

def nmax (a b : ℕ) : ℕ := match Nat.ble a b with | true => b | false => a
theorem nmax_eq (a b : ℕ) : nmax a b = max a b := by
  unfold nmax
  cases h : Nat.ble a b with
  | false =>
    have : ¬ a ≤ b := fun h' => by simp [Nat.ble_eq.mpr h'] at h
    simp only []; omega
  | true => have := Nat.ble_eq.mp h; simp only []; omega
noncomputable def Gr.mx (us : List ℕ) (g h : Gr) : Gr := fN (nmax (g.sup us) (h.sup us)) .k
instance ub_max [u : Ub c x g] [v : Ub c y h] : Ub c (max x y) (Gr.mx us g h) := by
  simp only [Gr.mx, fN_eq, nmax_eq]
  refine Ub.ofK (le_max_of_le_left u.nn) ?_
  rw [max_mul_of_nonneg _ _ S_pos.le]; push_cast
  exact max_le_max u.sup v.sup

/-- `√(n S)` rounded up (Newton from above, 9 steps); `n S + 1` if the result fails its own test. -/
def nw (m s : ℕ) : ℕ → ℕ
  | 0 => s
  | k + 1 => fN ((s + m / s) / 2 + 1) fun s => nw m s k
def sq (n : ℕ) : ℕ := fN (n * S) fun m => fN (nw m (2 ^ (Nat.log2 m / 2 + 1)) 7) fun s =>
  match Nat.ble m (s * s) with | true => s | false => m + 1
theorem sq_le (n : ℕ) : n * S ≤ sq n * sq n := by
  simp only [sq, fN_eq]
  split
  · next h => exact Nat.ble_eq.mp h
  · nlinarith
noncomputable def Gr.rt (us : List ℕ) (g : Gr) : Gr := fN (sq (g.sup us)) .k
theorem sqrt_sq_le {x : ℝ} {n : ℕ} (h : x * S ≤ n) : Real.sqrt x * S ≤ sq n := by
  have h1 : (n : ℝ) * S ≤ (sq n : ℝ) * sq n := by exact_mod_cast sq_le n
  have : Real.sqrt x ≤ sq n / S := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [div_pow, le_div_iff₀ (pow_pos S_pos 2)]
    nlinarith [mul_le_mul_of_nonneg_right h S_pos.le]
  rwa [le_div_iff₀ S_pos] at this
instance ub_sqrt [u : Ub c x g] : Ub c (Real.sqrt x) (Gr.rt us g) := by
  simp only [Gr.rt, fN_eq]
  exact Ub.ofK (Real.sqrt_nonneg _) (sqrt_sq_le u.sup)

/-- Value replaced by its sup (a number). -/
theorem Ub.toK [u : Ub c x g] : Ub c x (.k (g.sup us)) := Ub.ofK u.nn u.sup

theorem ub_sci (m k n : ℕ) (h : Nat.ble (m * S) (n * 10 ^ k) = true) :
    Ub c (OfScientific.ofScientific m true k : ℝ) (.k n) := by
  have h' : ((m * S : ℕ) : ℝ) ≤ ((n * 10 ^ k : ℕ) : ℝ) := by exact_mod_cast Nat.ble_eq.mp h
  have e : (OfScientific.ofScientific m true k : ℝ) = m / 10 ^ k := by
    have h1 := (Rat.cast_ofScientific (K := ℝ) m true k).symm
    have h2 : (OfScientific.ofScientific m true k : ℚ) = (m : ℚ) / 10 ^ k := by
      change Rat.ofScientific m true k = _
      rw [Rat.ofScientific_true_def, Rat.mkRat_eq_div]; push_cast; rfl
    refine h1.trans ?_
    rw [h2]; push_cast; rfl
  push_cast at h'
  refine Ub.ofK (by rw [e]; positivity) ?_
  rw [e, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; exact h'
end inst

/-! ### Quadratic forms with integer coefficients, upper triangular: row `i` = coefficients of `x_i x_j`, `j ≥ i` -/
def linI : List ℤ → List ℝ → ℝ
  | b :: bs, x :: xs => b * x + linI bs xs
  | _, _ => 0
def qf : List (List ℤ) → List ℝ → ℝ
  | r :: M, x :: xs => x * linI r (x :: xs) + qf M xs
  | _, _ => 0
@[simp] theorem linI_nil (xs : List ℝ) : linI [] xs = 0 := by cases xs <;> rfl
@[simp] theorem linI_nil' (b : List ℤ) : linI b [] = 0 := by cases b <;> rfl
@[simp] theorem qf_nil (xs : List ℝ) : qf [] xs = 0 := by cases xs <;> rfl
@[simp] theorem qf_nil' (b : List (List ℤ)) : qf b [] = 0 := by cases b <;> rfl

def sc (k : ℤ) : List ℤ → List ℤ
  | [] => []
  | b :: l => k * b :: sc k l
def msc (k : ℤ) : List (List ℤ) → List (List ℤ)
  | [] => []
  | b :: l => sc k b :: msc k l
/-- `k m - t s`. -/
def row (k t : ℤ) : List ℤ → List ℤ → List ℤ
  | [], m => sc k m
  | s :: l, [] => -(t * s) :: row k t l []
  | s :: l, m :: ms => (k * m - t * s) :: row k t l ms
def row0 (k s : ℤ) (l : List ℤ) : List ℤ → List ℤ
  | [] => -(s * s) :: row k (2 * s) l []
  | m :: ms => (k * m - s * s) :: row k (2 * s) l ms
/-- `k Q_M - (r · x)²`. -/
def elim (k : ℤ) : List ℤ → List (List ℤ) → List (List ℤ)
  | [], M => msc k M
  | s :: l, [] => row0 k s l [] :: elim k l []
  | s :: l, m :: M => row0 k s l m :: elim k l M
theorem linI_sc (k : ℤ) (b : List ℤ) (xs : List ℝ) : linI (sc k b) xs = k * linI b xs := by
  induction b generalizing xs with
  | nil => simp [sc]
  | cons a b ih => cases xs with
    | nil => simp
    | cons x xs => simp only [sc, linI, ih]; push_cast; ring
theorem qf_msc (k : ℤ) (b : List (List ℤ)) (xs : List ℝ) : qf (msc k b) xs = k * qf b xs := by
  induction b generalizing xs with
  | nil => simp [msc]
  | cons a b ih => cases xs with
    | nil => simp
    | cons x xs => simp only [msc, qf, ih, linI_sc]; ring
theorem linI_row (k t : ℤ) (s m : List ℤ) (xs : List ℝ) :
    linI (row k t s m) xs = k * linI m xs - t * linI s xs := by
  induction s generalizing m xs with
  | nil => simp [row, linI_sc]
  | cons a s ih => cases xs with
    | nil => simp
    | cons x xs => cases m with
      | nil => simp only [row, linI, ih]; push_cast; simp; ring
      | cons b m => simp only [row, linI, ih]; push_cast; ring
theorem linI_row0 (k s : ℤ) (l m : List ℤ) (x : ℝ) (xs : List ℝ) :
    linI (row0 k s l m) (x :: xs) = k * linI m (x :: xs) - s * s * x - 2 * s * linI l xs := by
  cases m with
  | nil => simp only [row0, linI, linI_row]; push_cast; simp; ring
  | cons b m => simp only [row0, linI, linI_row]; push_cast; ring
theorem qf_elim (k : ℤ) (s : List ℤ) (M : List (List ℤ)) (xs : List ℝ) :
    qf (elim k s M) xs = k * qf M xs - (linI s xs) ^ 2 := by
  induction s generalizing M xs with
  | nil => simp [elim, qf_msc]
  | cons a s ih => cases xs with
    | nil => simp
    | cons x xs => cases M with
      | nil => simp only [elim, qf, ih, linI_row0, linI]; simp; ring
      | cons b M => simp only [elim, qf, ih, linI_row0, linI]; ring

def ipos : ℤ → Bool
  | Int.ofNat (Nat.succ _) => true
  | _ => false
theorem ipos_pos {p : ℤ} (h : ipos p = true) : 0 < p := by
  rcases p with n | n
  · rcases n with _ | n
    · simp [ipos] at h
    · exact Int.natCast_pos.2 (Nat.succ_pos n)
  · simp [ipos] at h
/-- Elimination test. -/
def psd : ℕ → List (List ℤ) → Bool
  | 0, _ => false
  | _ + 1, [] => true
  | _ + 1, [] :: _ => false
  | n + 1, (p :: r) :: M => match ipos p with
    | true => fLLI (elim (4 * p) r M) fun M => psd n M
    | false => false
theorem psd_sound : ∀ (n : ℕ) (M : List (List ℤ)), psd n M = true → ∀ xs : List ℝ, 0 ≤ qf M xs
  | 0, _, h, _ => by simp [psd] at h
  | _ + 1, [], _, xs => by simp
  | _ + 1, [] :: _, h, _ => by simp [psd] at h
  | n + 1, (p :: r) :: M, h, xs => by
    have hp : ipos p = true := by
      by_contra h'; simp [psd, Bool.not_eq_true _ |>.mp h'] at h
    simp only [psd, hp, fLLI_eq] at h
    have hp' : (0 : ℝ) < p := by exact_mod_cast ipos_pos hp
    cases xs with
    | nil => simp
    | cons x xs =>
      have := psd_sound n _ h xs
      rw [qf_elim] at this; push_cast at this
      simp only [qf, linI]
      have e : 4 * p * (x * (p * x + linI r xs) + qf M xs)
          = (2 * p * x + linI r xs) ^ 2 + (4 * p * qf M xs - linI r xs ^ 2) := by ring
      have : 0 ≤ 4 * (p : ℝ) * (x * (p * x + linI r xs) + qf M xs) := by rw [e]; positivity
      exact nonneg_of_mul_nonneg_right this (by positivity)

end CWFlow.Hairclip.Redux3.Qd
