import CWFlow.Hairclip.S1Ex.Check
import CWFlow.Hairclip.S1Ex.Sys

/-!
# S1Ex: soundness of the integer checker

`evalR L τ` is the real value of the integer polynomial `L`; `evalD L τ` its derivative. Each Boolean test of
`S1Ex/Check.lean` is turned into the real inequality it stands for. `B = 2^150` is the coefficient scale.
-/

open Set Filter Topology

noncomputable section

namespace CWFlow.Hairclip.S1Ex

/-- Value of an integer polynomial at a real point (Horner). -/
def evalR : Pol → ℝ → ℝ
  | [], _ => 0
  | x :: a, t => x + t * evalR a t

/-- Value of the derivative. -/
def evalD : Pol → ℝ → ℝ
  | [], _ => 0
  | _ :: a, t => evalR a t + t * evalD a t

@[simp] theorem evalR_nil (t : ℝ) : evalR [] t = 0 := rfl
@[simp] theorem evalR_cons (x : ℤ) (a : Pol) (t : ℝ) : evalR (x :: a) t = x + t * evalR a t := rfl
@[simp] theorem evalD_nil (t : ℝ) : evalD [] t = 0 := rfl
@[simp] theorem evalD_cons (x : ℤ) (a : Pol) (t : ℝ) : evalD (x :: a) t = evalR a t + t * evalD a t := rfl

theorem iadd (x y : ℤ) : Int.add x y = x + y := rfl
theorem imul (x y : ℤ) : Int.mul x y = x * y := rfl
theorem isub (x y : ℤ) : Int.sub x y = x - y := rfl
theorem iofNat (n : ℕ) : Int.ofNat n = (n : ℤ) := rfl

theorem hasDerivAt_evalR (L : Pol) (t : ℝ) : HasDerivAt (evalR L) (evalD L t) t := by
  induction L with
  | nil => exact hasDerivAt_const t 0
  | cons x a ih =>
    have h := ((hasDerivAt_id t).mul ih).const_add (x : ℝ)
    have e : evalD (x :: a) t = 1 * evalR a t + id t * evalD a t := by simp
    rw [e]
    exact h

theorem continuous_evalR (L : Pol) : Continuous (evalR L) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_evalR L t).continuousAt

theorem evalR_padd (a c : Pol) (t : ℝ) : evalR (padd a c) t = evalR a t + evalR c t := by
  induction a generalizing c with
  | nil => simp [padd]
  | cons x a ih =>
    cases c with
    | nil => simp [padd]
    | cons y c => simp only [padd, evalR_cons, ih, iadd, Int.cast_add]; ring

theorem evalR_smul (c : ℤ) (a : Pol) (t : ℝ) : evalR (smul c a) t = c * evalR a t := by
  induction a with
  | nil => simp [smul]
  | cons x a ih => simp only [smul, evalR_cons, ih, imul, Int.cast_mul]; ring

theorem evalR_pmul (a c : Pol) (t : ℝ) : evalR (pmul a c) t = evalR a t * evalR c t := by
  induction a with
  | nil => simp [pmul]
  | cons x a ih => simp only [pmul, evalR_padd, evalR_smul, evalR_cons, ih, Int.cast_zero]; ring

theorem evalR_derAux (s : ℤ) (n : ℕ) (a : Pol) (t : ℝ) :
    evalR (derAux s n a) t = s * (n * evalR a t + t * evalD a t) := by
  induction a generalizing n with
  | nil => simp [derAux]
  | cons x a ih =>
    simp only [derAux, evalR_cons, evalD_cons, ih, imul, iofNat, Int.cast_mul, Int.cast_natCast, Nat.cast_add,
      Nat.cast_one]
    ring

theorem evalR_der (s : ℤ) (a : Pol) (t : ℝ) : evalR (der s a) t = s * evalD a t := by
  cases a with
  | nil => simp [der]
  | cons x a => simp only [der, evalR_derAux, evalD_cons, Nat.cast_one]; ring

theorem l1_nonneg (a : Pol) : 0 ≤ l1 a := by
  induction a with
  | nil => simp [l1]
  | cons x a ih => simp only [l1, iadd, iofNat]; positivity

theorem abs_evalR_le (a : Pol) {t : ℝ} (ht : |t| ≤ 1) : |evalR a t| ≤ (l1 a : ℝ) := by
  induction a with
  | nil => simp [l1]
  | cons x a ih =>
    simp only [evalR_cons, l1, iadd, iofNat, Int.cast_add, Nat.cast_natAbs, Int.cast_abs]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul]
    calc |t| * |evalR a t| ≤ 1 * |evalR a t| := by gcongr
      _ ≤ _ := by rw [one_mul]; exact ih

theorem evalR_one (a : Pol) : evalR a 1 = ev1 a := by
  induction a with
  | nil => simp [ev1]
  | cons x a ih => simp [ev1, ih]

theorem evalR_neg_one (a : Pol) : evalR a (-1) = evm a := by
  induction a with
  | nil => simp [evm]
  | cons x a ih => simp only [evm, evalR_cons, ih, isub, Int.cast_sub]; ring

theorem evalR_evH (a d : ℤ) (hd : (d : ℝ) ≠ 0) (L : Pol) :
    evalR L (a / d) * (d : ℝ) ^ L.length = d * evH a d L := by
  induction L with
  | nil => simp [evH]
  | cons x l ih =>
    simp only [evH, evalR_cons, iadd, imul, List.length_cons, Int.cast_add, Int.cast_mul, Int.cast_pow]
    have : (x + (a : ℝ) / d * evalR l (a / d)) * (d : ℝ) ^ (l.length + 1) =
        d * (x * (d : ℝ) ^ l.length) + a * (evalR l (a / d) * (d : ℝ) ^ l.length) := by
      field_simp
      ring
    rw [this, ih]; ring

theorem evB_sound {L : Pol} {a d lo hi : ℤ} (h : evB L a d lo hi = true) :
    (lo : ℝ) ≤ evalR L (a / d) ∧ evalR L (a / d) ≤ hi := by
  simp only [evB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hd, h1⟩, h2⟩ := h
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hp : (0 : ℝ) < (d : ℝ) ^ L.length := by positivity
  have e := evalR_evH a d hd'.ne' L
  have h1' : (lo : ℝ) * (d : ℝ) ^ L.length ≤ d * evH a d L := by exact_mod_cast h1
  have h2' : (d : ℝ) * evH a d L ≤ hi * (d : ℝ) ^ L.length := by exact_mod_cast h2
  rw [← e] at h1' h2'
  exact ⟨le_of_mul_le_mul_right h1' hp, le_of_mul_le_mul_right h2' hp⟩

/-- `prim D L` is `D` times a primitive of `L`. -/
theorem evalD_prim {D : ℤ} {L : Pol} (h : primOk D L = true) (t : ℝ) : evalD (prim D L) t = D * evalR L t := by
  have h' : der 1 (prim D L) = smul D L := by simpa [primOk] using h
  have := evalR_der 1 (prim D L) t
  rw [h', evalR_smul] at this
  simpa using this.symm

/-- `comp a c d L = d^(length L − 1) L((a + c s)/d)` up to the factor recorded in `Check.lean`. -/
theorem evalR_comp (a c d : ℤ) (hd : (d : ℝ) ≠ 0) (L : Pol) (s : ℝ) :
    d * evalR (comp a c d L) s = evalR L ((a + s * c) / d) * (d : ℝ) ^ L.length := by
  induction L with
  | nil => simp [comp]
  | cons x l ih =>
    simp only [comp, evalR_padd, evalR_pmul, evalR_cons, evalR_nil, imul, List.length_cons, Int.cast_mul,
      Int.cast_pow, mul_zero, add_zero]
    have : (x + ((a : ℝ) + s * c) / d * evalR l ((a + s * c) / d)) * (d : ℝ) ^ (l.length + 1) =
        d * (x * (d : ℝ) ^ l.length) + (a + s * c) * (evalR l ((a + s * c) / d) * (d : ℝ) ^ l.length) := by
      field_simp
      ring
    rw [this, ← ih]; ring

/-- `|L| ≤ M` on `[(a − c)/d, (a + c)/d]`. -/
theorem compB_sound {L : Pol} {a c d M : ℤ} (h : compB L a c d M = true) {s : ℝ} (hs : |s| ≤ 1) :
    |evalR L ((a + s * c) / d)| ≤ M := by
  simp only [compB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hd, h1⟩ := h
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hp : (0 : ℝ) < (d : ℝ) ^ L.length := by positivity
  have e := evalR_comp a c d hd'.ne' L s
  have h1' : (d : ℝ) * l1 (comp a c d L) ≤ M * (d : ℝ) ^ L.length := by exact_mod_cast h1
  have h2 := abs_evalR_le (comp a c d L) hs
  refine le_of_mul_le_mul_right ?_ hp
  rw [← abs_of_pos hp, ← abs_mul, ← e, abs_mul, abs_of_pos hd', abs_of_pos hp]
  exact (mul_le_mul_of_nonneg_left h2 hd'.le).trans h1'

/-! ### Scales -/

/-- The coefficient scale `2^150`, over `ℝ`. -/
def B : ℝ := 2 ^ 150

theorem B_pos : 0 < B := by unfold B; positivity
theorem b_cast : ((b : ℤ) : ℝ) = B := by norm_num [b, B]
theorem R_cast : ((R : ℤ) : ℝ) = B / 2 ^ 10 := by simp only [R, B]; norm_num
theorem b99_cast : ((b99 : ℤ) : ℝ) = 99 * B := by simp [b99, ← b_cast]

/-- Real value of an error vector. -/
def vR (v : V4) : E4 := ![v.a / B, v.b / B, v.c / B, v.d / B]

@[simp] theorem vR_0 (v : V4) : vR v 0 = v.a / B := rfl
@[simp] theorem vR_1 (v : V4) : vR v 1 = v.b / B := rfl
@[simp] theorem vR_2 (v : V4) : vR v 2 = v.c / B := rfl
@[simp] theorem vR_3 (v : V4) : vR v 3 = v.d / B := rfl

/-- Real value of a piece at the local variable `τ`. -/
def Pv (x : Pc) (τ : ℝ) : E4 := ![evalR x.k τ / B, evalR x.m τ / B, evalR x.p τ / B, evalR x.q τ / B]
/-- `8 dP/dτ`, the derivative in `t` (`τ = 8t − c`). -/
def Pd (x : Pc) (τ : ℝ) : E4 :=
  ![8 * evalD x.k τ / B, 8 * evalD x.m τ / B, 8 * evalD x.p τ / B, 8 * evalD x.q τ / B]

@[simp] theorem Pv_0 (x : Pc) (τ : ℝ) : Pv x τ 0 = evalR x.k τ / B := rfl
@[simp] theorem Pv_1 (x : Pc) (τ : ℝ) : Pv x τ 1 = evalR x.m τ / B := rfl
@[simp] theorem Pv_2 (x : Pc) (τ : ℝ) : Pv x τ 2 = evalR x.p τ / B := rfl
@[simp] theorem Pv_3 (x : Pc) (τ : ℝ) : Pv x τ 3 = evalR x.q τ / B := rfl
@[simp] theorem Pd_0 (x : Pc) (τ : ℝ) : Pd x τ 0 = 8 * evalD x.k τ / B := rfl
@[simp] theorem Pd_1 (x : Pc) (τ : ℝ) : Pd x τ 1 = 8 * evalD x.m τ / B := rfl
@[simp] theorem Pd_2 (x : Pc) (τ : ℝ) : Pd x τ 2 = 8 * evalD x.p τ / B := rfl
@[simp] theorem Pd_3 (x : Pc) (τ : ℝ) : Pd x τ 3 = 8 * evalD x.q τ / B := rfl

theorem hasDerivAt_Pv (x : Pc) (c t : ℝ) :
    HasDerivAt (fun t => Pv x (8 * t - c)) (Pd x (8 * t - c)) t := by
  have h (L : Pol) : HasDerivAt (fun t => evalR L (8 * t - c) / B) (8 * evalD L (8 * t - c) / B) t := by
    have h1 : HasDerivAt (fun t : ℝ => 8 * t - c) 8 t := by
      simpa using ((hasDerivAt_id t).const_mul (8 : ℝ)).sub_const c
    have h2 := ((hasDerivAt_evalR L (8 * t - c)).comp t h1).div_const B
    rw [mul_comm (8 : ℝ)]
    exact h2
  rw [hasDerivAt_pi]
  intro j
  fin_cases j
  · exact h x.k
  · exact h x.m
  · exact h x.p
  · exact h x.q

/-- The defect bounds of a piece, over `ℝ`. -/
def dR (f : Df) : E4 := ![f.dk / B, f.dm / (4 * B), f.dp / B ^ 2, f.dq / B ^ 2]

@[simp] theorem dR_0 (f : Df) : dR f 0 = f.dk / B := rfl
@[simp] theorem dR_1 (f : Df) : dR f 1 = f.dm / (4 * B) := rfl
@[simp] theorem dR_2 (f : Df) : dR f 2 = f.dp / B ^ 2 := rfl
@[simp] theorem dR_3 (f : Df) : dR f 3 = f.dq / B ^ 2 := rfl

theorem forall4 {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) : ∀ j, P j := by
  intro j; fin_cases j
  · exact h0
  · exact h1
  · exact h2
  · exact h3

/-- What `defOk` means. -/
structure DefR (x : Pc) (f : Df) : Prop where
  defect : ∀ τ, |τ| ≤ 1 → ∀ j, |Pd x τ j + F (Pv x τ) j| ≤ dR f j
  hk : ∀ τ, |τ| ≤ 1 → |Pv x τ 0| ≤ f.kk / B
  hm : ∀ τ, |τ| ≤ 1 → |Pv x τ 1| ≤ f.mm / B
  hp : ∀ τ, |τ| ≤ 1 → |Pv x τ 2| ≤ f.pp / B
  hq : ∀ τ, |τ| ≤ 1 → |Pv x τ 3| ≤ f.qq / B
  h99 : ∀ τ, |τ| ≤ 1 → ∀ j, |Pv x τ j| ≤ 99
  dnn : ∀ j, 0 ≤ dR f j
  kk0 : (0 : ℝ) ≤ f.kk
  pp0 : (0 : ℝ) ≤ f.pp
  qq0 : (0 : ℝ) ≤ f.qq

theorem abs_div_le {y z c e : ℝ} (hc : 0 < c) (hy : |y| ≤ z) (he : e = y / c) : |e| ≤ z / c := by
  rw [he, abs_div, abs_of_pos hc]; exact div_le_div_of_nonneg_right hy hc.le

theorem defOk_sound {x : Pc} {f : Df} (h : defOk x f = true) : DefR x f := by
  simp only [defOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, hk⟩, hm⟩, hp⟩, hq⟩, hk9⟩, hm9⟩, hp9⟩, hq9⟩ := h
  have hB := B_pos
  have bd : ∀ (L : Pol) (c : ℤ), l1 L ≤ c → ∀ τ, |τ| ≤ 1 → |evalR L τ| ≤ c := fun L c hc τ hτ =>
    (abs_evalR_le L hτ).trans (by exact_mod_cast hc)
  have nn : ∀ (L : Pol) (c : ℤ), l1 L ≤ c → (0 : ℝ) ≤ c := fun L c hc => by
    exact_mod_cast (l1_nonneg L).trans hc
  have pv : ∀ (L : Pol) (c : ℤ), l1 L ≤ c → ∀ τ, |τ| ≤ 1 → |evalR L τ / B| ≤ c / B := fun L c hc τ hτ =>
    abs_div_le hB (bd L c hc τ hτ) rfl
  have p99 : ∀ (L : Pol) (c : ℤ), l1 L ≤ c → c ≤ b99 → ∀ τ, |τ| ≤ 1 → |evalR L τ / B| ≤ 99 :=
    fun L c hc h9 τ hτ => (pv L c hc τ hτ).trans (by
      rw [div_le_iff₀ hB, ← b99_cast]; exact_mod_cast h9)
  refine ⟨fun τ hτ => ?_, pv _ _ hk, pv _ _ hm, pv _ _ hp, pv _ _ hq,
    fun τ hτ => forall4 (p99 _ _ hk hk9 τ hτ) (p99 _ _ hm hm9 τ hτ) (p99 _ _ hp hp9 τ hτ) (p99 _ _ hq hq9 τ hτ),
    ?_, nn _ _ hk, nn _ _ hp, nn _ _ hq⟩
  · have g1 := bd _ _ h1 τ hτ
    have g2 := bd _ _ h2 τ hτ
    have g3 := bd _ _ h3 τ hτ
    have g4 := bd _ _ h4 τ hτ
    simp only [evalR_padd, evalR_der, evalR_smul, evalR_pmul, evalR_cons, evalR_nil, Int.cast_mul, b_cast,
      Int.cast_ofNat, Int.cast_neg, Int.cast_one, mul_zero, add_zero] at g1 g2 g3 g4
    refine forall4 ?_ ?_ ?_ ?_
    · exact abs_div_le hB g1 (by simp only [Pd_0, F_0, Pv_1]; ring)
    · exact abs_div_le (by positivity : (0 : ℝ) < 4 * B) g2
        (by simp only [Pd_1, F_1, Pv_2]; field_simp; ring)
    · exact abs_div_le (by positivity : (0 : ℝ) < B ^ 2) g3
        (by simp only [Pd_2, F_2, Pv_0, Pv_3]; field_simp)
    · exact abs_div_le (by positivity : (0 : ℝ) < B ^ 2) g4
        (by simp only [Pd_3, F_3, Pv_0, Pv_2]; field_simp; ring)
  · exact forall4 (div_nonneg (nn _ _ h1) hB.le) (div_nonneg (nn _ _ h2) (by positivity))
      (div_nonneg (nn _ _ h3) (by positivity)) (div_nonneg (nn _ _ h4) (by positivity))

/-- What `stepOk` means. -/
structure StepR (f : Df) (E W : V4) : Prop where
  h0 : vR E 0 + 1 / 16 * (vR W 1 + dR f 0) < vR W 0
  h1 : vR E 1 + 1 / 16 * (vR W 2 / 4 + dR f 1) < vR W 1
  h2 : vR E 2 + 1 / 16 * (f.qq / B * vR W 0 + (f.kk / B + 1 / 2 ^ 10) * vR W 3 + dR f 2) < vR W 2
  h3 : vR E 3 + 1 / 16 * (f.pp / B * vR W 0 + (f.kk / B + 1 / 2 ^ 10) * vR W 2 + dR f 3) < vR W 3
  pos : ∀ j, 0 < vR W j
  leR : ∀ j, vR W j ≤ 1 / 2 ^ 10

theorem lt_of_sub_eq_div {l r n c : ℝ} (hc : 0 < c) (hn : 0 < n) (he : r - l = n / c) : l < r := by
  rw [← sub_pos, he]; exact div_pos hn hc

theorem stepOk_sound {f : Df} {E W : V4} (h : stepOk f E W = true) : StepR f E W := by
  simp only [stepOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, pa⟩, pb⟩, pc⟩, pd⟩, ra⟩, rb⟩, rc⟩, rd⟩ := h
  have hB := B_pos
  have h1' : (32 : ℝ) * E.a + 2 * W.b + 2 * f.dk < 32 * W.a := by exact_mod_cast h1
  have h2' : (128 : ℝ) * E.b + 2 * W.c + 2 * f.dm < 128 * W.b := by exact_mod_cast h2
  have h3' : (32 : ℝ) * B * E.c + 2 * (f.qq * W.a + (f.kk + B / 2 ^ 10) * W.d) + 2 * f.dp < 32 * B * W.c := by
    rw [← R_cast, ← b_cast]; exact_mod_cast h3
  have h4' : (32 : ℝ) * B * E.d + 2 * (f.pp * W.a + (f.kk + B / 2 ^ 10) * W.c) + 2 * f.dq < 32 * B * W.d := by
    rw [← R_cast, ← b_cast]; exact_mod_cast h4
  have pz : ∀ z : ℤ, 0 < z → (0 : ℝ) < z / B := fun z hz => div_pos (by exact_mod_cast hz) hB
  have rz : ∀ z : ℤ, z ≤ R → (z : ℝ) / B ≤ 1 / 2 ^ 10 := fun z hz => by
    have : (z : ℝ) ≤ B / 2 ^ 10 := by rw [← R_cast]; exact_mod_cast hz
    rw [div_le_iff₀ hB]; linarith
  refine ⟨?_, ?_, ?_, ?_, forall4 (pz _ pa) (pz _ pb) (pz _ pc) (pz _ pd),
    forall4 (rz _ ra) (rz _ rb) (rz _ rc) (rz _ rd)⟩
  · refine lt_of_sub_eq_div (by positivity : 0 < 32 * B) (sub_pos.2 h1') ?_
    simp only [vR_0, vR_1, dR_0]; field_simp; ring
  · refine lt_of_sub_eq_div (by positivity : 0 < 128 * B) (sub_pos.2 h2') ?_
    simp only [vR_2, vR_1, dR_1]; field_simp; ring
  · refine lt_of_sub_eq_div (by positivity : 0 < 32 * B ^ 2) (sub_pos.2 h3') ?_
    simp only [vR_0, vR_2, vR_3, dR_2]; field_simp; ring
  · refine lt_of_sub_eq_div (by positivity : 0 < 32 * B ^ 2) (sub_pos.2 h4') ?_
    simp only [vR_0, vR_2, vR_3, dR_3]; field_simp; ring

end CWFlow.Hairclip.S1Ex

/-- info: 'CWFlow.Hairclip.S1Ex.defOk_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CWFlow.Hairclip.S1Ex.defOk_sound
/-- info: 'CWFlow.Hairclip.S1Ex.stepOk_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CWFlow.Hairclip.S1Ex.stepOk_sound
