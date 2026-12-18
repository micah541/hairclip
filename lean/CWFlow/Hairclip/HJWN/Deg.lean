import CWFlow.Hairclip.Cells.TotS

/-!
# HJWN (1/6): degree combinators for scaling inequalities

Two bundled predicates, used to prove the two scaling lemmas of the `HJW` split (`SCOPE_CERTA` §1) term by term
without writing the term-by-term calculations by hand:

* `XU l k a' a` (upper, valuation `k`): `0 ≤ l ≤ 1`, `0 ≤ a'`, `0 ≤ a`, `a' ≤ l^k a`.
  Closed under `+` (min of valuations), `*` (sum), `max` (min), `√` (half, rounded down), `^n`.
* `RL ν k a' a` (lower, top degree `k`): `0 ≤ ν ≤ 1`, `0 ≤ a`, `ν^k a ≤ a'`.
  Closed under `+` (max of degrees), `*` (sum), `max` (max), `√` (half, rounded up), `^n`.

These are the `G_ν` / `F_p` degree rules of `tail_cert.py` (`Deg.__add__/__mul__/_dsqrt/_dmx`), as Lean lemmas.
The tactics `xu` and `rl` decompose two expressions of the same shape recursively; leaves are hypotheses,
constants (`0 ≤ c`), or `l * x` / `ν ^ k * x`. Degrees are natural-number metavariables, fixed by the leaves.
-/

noncomputable section

namespace CWFlow.Hairclip.HJWN

/-! ### Upper (`x`-scaling) predicate -/

/-- `a' ≤ l^k a` with all signs recorded. -/
def XU (l : ℝ) (k : ℕ) (a' a : ℝ) : Prop := 0 ≤ l ∧ l ≤ 1 ∧ 0 ≤ a' ∧ 0 ≤ a ∧ a' ≤ l ^ k * a

namespace XU

variable {l : ℝ} {j m k : ℕ} {a' a b' b : ℝ}

theorem le_of (h : XU l k a' a) : a' ≤ l ^ k * a := h.2.2.2.2

theorem const (h0 : 0 ≤ l) (h1 : l ≤ 1) {c : ℝ} (hc : 0 ≤ c) : XU l 0 c c :=
  ⟨h0, h1, hc, hc, by simp⟩

theorem lmul (h0 : 0 ≤ l) (h1 : l ≤ 1) {x : ℝ} (hx : 0 ≤ x) : XU l 1 (l * x) x :=
  ⟨h0, h1, mul_nonneg h0 hx, hx, by simp⟩

theorem ofLe (h0 : 0 ≤ l) (h1 : l ≤ 1) (ha' : 0 ≤ a') (ha : a' ≤ a) : XU l 0 a' a :=
  ⟨h0, h1, ha', ha'.trans ha, by simpa using ha⟩

theorem ofLeL (h0 : 0 ≤ l) (h1 : l ≤ 1) (ha' : 0 ≤ a') (ha0 : 0 ≤ a) (ha : a' ≤ l * a) : XU l 1 a' a :=
  ⟨h0, h1, ha', ha0, by simpa using ha⟩

theorem weaken (h : XU l j a' a) (hkj : k ≤ j) : XU l k a' a := by
  obtain ⟨h0, h1, ha', ha, hle⟩ := h
  refine ⟨h0, h1, ha', ha, hle.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one h0 h1 hkj) ha

theorem add (ha : XU l j a' a) (hb : XU l m b' b) : XU l (min j m) (a' + b') (a + b) := by
  have ha2 := ha.weaken (min_le_left j m)
  have hb2 := hb.weaken (min_le_right j m)
  obtain ⟨h0, h1, ha', ha0, hale⟩ := ha2
  obtain ⟨-, -, hb', hb0, hble⟩ := hb2
  exact ⟨h0, h1, add_nonneg ha' hb', add_nonneg ha0 hb0, by rw [mul_add]; exact add_le_add hale hble⟩

theorem mul (ha : XU l j a' a) (hb : XU l m b' b) : XU l (j + m) (a' * b') (a * b) := by
  obtain ⟨h0, h1, ha', ha0, hale⟩ := ha
  obtain ⟨-, -, hb', hb0, hble⟩ := hb
  refine ⟨h0, h1, mul_nonneg ha' hb', mul_nonneg ha0 hb0, ?_⟩
  calc a' * b' ≤ (l ^ j * a) * (l ^ m * b) :=
        mul_le_mul hale hble hb' (mul_nonneg (pow_nonneg h0 _) ha0)
    _ = l ^ (j + m) * (a * b) := by ring

theorem max (ha : XU l j a' a) (hb : XU l m b' b) : XU l (min j m) (max a' b') (max a b) := by
  have ha2 := ha.weaken (min_le_left j m)
  have hb2 := hb.weaken (min_le_right j m)
  obtain ⟨h0, h1, ha', ha0, hale⟩ := ha2
  obtain ⟨-, -, hb', hb0, hble⟩ := hb2
  refine ⟨h0, h1, le_max_of_le_left ha', le_max_of_le_left ha0, ?_⟩
  refine _root_.max_le (hale.trans ?_) (hble.trans ?_)
  · exact mul_le_mul_of_nonneg_left (le_max_left a b) (pow_nonneg h0 _)
  · exact mul_le_mul_of_nonneg_left (le_max_right a b) (pow_nonneg h0 _)

theorem pow (ha : XU l j a' a) (n : ℕ) : XU l (j * n) (a' ^ n) (a ^ n) := by
  obtain ⟨h0, h1, ha', ha0, hale⟩ := ha
  refine ⟨h0, h1, pow_nonneg ha' n, pow_nonneg ha0 n, ?_⟩
  calc a' ^ n ≤ (l ^ j * a) ^ n := pow_le_pow_left₀ ha' hale n
    _ = l ^ (j * n) * a ^ n := by rw [mul_pow, ← pow_mul]

theorem sqrt (ha : XU l k a' a) : XU l (k / 2) (Real.sqrt a') (Real.sqrt a) := by
  obtain ⟨h0, h1, ha', ha0, hale⟩ := ha
  refine ⟨h0, h1, Real.sqrt_nonneg _, Real.sqrt_nonneg _, ?_⟩
  have hk : l ^ k ≤ (l ^ (k / 2)) ^ 2 := by
    rw [← pow_mul]; exact pow_le_pow_of_le_one h0 h1 (Nat.div_mul_le_self k 2)
  calc Real.sqrt a' ≤ Real.sqrt (l ^ k * a) := Real.sqrt_le_sqrt hale
    _ ≤ Real.sqrt ((l ^ (k / 2)) ^ 2 * a) := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hk ha0)
    _ = l ^ (k / 2) * Real.sqrt a := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (pow_nonneg h0 _)]

end XU

/-! ### Lower (radial) predicate -/

/-- `ν^k a ≤ a'` with all signs recorded. -/
def RL (ν : ℝ) (k : ℕ) (a' a : ℝ) : Prop := 0 ≤ ν ∧ ν ≤ 1 ∧ 0 ≤ a ∧ ν ^ k * a ≤ a'

namespace RL

variable {ν : ℝ} {j m k : ℕ} {a' a b' b : ℝ}

theorem le_of (h : RL ν k a' a) : ν ^ k * a ≤ a' := h.2.2.2

theorem nonneg' (h : RL ν k a' a) : 0 ≤ a' :=
  (mul_nonneg (pow_nonneg h.1 _) h.2.2.1).trans h.2.2.2

theorem const (h0 : 0 ≤ ν) (h1 : ν ≤ 1) {c : ℝ} (hc : 0 ≤ c) : RL ν 0 c c :=
  ⟨h0, h1, hc, by simp⟩

theorem pmul (h0 : 0 ≤ ν) (h1 : ν ≤ 1) {x : ℝ} (hx : 0 ≤ x) (k : ℕ) : RL ν k (ν ^ k * x) x :=
  ⟨h0, h1, hx, le_rfl⟩

theorem nmul (h0 : 0 ≤ ν) (h1 : ν ≤ 1) {x : ℝ} (hx : 0 ≤ x) : RL ν 1 (ν * x) x :=
  ⟨h0, h1, hx, by simp⟩

theorem ofGe (h0 : 0 ≤ ν) (h1 : ν ≤ 1) (ha : 0 ≤ a) (hle : a ≤ a') : RL ν 0 a' a :=
  ⟨h0, h1, ha, by simpa using hle⟩

theorem weaken (h : RL ν j a' a) (hjk : j ≤ k) : RL ν k a' a := by
  obtain ⟨h0, h1, ha, hle⟩ := h
  exact ⟨h0, h1, ha, (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one h0 h1 hjk) ha).trans hle⟩

theorem add (ha : RL ν j a' a) (hb : RL ν m b' b) : RL ν (Max.max j m) (a' + b') (a + b) := by
  have ha2 := ha.weaken (le_max_left j m)
  have hb2 := hb.weaken (le_max_right j m)
  obtain ⟨h0, h1, ha0, hale⟩ := ha2
  obtain ⟨-, -, hb0, hble⟩ := hb2
  exact ⟨h0, h1, add_nonneg ha0 hb0, by rw [mul_add]; exact add_le_add hale hble⟩

theorem mul (ha : RL ν j a' a) (hb : RL ν m b' b) : RL ν (j + m) (a' * b') (a * b) := by
  have hb' := hb.nonneg'
  obtain ⟨h0, h1, ha0, hale⟩ := ha
  obtain ⟨-, -, hb0, hble⟩ := hb
  refine ⟨h0, h1, mul_nonneg ha0 hb0, ?_⟩
  calc ν ^ (j + m) * (a * b) = (ν ^ j * a) * (ν ^ m * b) := by ring
    _ ≤ a' * b' := mul_le_mul hale hble (mul_nonneg (pow_nonneg h0 _) hb0)
        ((mul_nonneg (pow_nonneg h0 _) ha0).trans hale)

theorem max (ha : RL ν j a' a) (hb : RL ν m b' b) : RL ν (Max.max j m) (max a' b') (max a b) := by
  have ha2 := ha.weaken (le_max_left j m)
  have hb2 := hb.weaken (le_max_right j m)
  obtain ⟨h0, h1, ha0, hale⟩ := ha2
  obtain ⟨-, -, hb0, hble⟩ := hb2
  refine ⟨h0, h1, le_max_of_le_left ha0, ?_⟩
  rw [mul_max_of_nonneg _ _ (pow_nonneg h0 _)]
  exact max_le_max hale hble

theorem pow (ha : RL ν j a' a) (n : ℕ) : RL ν (j * n) (a' ^ n) (a ^ n) := by
  obtain ⟨h0, h1, ha0, hale⟩ := ha
  refine ⟨h0, h1, pow_nonneg ha0 n, ?_⟩
  calc ν ^ (j * n) * a ^ n = (ν ^ j * a) ^ n := by rw [mul_pow, ← pow_mul]
    _ ≤ a' ^ n := pow_le_pow_left₀ (mul_nonneg (pow_nonneg h0 _) ha0) hale n

theorem sqrt (ha : RL ν k a' a) : RL ν ((k + 1) / 2) (Real.sqrt a') (Real.sqrt a) := by
  obtain ⟨h0, h1, ha0, hale⟩ := ha
  refine ⟨h0, h1, Real.sqrt_nonneg _, ?_⟩
  have hk : (ν ^ ((k + 1) / 2)) ^ 2 ≤ ν ^ k := by
    rw [← pow_mul]; exact pow_le_pow_of_le_one h0 h1 (by omega)
  calc ν ^ ((k + 1) / 2) * Real.sqrt a = Real.sqrt ((ν ^ ((k + 1) / 2)) ^ 2 * a) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (pow_nonneg h0 _)]
    _ ≤ Real.sqrt (ν ^ k * a) := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hk ha0)
    _ ≤ Real.sqrt a' := Real.sqrt_le_sqrt hale

end RL

/-! ### Tactics -/

/-- Recursive decomposition for `XU l ?k a' a` (`a'`, `a` of the same shape). -/
syntax "xu" : tactic
macro_rules
  | `(tactic| xu) => `(tactic| first
      | assumption
      | (apply XU.lmul <;> assumption)
      | (apply XU.const <;> first | assumption | positivity)
      | (apply XU.add; xu; xu)
      | (apply XU.mul; xu; xu)
      | (apply XU.max; xu; xu)
      | (apply XU.pow; xu)
      | (apply XU.sqrt; xu))

/-- Recursive decomposition for `RL ν ?k a' a` (`a'`, `a` of the same shape). -/
syntax "rl" : tactic
macro_rules
  | `(tactic| rl) => `(tactic| first
      | assumption
      | (apply RL.pmul <;> assumption)
      | (apply RL.nmul <;> assumption)
      | (apply RL.const <;> first | assumption | positivity)
      | (apply RL.add; rl; rl)
      | (apply RL.mul; rl; rl)
      | (apply RL.max; rl; rl)
      | (apply RL.pow; rl)
      | (apply RL.sqrt; rl))

/-! ### Smoke tests -/

example (l a b c : ℝ) (h0 : 0 ≤ l) (h1 : l ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    XU l 2 (c * (l * a) * (l * b) + Real.sqrt ((l * a) * (l * b + c * (l * a))) * (l * b)) (c * a * b
      + Real.sqrt (a * (b + c * a)) * b) := by
  apply XU.weaken
  · xu
  · decide

example (ν a b c : ℝ) (h0 : 0 ≤ ν) (h1 : ν ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    RL ν 8 (c * (ν ^ 4 * a) * (ν * b) ^ 2 + max (2 * a) (Real.sqrt (b * (ν ^ 2 * a)))) (c * a * b ^ 2
      + max (2 * a) (Real.sqrt (b * a))) := by
  apply RL.weaken
  · rl
  · decide

end CWFlow.Hairclip.HJWN
