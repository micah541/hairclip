import CWFlow.Hairclip.TipRay.JetsSimp

/-!
# TipRay A5, unit U1 (`R_A5/DESIGN_A5.md` §2.1–2.2): valuation-level `Topᵏ Fx` and its split in the high jets

* `menvOf v` : the mid valuation of a base valuation (`iq = 1/Yp`); `ChartSys.menv_eq_menvOf`.
* `Ek k v = (ECE k).eval (menvOf v)` : `Topᵏ Fx` as a function of the base jet; `ChartSys.top_iter_Fx_Ek`.
* `Ek_congr` : `Ek k` (`k ≤ 4`) reads only the atoms `Y, rY, rH, u, k_i, b_i` with `i ≤ 4`.
* `setB v t2 t3 t4` replaces `b₂, b₃, b₄`; `EA, EB2, EB3, EB4, EQ` by evaluation differences;
  `Ek_setB` / `Ek_split` : `Ek k = EA + EB₂ b₂ + EB₃ b₃ + EB₄ b₄ + EQ b₂²` (C:lem:id(e), F:lem:chart4).
* zeros `EB2_eq_zero` (`k ≤ 1`), `EB3_eq_zero` (`k ≤ 2`), `EB4_eq_zero`, `EQ_eq_zero` (`k ≤ 3`);
  `EB2_two : EB2 2 = r² c_B`; `ChartSys.hasDerivAt_EB22`.

Proof route (DESIGN_A5 §2.2, nothing expanded in the base atoms): the high jets enter `Nᵢ`, `Pᵢ` linearly
(stage lemmas `NJ_setB_i`, `PJ_setB_i`); with `Nᵢ`, `Pᵢ`, `iq`, `Y` opaque, `LJ.shape` is one `ring` per `k`.
Records `writeup/lean_wp/TAKEOVER/W2A/`.
-/

open Set Filter Topology

noncomputable section

namespace CWFlow.Hairclip.TipRay

open CWFlow.Hairclip.Step3 CE

/-- Mid valuation of a base valuation (`iq = 1/Yp`). -/
def menvOf (v : BA → ℝ) : MA → ℝ
  | .Y => v .Y
  | .iq => 1 / (PJ 0).eval v
  | .N i => (NJ i).eval v
  | .P i => (PJ i).eval v

theorem ChartSys.menv_eq_menvOf {O : Set ℝ} (C : ChartSys O) (σ : ℝ) : C.menv σ = menvOf (C.env σ) := by
  funext a
  cases a with
  | Y => rfl
  | iq => show 1 / C.Yp σ = 1 / (PJ 0).eval (C.env σ); rw [C.PJ0_eval]
  | N i => rfl
  | P i => rfl

/-- `Topᵏ Fx` as a function of the base jet (`k ≤ 4`). -/
def Ek (k : ℕ) (v : BA → ℝ) : ℝ := (ECE k).eval (menvOf v)

theorem ChartSys.top_iter_Fx_Ek {O : Set ℝ} (C : ChartSys O) (hO : IsOpen O) {σ : ℝ} (hσ : σ ∈ O) {k : ℕ}
    (hk : k ≤ 4) : (Top C.Y)^[k] C.Fx σ = Ek k (C.env σ) := by
  rw [C.top_iter_Fx hO hσ k hk, C.menv_eq_menvOf]; rfl

/-! ### Dependence on the atoms of index `≤ 4` -/

theorem ECE_eval_congr {k : ℕ} (hk : k ≤ 4) {m m' : MA → ℝ} (hY : m .Y = m' .Y) (hiq : m .iq = m' .iq)
    (hN : ∀ i ≤ 4, m (.N i) = m' (.N i)) (hP : ∀ i ≤ 4, m (.P i) = m' (.P i)) :
    (ECE k).eval m = (ECE k).eval m' := by
  have N0 := hN 0 (by norm_num); have N1 := hN 1 (by norm_num); have N2 := hN 2 (by norm_num)
  have N3 := hN 3 (by norm_num); have N4 := hN 4 (by norm_num)
  have P0 := hP 0 (by norm_num); have P1 := hP 1 (by norm_num); have P2 := hP 2 (by norm_num)
  have P3 := hP 3 (by norm_num); have P4 := hP 4 (by norm_num)
  interval_cases k
  · show (FXJ 0).eval m = (FXJ 0).eval m'
    simp only [FXJ_eval_0, IQ, hiq, N0]
  · show (RJ 0).eval m * (FXJ 1).eval m = (RJ 0).eval m' * (FXJ 1).eval m'
    simp only [RJ_eval_0, FXJ_eval_1, IQ, hY, hiq, N0, N1, P1]
  · simp only [ECE_eval_two, RJ_eval_0, RJ_eval_1, FXJ_eval_1, FXJ_eval_2, IQ, hY, hiq, N0, N1, N2, P0, P1, P2]
  · simp only [ECE_eval_three, RJ_eval_0, RJ_eval_1, RJ_eval_2, FXJ_eval_1, FXJ_eval_2, FXJ_eval_3, IQ, hY,
      hiq, N0, N1, N2, N3, P0, P1, P2, P3]
  · simp only [ECE_eval_four, RJ_eval_0, RJ_eval_1, RJ_eval_2, RJ_eval_3, FXJ_eval_1, FXJ_eval_2, FXJ_eval_3,
      FXJ_eval_4, IQ, hY, hiq, N0, N1, N2, N3, N4, P0, P1, P2, P3, P4]

/-- `Ek k` reads only the atoms `Y, rY, rH, u, k_i, b_i` with `i ≤ 4`. -/
theorem Ek_congr {k : ℕ} (hk : k ≤ 4) {v v' : BA → ℝ} (hY : v .Y = v' .Y) (hrY : v .rY = v' .rY)
    (hrH : v .rH = v' .rH) (hu : v .u = v' .u) (hkk : ∀ i ≤ 4, v (.k i) = v' (.k i))
    (hb : ∀ i ≤ 4, v (.b i) = v' (.b i)) : Ek k v = Ek k v' := by
  have k0 := hkk 0 (by norm_num); have k1 := hkk 1 (by norm_num); have k2 := hkk 2 (by norm_num)
  have k3 := hkk 3 (by norm_num); have k4 := hkk 4 (by norm_num)
  have b0 := hb 0 (by norm_num); have b1 := hb 1 (by norm_num); have b2 := hb 2 (by norm_num)
  have b3 := hb 3 (by norm_num); have b4 := hb 4 (by norm_num)
  refine ECE_eval_congr hk hY ?_ ?_ ?_
  · show 1 / (PJ 0).eval v = 1 / (PJ 0).eval v'
    simp only [PJ_eval_0, hrY, hrH, hu, k0, b0]
  · intro i hi
    show (NJ i).eval v = (NJ i).eval v'
    interval_cases i
    · simp only [NJ_eval_0, hrY, hrH, hu, k0, b0]
    · simp only [NJ_eval_1, hrY, hrH, hu, k0, k1, b0, b1]
    · simp only [NJ_eval_2, hrY, hrH, hu, k0, k1, k2, b0, b1, b2]
    · simp only [NJ_eval_3, hrY, hrH, hu, k0, k1, k2, k3, b0, b1, b2, b3]
    · simp only [NJ_eval_4, hrY, hrH, hu, k0, k1, k2, k3, k4, b0, b1, b2, b3, b4]
  · intro i hi
    show (PJ i).eval v = (PJ i).eval v'
    interval_cases i
    · simp only [PJ_eval_0, hrY, hrH, hu, k0, b0]
    · simp only [PJ_eval_1, hrY, hrH, hu, k0, k1, b0, b1]
    · simp only [PJ_eval_2, hrY, hrH, hu, k0, k1, k2, b0, b1, b2]
    · simp only [PJ_eval_3, hrY, hrH, hu, k0, k1, k2, k3, b0, b1, b2, b3]
    · simp only [PJ_eval_4, hrY, hrH, hu, k0, k1, k2, k3, k4, b0, b1, b2, b3, b4]

/-! ### Replacing the high jets -/

/-- Replace the high jets `b₂, b₃, b₄`. -/
def setB (v : BA → ℝ) (t2 t3 t4 : ℝ) : BA → ℝ
  | .b 2 => t2
  | .b 3 => t3
  | .b 4 => t4
  | a => v a

section setB_lemmas
variable (v : BA → ℝ) (t2 t3 t4 : ℝ)
@[simp] theorem setB_Y : setB v t2 t3 t4 .Y = v .Y := rfl
@[simp] theorem setB_rY : setB v t2 t3 t4 .rY = v .rY := rfl
@[simp] theorem setB_rH : setB v t2 t3 t4 .rH = v .rH := rfl
@[simp] theorem setB_u : setB v t2 t3 t4 .u = v .u := rfl
@[simp] theorem setB_k (i : ℕ) : setB v t2 t3 t4 (.k i) = v (.k i) := rfl
@[simp] theorem setB_b0 : setB v t2 t3 t4 (.b 0) = v (.b 0) := rfl
@[simp] theorem setB_b1 : setB v t2 t3 t4 (.b 1) = v (.b 1) := rfl
@[simp] theorem setB_b2 : setB v t2 t3 t4 (.b 2) = t2 := rfl
@[simp] theorem setB_b3 : setB v t2 t3 t4 (.b 3) = t3 := rfl
@[simp] theorem setB_b4 : setB v t2 t3 t4 (.b 4) = t4 := rfl
end setB_lemmas

theorem setB_self (v : BA → ℝ) : setB v (v (.b 2)) (v (.b 3)) (v (.b 4)) = v := by
  funext a
  cases a with
  | Y => rfl
  | rY => rfl
  | rH => rfl
  | u => rfl
  | k i => rfl
  | b i => rcases i with _ | _ | _ | _ | _ | i <;> rfl

def EA (k : ℕ) (v : BA → ℝ) : ℝ := Ek k (setB v 0 0 0)
def EB2 (k : ℕ) (v : BA → ℝ) : ℝ := (Ek k (setB v 1 0 0) - Ek k (setB v (-1) 0 0)) / 2
def EB3 (k : ℕ) (v : BA → ℝ) : ℝ := Ek k (setB v 0 1 0) - EA k v
def EB4 (k : ℕ) (v : BA → ℝ) : ℝ := Ek k (setB v 0 0 1) - EA k v
def EQ (k : ℕ) (v : BA → ℝ) : ℝ := (Ek k (setB v 1 0 0) + Ek k (setB v (-1) 0 0)) / 2 - EA k v

/-! ### Stage 1: `Nᵢ`, `Pᵢ` are affine in the high jets -/

section stage1
variable (v : BA → ℝ) (t2 t3 t4 : ℝ)

theorem NJ_setB_0 : (NJ 0).eval (setB v t2 t3 t4) = (NJ 0).eval v := by
  simp only [NJ_eval_0, setB_Y, setB_rY, setB_rH, setB_u, setB_k, setB_b0, setB_b1]
theorem NJ_setB_1 : (NJ 1).eval (setB v t2 t3 t4) = (NJ 1).eval v := by
  simp only [NJ_eval_1, setB_Y, setB_rY, setB_rH, setB_u, setB_k, setB_b0, setB_b1]
theorem NJ_setB_2 : (NJ 2).eval (setB v t2 t3 t4) = (NJ 2).eval (setB v 0 0 0) + v .rY * t2 := by
  simp only [NJ_eval_2, setB_Y, setB_rY, setB_rH, setB_u, setB_k, setB_b0, setB_b1, setB_b2, setB_b3,
    setB_b4]; ring
theorem NJ_setB_3 : (NJ 3).eval (setB v t2 t3 t4) =
    (NJ 3).eval (setB v 0 0 0) + (-4 * v (.k 0) * v .rH) * t2 + v .rY * t3 := by
  simp only [NJ_eval_3, setB_Y, setB_rY, setB_rH, setB_u, setB_k, setB_b0, setB_b1, setB_b2, setB_b3,
    setB_b4]; ring
theorem NJ_setB_4 : (NJ 4).eval (setB v t2 t3 t4) =
    (NJ 4).eval (setB v 0 0 0) + (-10 * v (.k 0) ^ 2 * v .rY - 10 * v (.k 1) * v .rH) * t2 +
      (-5 * v (.k 0) * v .rH) * t3 + v .rY * t4 := by
  simp only [NJ_eval_4, setB_Y, setB_rY, setB_rH, setB_u, setB_k, setB_b0, setB_b1, setB_b2, setB_b3,
    setB_b4]; ring
theorem PJ_setB_0 : (PJ 0).eval (setB v t2 t3 t4) = (PJ 0).eval v := by
  simp only [PJ_eval_0, setB_Y, setB_rY, setB_rH, setB_u, setB_k, setB_b0, setB_b1]
theorem PJ_setB_1 : (PJ 1).eval (setB v t2 t3 t4) = (PJ 1).eval v := by
  simp only [PJ_eval_1, setB_Y, setB_rY, setB_rH, setB_u, setB_k, setB_b0, setB_b1]
theorem PJ_setB_2 : (PJ 2).eval (setB v t2 t3 t4) = (PJ 2).eval (setB v 0 0 0) + (-v .rH) * t2 := by
  simp only [PJ_eval_2, setB_Y, setB_rY, setB_rH, setB_u, setB_k, setB_b0, setB_b1, setB_b2, setB_b3,
    setB_b4]; ring
theorem PJ_setB_3 : (PJ 3).eval (setB v t2 t3 t4) =
    (PJ 3).eval (setB v 0 0 0) + (-4 * v (.k 0) * v .rY) * t2 + (-v .rH) * t3 := by
  simp only [PJ_eval_3, setB_Y, setB_rY, setB_rH, setB_u, setB_k, setB_b0, setB_b1, setB_b2, setB_b3,
    setB_b4]; ring
theorem PJ_setB_4 : (PJ 4).eval (setB v t2 t3 t4) =
    (PJ 4).eval (setB v 0 0 0) + (10 * v (.k 0) ^ 2 * v .rH - 10 * v (.k 1) * v .rY) * t2 +
      (-5 * v (.k 0) * v .rY) * t3 + (-v .rH) * t4 := by
  simp only [PJ_eval_4, setB_Y, setB_rY, setB_rH, setB_u, setB_k, setB_b0, setB_b1, setB_b2, setB_b3,
    setB_b4]; ring

end stage1

/-! ### Stages 2–5: the shape with opaque mid atoms -/

/-- Opaque mid-level data of a jet whose high jets enter linearly. -/
structure LJ where
  Y : ℝ
  iq : ℝ
  N0 : ℝ
  N1 : ℝ
  N20 : ℝ
  n22 : ℝ
  N30 : ℝ
  n32 : ℝ
  n33 : ℝ
  N40 : ℝ
  n42 : ℝ
  n43 : ℝ
  n44 : ℝ
  P0 : ℝ
  P1 : ℝ
  P20 : ℝ
  p22 : ℝ
  P30 : ℝ
  p32 : ℝ
  p33 : ℝ
  P40 : ℝ
  p42 : ℝ
  p43 : ℝ
  p44 : ℝ

/-- The mid valuation of `c` at high jets `(t2, t3, t4)`. -/
def LJ.m (c : LJ) (t2 t3 t4 : ℝ) : MA → ℝ
  | .Y => c.Y
  | .iq => c.iq
  | .N 0 => c.N0
  | .N 1 => c.N1
  | .N 2 => c.N20 + c.n22 * t2
  | .N 3 => c.N30 + c.n32 * t2 + c.n33 * t3
  | .N 4 => c.N40 + c.n42 * t2 + c.n43 * t3 + c.n44 * t4
  | .N _ => 0
  | .P 0 => c.P0
  | .P 1 => c.P1
  | .P 2 => c.P20 + c.p22 * t2
  | .P 3 => c.P30 + c.p32 * t2 + c.p33 * t3
  | .P 4 => c.P40 + c.p42 * t2 + c.p43 * t3 + c.p44 * t4
  | .P _ => 0

section LJm
variable (c : LJ) (t2 t3 t4 : ℝ)
theorem LJ.m_Y : c.m t2 t3 t4 .Y = c.Y := rfl
theorem LJ.m_iq : c.m t2 t3 t4 .iq = c.iq := rfl
theorem LJ.m_N0 : c.m t2 t3 t4 (.N 0) = c.N0 := rfl
theorem LJ.m_N1 : c.m t2 t3 t4 (.N 1) = c.N1 := rfl
theorem LJ.m_N2 : c.m t2 t3 t4 (.N 2) = c.N20 + c.n22 * t2 := rfl
theorem LJ.m_N3 : c.m t2 t3 t4 (.N 3) = c.N30 + c.n32 * t2 + c.n33 * t3 := rfl
theorem LJ.m_N4 : c.m t2 t3 t4 (.N 4) = c.N40 + c.n42 * t2 + c.n43 * t3 + c.n44 * t4 := rfl
theorem LJ.m_P0 : c.m t2 t3 t4 (.P 0) = c.P0 := rfl
theorem LJ.m_P1 : c.m t2 t3 t4 (.P 1) = c.P1 := rfl
theorem LJ.m_P2 : c.m t2 t3 t4 (.P 2) = c.P20 + c.p22 * t2 := rfl
theorem LJ.m_P3 : c.m t2 t3 t4 (.P 3) = c.P30 + c.p32 * t2 + c.p33 * t3 := rfl
theorem LJ.m_P4 : c.m t2 t3 t4 (.P 4) = c.P40 + c.p42 * t2 + c.p43 * t3 + c.p44 * t4 := rfl
end LJm

/-- `ECE k` at `c.m t2 t3 t4`, as an explicit polynomial in the opaque data. -/
def LJ.E (c : LJ) (k : ℕ) (t2 t3 t4 : ℝ) : ℝ := (ECE k).eval (c.m t2 t3 t4)

theorem LJ.E_zero (c : LJ) (t2 t3 t4 : ℝ) : c.E 0 t2 t3 t4 = c.N0 * c.iq := by
  show (FXJ 0).eval (c.m t2 t3 t4) = _
  simp only [FXJ_eval_0, IQ, LJ.m_iq, LJ.m_N0]; ring

theorem LJ.E_one (c : LJ) (t2 t3 t4 : ℝ) : c.E 1 t2 t3 t4 =
    c.Y * c.iq * (c.N0 * -(c.P1 * c.iq ^ 2) + c.N1 * c.iq) := by
  show (RJ 0).eval (c.m t2 t3 t4) * (FXJ 1).eval (c.m t2 t3 t4) = _
  simp only [RJ_eval_0, FXJ_eval_1, IQ, LJ.m_Y, LJ.m_iq, LJ.m_N0, LJ.m_N1, LJ.m_P1]; ring

/-- `k = 2`, written out in the opaque data (`r₀ = Y iq`, `r₁ = −Y P₁ iq² + P₀ iq`). -/
theorem LJ.E_two (c : LJ) (t2 t3 t4 : ℝ) : c.E 2 t2 t3 t4 =
    (c.Y * c.iq) ^ 2 * (c.N0 * (2 * c.P1 ^ 2 * c.iq ^ 3 - (c.P20 + c.p22 * t2) * c.iq ^ 2) +
        2 * c.N1 * -(c.P1 * c.iq ^ 2) + (c.N20 + c.n22 * t2) * c.iq) +
      c.Y * c.iq * (c.Y * -(c.P1 * c.iq ^ 2) + c.P0 * c.iq) * (c.N0 * -(c.P1 * c.iq ^ 2) + c.N1 * c.iq) := by
  show (ECE 2).eval (c.m t2 t3 t4) = _
  simp only [ECE_eval_two, RJ_eval_0, RJ_eval_1, FXJ_eval_1, FXJ_eval_2, IQ, LJ.m_Y, LJ.m_iq, LJ.m_N0,
    LJ.m_N1, LJ.m_N2, LJ.m_P0, LJ.m_P1, LJ.m_P2]; ring

/-- **Shape in the high jets** (one `ring` per `k`, opaque mid data). -/
theorem LJ.shape (c : LJ) {k : ℕ} (hk : k ≤ 4) (t2 t3 t4 : ℝ) :
    c.E k t2 t3 t4 = c.E k 0 0 0 + (c.E k 1 0 0 - c.E k (-1) 0 0) / 2 * t2 + (c.E k 0 1 0 - c.E k 0 0 0) * t3 +
      (c.E k 0 0 1 - c.E k 0 0 0) * t4 + ((c.E k 1 0 0 + c.E k (-1) 0 0) / 2 - c.E k 0 0 0) * t2 ^ 2 := by
  interval_cases k
  · simp only [LJ.E_zero]; ring
  · simp only [LJ.E_one]; ring
  · simp only [LJ.E_two]; ring
  · simp only [LJ.E, ECE_eval_three, RJ_eval_0, RJ_eval_1, RJ_eval_2, FXJ_eval_1, FXJ_eval_2, FXJ_eval_3, IQ,
      LJ.m_Y, LJ.m_iq, LJ.m_N0, LJ.m_N1, LJ.m_N2, LJ.m_N3, LJ.m_P0, LJ.m_P1, LJ.m_P2, LJ.m_P3]
    ring
  · simp only [LJ.E, ECE_eval_four, RJ_eval_0, RJ_eval_1, RJ_eval_2, RJ_eval_3, FXJ_eval_1, FXJ_eval_2,
      FXJ_eval_3, FXJ_eval_4, IQ, LJ.m_Y, LJ.m_iq, LJ.m_N0, LJ.m_N1, LJ.m_N2, LJ.m_N3, LJ.m_N4, LJ.m_P0,
      LJ.m_P1, LJ.m_P2, LJ.m_P3, LJ.m_P4]
    ring

/-- Zeros of the high-jet coefficients at low `k`. -/
theorem LJ.zeros (c : LJ) :
    (∀ k ≤ 1, c.E k 1 0 0 = c.E k 0 0 0 ∧ c.E k (-1) 0 0 = c.E k 0 0 0) ∧
    (∀ k ≤ 2, c.E k 0 1 0 = c.E k 0 0 0) ∧
    (∀ k ≤ 3, c.E k 0 0 1 = c.E k 0 0 0) ∧
    (∀ k ≤ 3, (c.E k 1 0 0 + c.E k (-1) 0 0) / 2 - c.E k 0 0 0 = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k hk
    interval_cases k
    · constructor <;> simp only [LJ.E_zero]
    · constructor <;> simp only [LJ.E_one]
  · intro k hk
    interval_cases k
    · simp only [LJ.E_zero]
    · simp only [LJ.E_one]
    · simp only [LJ.E_two] <;> ring
  · intro k hk
    interval_cases k
    · simp only [LJ.E_zero]
    · simp only [LJ.E_one]
    · simp only [LJ.E_two] <;> ring
    · simp only [LJ.E, ECE_eval_three, RJ_eval_0, RJ_eval_1, RJ_eval_2, FXJ_eval_1, FXJ_eval_2, FXJ_eval_3, IQ,
        LJ.m_Y, LJ.m_iq, LJ.m_N0, LJ.m_N1, LJ.m_N2, LJ.m_N3, LJ.m_P0, LJ.m_P1, LJ.m_P2, LJ.m_P3]
        <;> ring
  · intro k hk
    interval_cases k
    · simp only [LJ.E_zero] <;> ring
    · simp only [LJ.E_one] <;> ring
    · simp only [LJ.E_two] <;> ring
    · simp only [LJ.E, ECE_eval_three, RJ_eval_0, RJ_eval_1, RJ_eval_2, FXJ_eval_1, FXJ_eval_2, FXJ_eval_3, IQ,
        LJ.m_Y, LJ.m_iq, LJ.m_N0, LJ.m_N1, LJ.m_N2, LJ.m_N3, LJ.m_P0, LJ.m_P1, LJ.m_P2, LJ.m_P3]
        <;> ring

/-- The opaque data of a base valuation. -/
def ljOf (v : BA → ℝ) : LJ where
  Y := v .Y
  iq := 1 / (PJ 0).eval v
  N0 := (NJ 0).eval v
  N1 := (NJ 1).eval v
  N20 := (NJ 2).eval (setB v 0 0 0)
  n22 := v .rY
  N30 := (NJ 3).eval (setB v 0 0 0)
  n32 := -4 * v (.k 0) * v .rH
  n33 := v .rY
  N40 := (NJ 4).eval (setB v 0 0 0)
  n42 := -10 * v (.k 0) ^ 2 * v .rY - 10 * v (.k 1) * v .rH
  n43 := -5 * v (.k 0) * v .rH
  n44 := v .rY
  P0 := (PJ 0).eval v
  P1 := (PJ 1).eval v
  P20 := (PJ 2).eval (setB v 0 0 0)
  p22 := -v .rH
  P30 := (PJ 3).eval (setB v 0 0 0)
  p32 := -4 * v (.k 0) * v .rY
  p33 := -v .rH
  P40 := (PJ 4).eval (setB v 0 0 0)
  p42 := 10 * v (.k 0) ^ 2 * v .rH - 10 * v (.k 1) * v .rY
  p43 := -5 * v (.k 0) * v .rY
  p44 := -v .rH

theorem Ek_setB_eq {k : ℕ} (hk : k ≤ 4) (v : BA → ℝ) (t2 t3 t4 : ℝ) :
    Ek k (setB v t2 t3 t4) = (ljOf v).E k t2 t3 t4 := by
  refine ECE_eval_congr hk rfl ?_ ?_ ?_
  · show 1 / (PJ 0).eval (setB v t2 t3 t4) = 1 / (PJ 0).eval v
    rw [PJ_setB_0]
  · intro i hi
    show (NJ i).eval (setB v t2 t3 t4) = (ljOf v).m t2 t3 t4 (.N i)
    interval_cases i
    · exact NJ_setB_0 v t2 t3 t4
    · exact NJ_setB_1 v t2 t3 t4
    · exact NJ_setB_2 v t2 t3 t4
    · exact NJ_setB_3 v t2 t3 t4
    · exact NJ_setB_4 v t2 t3 t4
  · intro i hi
    show (PJ i).eval (setB v t2 t3 t4) = (ljOf v).m t2 t3 t4 (.P i)
    interval_cases i
    · exact PJ_setB_0 v t2 t3 t4
    · exact PJ_setB_1 v t2 t3 t4
    · exact PJ_setB_2 v t2 t3 t4
    · exact PJ_setB_3 v t2 t3 t4
    · exact PJ_setB_4 v t2 t3 t4

/-- **Shape of `Topᵏ Fx` in the high jets** (C:lem:id(e), F:lem:chart4). -/
theorem Ek_setB {k : ℕ} (hk : k ≤ 4) (v : BA → ℝ) (t2 t3 t4 : ℝ) :
    Ek k (setB v t2 t3 t4) = EA k v + EB2 k v * t2 + EB3 k v * t3 + EB4 k v * t4 + EQ k v * t2 ^ 2 := by
  simp only [EA, EB2, EB3, EB4, EQ, Ek_setB_eq hk]
  exact (ljOf v).shape hk t2 t3 t4

theorem Ek_split {k : ℕ} (hk : k ≤ 4) (v : BA → ℝ) :
    Ek k v = EA k v + EB2 k v * v (.b 2) + EB3 k v * v (.b 3) + EB4 k v * v (.b 4) + EQ k v * v (.b 2) ^ 2 := by
  have h := Ek_setB hk v (v (.b 2)) (v (.b 3)) (v (.b 4))
  rwa [setB_self] at h

theorem EB2_eq_zero {k : ℕ} (hk : k ≤ 1) (v : BA → ℝ) : EB2 k v = 0 := by
  have h := (ljOf v).zeros.1 k hk
  simp only [EB2, Ek_setB_eq (show k ≤ 4 by omega), h.1, h.2, sub_self, zero_div]

theorem EB3_eq_zero {k : ℕ} (hk : k ≤ 2) (v : BA → ℝ) : EB3 k v = 0 := by
  have h := (ljOf v).zeros.2.1 k hk
  simp only [EB3, EA, Ek_setB_eq (show k ≤ 4 by omega), h, sub_self]

theorem EB4_eq_zero {k : ℕ} (hk : k ≤ 3) (v : BA → ℝ) : EB4 k v = 0 := by
  have h := (ljOf v).zeros.2.2.1 k hk
  simp only [EB4, EA, Ek_setB_eq (show k ≤ 4 by omega), h, sub_self]

theorem EQ_eq_zero {k : ℕ} (hk : k ≤ 3) (v : BA → ℝ) : EQ k v = 0 := by
  have h := (ljOf v).zeros.2.2.2 k hk
  simp only [EQ, EA, Ek_setB_eq (show k ≤ 4 by omega)]
  exact h

/-! ### The level-2 coefficient `EB₂₂ = r² c_B` and its derivative -/

/-- `r = Y/Y′` and `c_B = ∂Fx/∂b₀ = rY·iq + N₀·rH·iq²`. -/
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

theorem EB2_two (v : BA → ℝ) : EB2 2 v = rr v ^ 2 * cB v := by
  simp only [EB2, Ek_setB_eq (show 2 ≤ 4 by norm_num), LJ.E_two, rr, cB, ljOf]
  ring

theorem ChartSys.hasDerivAt_EB22 {O : Set ℝ} (C : ChartSys O) {σ : ℝ} (hσ : σ ∈ O) :
    HasDerivAt (fun s => EB2 2 (C.env s)) (dEB22 (C.env σ)) σ := by
  have e : (fun s => EB2 2 (C.env s)) = fun s =>
      (C.menv s .Y * C.menv s .iq) ^ 2 *
        (C.rY s * C.menv s .iq + C.menv s (.N 0) * C.rH s * C.menv s .iq ^ 2) := by
    funext s
    rw [EB2_two, C.menv_eq_menvOf]
    rfl
  rw [e]
  have hY := C.menv_hasDerivAt hσ .Y
  have hq := C.menv_hasDerivAt hσ .iq
  have hN := C.menv_hasDerivAt hσ (.N 0)
  have hrY := C.hrY σ hσ
  have hrH := C.hrH σ hσ
  refine (((hY.mul hq).pow 2).mul ((hrY.mul hq).add ((hN.mul hrH).mul (hq.pow 2)))).congr_deriv ?_
  simp only [RM, eval_neg, eval_mul, eval_atom, dEB22, rr, cB, dcB, RJ_eval_1, IQ, C.menv_eq_menvOf]
  simp only [menvOf, ChartSys.env, Pi.mul_apply, Pi.add_apply, Pi.pow_apply]
  ring

/-- info: 'CWFlow.Hairclip.TipRay.Ek_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Ek_split

/-- info: 'CWFlow.Hairclip.TipRay.Ek_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Ek_congr

/-- info: 'CWFlow.Hairclip.TipRay.EB2_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms EB2_two

/-- info: 'CWFlow.Hairclip.TipRay.ChartSys.hasDerivAt_EB22' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ChartSys.hasDerivAt_EB22

end CWFlow.Hairclip.TipRay
