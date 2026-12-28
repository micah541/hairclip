import CWFlow.Hairclip.P2T.Frame
import CWFlow.Hairclip.P2T.Ray
import CWFlow.Hairclip.P2T.Cyl

/-!
# P2T 8: the certificate of the hand-off (Lean form of C6 of `P2NEW/CERTS_v3.md`)

All data are explicit functions of one or two real variables; every clause quantifies over real numbers only (points `x`, `σ`, `s`, a frame
`q = (x_c, L, α)` in a cube, a complex number `g` and four real numbers `a₀, …, a₃` within given distances of the base curve and of its angle jets).
No clause mentions the flow, a chart, or a root of the base problem.
-/

open Set Real Filter
open scoped Topology ContDiff ComplexConjugate InnerProductSpace

noncomputable section

namespace CWFlow.Hairclip.P2T

open CWFlow.Hairclip Step3 MeasureTheory

local notation "⟪" x ", " y "⟫" => inner ℝ x y

/-- The base arc on `[0, XB]` and the errors: `ft j` = `j`-th derivative of the tangent angle (`-π/2` at the tip), `gt` = curve with tip at `0`,
`U j`, `dg` = bounds of the deviation of the true arc. -/
structure Base where
  ft : ℕ → ℝ → ℝ
  gt : ℝ → ℂ
  U : ℕ → ℝ → ℝ
  dg : ℝ → ℝ
  XB : ℝ

/-- The numbers `(g, a₀, …, a₃)` are admissible at `x`. -/
structure Adm (b : Base) (x : ℝ) (g : ℂ) (a : ℕ → ℝ) : Prop where
  x_nn : 0 ≤ x
  x_le : x ≤ b.XB
  jet : ∀ j ≤ 3, |a j - b.ft j x| ≤ b.U j x
  pos : ‖g - b.gt x‖ ≤ b.dg x

/-- The point in the frame `q = (x_c, L, α)`. -/
def zF (q : Fin 3 → ℝ) (g : ℂ) : ℂ := (g - ((q 0 : ℝ) : ℂ)) / ((q 1 : ℝ) : ℂ)

/-- Admissible numbers at the foot of the normal line of `S` at `σ`. -/
structure TipAdm (S : Shrinker) (b : Base) (r δ : ℝ → ℝ) (q : Fin 3 → ℝ) (σ x : ℝ) (g : ℂ) (a : ℕ → ℝ) : Prop where
  adm : Adm b x g a
  win : |x - r σ| ≤ 2 * δ σ * q 1
  foot : ⟪zF q g - S.Γ σ, S.T σ⟫ = 0

/-- `h^{(j)}` from the numbers `a_i` in place of the angle jets. -/
def HjA (a : ℕ → ℝ) (r β : ℝ) (j : ℕ) : ℝ := Hj (fun i _ => a i) r β j 0
/-- `u^{(j)}(σ)` from `U = u(σ)` and the numbers `a_i`. -/
def uA (S : Shrinker) (v σ U : ℝ) (a : ℕ → ℝ) (j : ℕ) : ℝ := uJ S v (fun i _ => a i) (fun _ => U) (fun _ => 0) j σ

/-- **Tip part** (C6 tip, frame, alpha, Lam). -/
structure TipCert (S : Shrinker) (D : SlowData) (b : Base) (q₀ : Fin 3 → ℝ) (R : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ)
    (r δ η d0 d1 e wc we : ℝ → ℝ) (M : ℕ → ℝ → ℝ) : Prop where
  chi_rng : 0 ≤ S.xChi1 ∧ S.xChi1 ≤ 60
  L_pos : ∀ q ∈ Metric.closedBall q₀ R, 0 < q 1
  r_cont : Continuous r
  r_odd : ∀ σ, r (-σ) = -r σ
  r_rng : ∀ σ ∈ Icc (0 : ℝ) 60, 0 ≤ r σ ∧ ∀ q ∈ Metric.closedBall q₀ R, r σ + 2 * δ σ * q 1 ≤ b.XB
  δ_pos : ∀ σ ∈ Icc (0 : ℝ) 60, 0 < δ σ
  dist : ∀ σ ∈ Icc (0 : ℝ) 60, ∀ q ∈ Metric.closedBall q₀ R, ∀ g : ℂ, ‖g - b.gt (r σ)‖ ≤ b.dg (r σ) → ‖zF q g - S.Γ σ‖ ≤ δ σ
  ang : ∀ σ ∈ Icc (0 : ℝ) 60, ∀ q ∈ Metric.closedBall q₀ R, ∀ x a₀ : ℝ, |x - r σ| ≤ 2 * δ σ * q 1 → |a₀ - b.ft 0 (|x|)| ≤ b.U 0 (|x|) →
    |(if 0 ≤ x then a₀ else -π - a₀) - thS S σ| ≤ η σ
  η_le : ∀ σ ∈ Icc (0 : ℝ) 60, η σ ≤ 9 / 10
  ku : ∀ σ ∈ Icc (0 : ℝ) 60, |S.k σ| * (3 * δ σ) ≤ 1 / 2
  du : ∀ σ ∈ Icc (0 : ℝ) 60, (1 + |S.k σ| * (3 * δ σ)) * Real.tan (η σ) ≤ 1
  frame : FrameNum S D A (q₀ 2) R d0 d1 e wc we
  dq : ∀ σ ∈ Icc 0 S.xChi1, ∀ q ∈ Metric.closedBall q₀ R, ∀ x g a, TipAdm S b r δ q σ x g a →
    |duF S σ (q 1) (Real.tan (a 0 - thS S σ)) (zF q g) 1 0 - d0 σ| + |duF S σ (q 1) (Real.tan (a 0 - thS S σ)) (zF q g) 0 1 - d1 σ| ≤ e σ
  w0 : ∀ σ ∈ Icc 0 S.xChi1, ∀ x g a, TipAdm S b r δ q₀ σ x g a →
    |⟪zF q₀ g - S.Γ σ, S.nu σ⟫ - q₀ 2 * D.psi3 σ - q₀ 2 ^ 2 * D.h2 σ - wc σ| ≤ we σ
  alpha : ∀ q ∈ Metric.closedBall q₀ R, |q 2| ≤ alpha1
  iE : ∀ i < 2, IntervalIntegrable (M i) volume 0 S.xChi1
  iI : ∀ i, 2 ≤ i → i < 4 → IntervalIntegrable (M i) volume xIR0 xOR1
  lamE : ∀ i < 2, ∀ σ ∈ Ioo 0 S.xChi1, ∀ q ∈ Metric.closedBall q₀ R, ∀ x g a, TipAdm S b r δ q σ x g a →
    lamI S σ (wJ D (q 2) σ (uA S (1 / q 1) σ ⟪zF q g - S.Γ σ, S.nu σ⟫ a)) i ≤ M i σ
  lamI' : ∀ i, 2 ≤ i → i < 4 → ∀ σ ∈ Ioo xIR0 xOR1, ∀ q ∈ Metric.closedBall q₀ R, ∀ x g a, TipAdm S b r δ q σ x g a →
    lamI S σ (wJ D (q 2) σ (uA S (1 / q 1) σ ⟪zF q g - S.Γ σ, S.nu σ⟫ a)) i ≤ M i σ
  lam : (∫ σ in (0 : ℝ)..S.xChi1, M 0 σ) + epsE * (∫ σ in (0 : ℝ)..S.xChi1, M 1 σ)
      + muL * ((∫ σ in xIR0..xOR1, M 2 σ) + epsI * ∫ σ in xIR0..xOR1, M 3 σ) ≤ sqrtLam1 ^ 2

/-- **Ray part** (C6 ray, shells). `XL`: a point of the arc past `y = 14` that is still on the tip chart. -/
structure RayCert (S : Shrinker) (b : Base) (q₀ : Fin 3 → ℝ) (R : ℝ) (r δ : ℝ → ℝ) (β X0 XL X1 : ℝ) (M : ℕ → ℝ → ℝ) (W3 : ℝ → ℝ) (n3 : ℝ) : Prop where
  dir : S.rayDir = Complex.exp ((β : ℂ) * Complex.I)
  rng : 0 ≤ X0 ∧ X0 ≤ XL ∧ XL ≤ X1 ∧ X1 ≤ b.XB
  cos_pos : ∀ x ∈ Icc X0 X1, ∀ a₀ : ℝ, |a₀ - b.ft 0 x| ≤ b.U 0 x → 0 < cos (a₀ - β)
  y0 : ∀ q ∈ Metric.closedBall q₀ R, ∀ g : ℂ, ‖g - b.gt X0‖ ≤ b.dg X0 → S.rayY (zF q g) ≤ 14
  yL : ∀ q ∈ Metric.closedBall q₀ R, ∀ g : ℂ, ‖g - b.gt XL‖ ≤ b.dg XL → 14 ≤ S.rayY (zF q g)
  tipL : ∀ q ∈ Metric.closedBall q₀ R, XL ≤ r 60 - 2 * δ 60 * q 1
  y1 : ∀ q ∈ Metric.closedBall q₀ R, ∀ g : ℂ, ‖g - b.gt X1‖ ≤ b.dg X1 → 700 ≤ S.rayY (zF q g)
  iM : ∀ j ≤ 3, IntervalIntegrable (M j) volume (Real.log 14) (Real.log 700)
  bM : ∀ j ≤ 2, ∀ s ∈ Ioo (Real.log 14) (Real.log 700), ∀ q ∈ Metric.closedBall q₀ R, ∀ x ∈ Icc X0 X1, ∀ g a, Adm b x g a →
    S.rayY (zF q g) = Real.exp s → 28 / Real.exp s * rayZ (q 2) (Real.exp s) (HjA a (1 / q 1) β) j ^ 2 ≤ M j s
  /-- `j = 3`: the pointwise majorant only at the base value of `θ‴`; its error enters by the weighted norm `n3` (`CERTS_v3.md`, C6, amendment). -/
  bM3 : ∀ s ∈ Ioo (Real.log 14) (Real.log 700), ∀ q ∈ Metric.closedBall q₀ R, ∀ x ∈ Icc X0 X1, ∀ g a, Adm b x g a → a 3 = b.ft 3 x →
    S.rayY (zF q g) = Real.exp s → 28 / Real.exp s * rayZ (q 2) (Real.exp s) (HjA a (1 / q 1) β) 3 ^ 2 ≤ M 3 s
  h2 : ∀ j < 3, ∫ s in Real.log 14..Real.log 60, M j s ≤ H2thr j
  h2f : ∀ j < 3, ∫ s in Real.log 60..Real.log 700, M j s ≤ H2fthr j
  h3 : ∀ yw ∈ Icc yWin0 yWin1, ∀ j < 3, ∫ s in Real.log yw..Real.log (3 / 2 * yw), M j s ≤ H3thr j
  c3 : ∀ yw ∈ Icc yWin0 yWin1, ∃ C : ℝ, 0 ≤ C ∧
    (∀ q ∈ Metric.closedBall q₀ R, ∀ x ∈ Icc X0 X1, ∀ g a, Adm b x g a → S.rayY (zF q g) ∈ Icc yw (3 / 2 * yw) →
      28 * S.rayY (zF q g) ^ 4 * (cos (a 0 - β))⁻¹ ^ 10 * q 1 ^ 5 ≤ C ^ 2 * W3 x) ∧
    (√(∫ s in Real.log yw..Real.log (3 / 2 * yw), M 3 s) + C * n3) ^ 2 ≤ H3thr 3

/-- The numbers of one family of cylinders. -/
structure CylData where
  a : ℝ
  b : ℝ
  k0 : ℝ
  k1 : ℝ
  k2 : ℝ
  e3 : ℝ
  G : ℝ
  r0 : ℝ
  r1 : ℝ
  Q : ℝ
  κ0 : ℝ
  κ1 : ℝ
  κ2 : ℝ

/-- The hull of the curvature jets over all windows with centre in `[a, b]`, and the range of the speed in the unit `Lrel`. -/
structure HullCert (b : Base) (q₀ : Fin 3 → ℝ) (R Lrel : ℝ) (c : CylData) : Prop where
  rng : 0 ≤ c.a - c.G ∧ c.b + c.G ≤ b.XB
  hull : ∀ x ∈ Icc (c.a - c.G) (c.b + c.G), ∀ a : ℕ → ℝ, (∀ j ≤ 3, |a j - b.ft j x| ≤ b.U j x) → |a 1| ≤ c.k0 ∧ |a 2| ≤ c.k1 ∧ |a 3| ≤ c.k2
  speed : ∀ q ∈ Metric.closedBall q₀ R, c.r0 ≤ 1 / (Lrel * q 1) ∧ 1 / (Lrel * q 1) ≤ c.r1

/-- **Cylinder part** (C6 cyl): `cK`, `cC`, `cF` = data for the centre `y = 200`, the cone family, the far family. -/
structure CylCert (S : Shrinker) (b : Base) (q₀ : Fin 3 → ℝ) (R X0 X1 : ℝ) (cK cC cF : CylData) : Prop where
  hK : HullCert b q₀ R 50 cK
  hC : HullCert b q₀ R coneFam.Lrel cC
  hF : HullCert b q₀ R farFam.Lrel cF
  nK : CylNum 3 cK.k0 cK.k1 cK.k2 cK.e3 cK.G cK.r0 cK.r1 cK.Q cK.κ0 cK.κ1 cK.κ2
  nK4 : cylB cK.k0 cK.G cK.Q cK.κ0 cK.κ1 cK.κ2 4 ≤ 6 / 100
  nC : FamNum coneFam cC.k0 cC.k1 cC.k2 cC.e3 cC.G cC.r0 cC.r1 cC.Q cC.κ0 cC.κ1 cC.κ2
  nF : FamNum farFam cF.k0 cF.k1 cF.k2 cF.e3 cF.G cF.r0 cF.r1 cF.Q cF.κ0 cF.κ1 cF.κ2
  inX : cK.a ∈ Icc X0 X1 ∧ cC.a ∈ Icc X0 X1 ∧ cF.a ∈ Icc X0 X1
  top : X1 ≤ cK.b ∧ X1 ≤ cC.b
  yK : ∀ q ∈ Metric.closedBall q₀ R, ∀ g : ℂ, ‖g - b.gt cK.a‖ ≤ b.dg cK.a → S.rayY (zF q g) ≤ 200
  yC : ∀ q ∈ Metric.closedBall q₀ R, ∀ g : ℂ, ‖g - b.gt cC.a‖ ≤ b.dg cC.a → S.rayY (zF q g) ≤ coneR0
  yF : ∀ q ∈ Metric.closedBall q₀ R, ∀ g : ℂ, ‖g - b.gt cF.a‖ ≤ b.dg cF.a → S.rayY (zF q g) ≤ farR0

/-- **The deviation of the true arc from the base** (output of the energy argument): angle jets `φ j`, curve `g` with tip at `0`, far axis point `l`. -/
structure Near (b : Base) (X1 : ℝ) (W3 : ℝ → ℝ) (n3 : ℝ) (cK cC cF : CylData) (φ : ℕ → ℝ → ℝ) (g : ℝ → ℂ) (l : ℝ) : Prop where
  adm : ∀ x ∈ Icc 0 b.XB, Adm b x (g x) fun j => φ j x
  l_rng : X1 ≤ l ∧ l ≤ cF.b
  L2 : ∀ c ∈ [cK, cC, cF], ∀ xc ∈ Icc c.a c.b, xc ≤ l → ∫ x in (xc - c.G)..(xc + c.G), φ 4 x ^ 2 ≤ c.e3
  n3_nn : 0 ≤ n3
  W3_nn : ∀ x ∈ Icc 0 b.XB, 0 ≤ W3 x
  W3_cont : ContinuousOn (fun x => W3 x * (φ 3 x - b.ft 3 x) ^ 2) (Icc 0 b.XB)
  D3 : ∫ x in (0 : ℝ)..b.XB, W3 x * (φ 3 x - b.ft 3 x) ^ 2 ≤ n3 ^ 2

end CWFlow.Hairclip.P2T
