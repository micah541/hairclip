import CWFlow.Hairclip.TipRay.Split
import CWFlow.Hairclip.TipRay.RampBoxDefs
import CWFlow.Hairclip.SA.Consts

/-!
# TipRay A5, unit U2 (`R_A5/DESIGN_A5.md` §2.3): the fixed-number premise `ChartNum` of the chart block

Statements only (no proofs besides definitions). `ChartNum S D` is a statement about the shrinker `S` and the slow
data `D` only: it quantifies over reals `σ, α, w₀, w₁, w₂`; the shrinker atoms are the true functions of `S`.
True reading `cs = −σ_tip` only.

Certificates:
* ramp and core `σ ≤ 32`: `n1_chart.py` (pinned v39, `n1_chart_fin13v4c.json`);
* core `σ > 32` (two-zone box, F-2) and the shell 6-digit literals: the addendum stage
  `s1spec/step3nl_v4c_chart_addendum/out/chart_addendum.json` (sha256 8d25b31fd205…, not yet pinned);
* shell: `chart4_shell.py` / `fix13_v37chain/flux/out/chart4_shell.json` (pinned v39).

Deviation from DESIGN_A5 §2.3 (coordinator, Dec 8): the far-zone `CoreBox` bound on `|w₂|` is `0.6/31`, not `0.6/32`,
because `MemB2.s1` bounds `y·|w″|` with `y = x − 2.2490776515`, which can lie ~2e-11 below `σ` (addendum (a),
robustness variant `variant_alpha2.5e-4_w2_0.6over31`, which also covers `|α| ≤ 2.5e-4` on the far zone).

Records `writeup/lean_wp/TAKEOVER/W2A/`.
-/

open Set

noncomputable section

namespace CWFlow.Hairclip.TipRay

open CWFlow.Hairclip Step3 Step3.SA CE

/-- `P⁽ʲ⁾(x)`, `P = α ψ̂₃′ + α² ĥ₂′`. -/
def Pj (D : SlowData) (α : ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  α * iteratedDeriv (j + 1) D.psi3 x + α ^ 2 * iteratedDeriv (j + 1) D.h2 x

/-- The base jet at `σ` (`x = σ + cs`) of a curve with remainder jet `(w₀, w₁, w₂)`:
`u = w₀ + αψ̂₃ + α²ĥ₂`, `u′ = w₁ + P`, `u″ = w₂ + P′`; all higher `b`-jets are `0`. -/
def chartVal (S : Shrinker) (D : SlowData) (cs α σ w0 w1 w2 : ℝ) : BA → ℝ
  | .Y => S.rayY (S.Γ (σ + cs)) - (w0 + u0 D α (σ + cs)) * S.rayH (S.T (σ + cs))
  | .rY => S.rayY (S.T (σ + cs))
  | .rH => S.rayH (S.T (σ + cs))
  | .u => w0 + u0 D α (σ + cs)
  | .k i => iteratedDeriv i S.k (σ + cs)
  | .b 0 => w1 + Pj D α 0 (σ + cs)
  | .b 1 => w2 + Pj D α 1 (σ + cs)
  | .b (_ + 2) => 0

/-- Stirling numbers `S(k, 2)`, `S(k, 3)`, `S(k, 4)` for `k ≤ 4`. -/
def st2 : ℕ → ℝ | 2 => 1 | 3 => 3 | 4 => 7 | _ => 0
def st3 : ℕ → ℝ | 3 => 1 | 4 => 6 | _ => 0
def st4 : ℕ → ℝ | 4 => 1 | _ => 0

/-- `A_k`, `B_{k2}`, `B_{k3}`, `B_{k4}` of C:lem:id(e): `Topᵏ Fx − Dᵏb = A_k + Σ B_{ki} b_i (+ EQ·b₂²)`. -/
def Ak (k : ℕ) (σ : ℝ) (v : BA → ℝ) : ℝ := EA k v - ChartSys.Dat k σ (fun m => setB v 0 0 0 (.b m))
def Bk2 (k : ℕ) (σ : ℝ) (v : BA → ℝ) : ℝ := EB2 k v - st2 k * σ ^ 2
def Bk3 (k : ℕ) (σ : ℝ) (v : BA → ℝ) : ℝ := EB3 k v - st3 k * σ ^ 3
def Bk4 (k : ℕ) (σ : ℝ) (v : BA → ℝ) : ℝ := EB4 k v - st4 k * σ ^ 4

/-- `χ^add_k` (`k ≤ 3`): D-form split of C:lem:bd, `u‴ = w‴ + P″`, `u⁗ = w⁗ + P‴`,
`w‴ = (D²w′ − σw″)/σ²`, `w⁗ = (D³w′ − 3D²w′ + 2σw″)/σ³`. -/
def chiAddV (D : SlowData) (k : ℕ) (α cs σ w2 : ℝ) (v : BA → ℝ) : ℝ :=
  Ak k σ v + Bk2 k σ v * Pj D α 2 (σ + cs) + Bk3 k σ v * Pj D α 3 (σ + cs)
    - (Bk2 k σ v / σ - 2 * Bk3 k σ v / σ ^ 2) * w2
    + pExp ^ k * (Uprof α σ - Uprof α (v .Y))
def beta22V (σ : ℝ) (v : BA → ℝ) : ℝ := Bk2 2 σ v / σ ^ 2
def beta32V (σ : ℝ) (v : BA → ℝ) : ℝ := Bk2 3 σ v / σ ^ 2 - 3 * Bk3 3 σ v / σ ^ 3
def beta33V (σ : ℝ) (v : BA → ℝ) : ℝ := Bk3 3 σ v / σ ^ 3
/-- `Dβ₂₂`, `D = σ d/dσ`. -/
def dbeta22V (σ : ℝ) (v : BA → ℝ) : ℝ := (dEB22 v - 2 * σ) / σ - 2 * Bk2 2 σ v / σ ^ 2

/-- Two zones: `σ ≤ 32` (`x ≤ 34.25`) the verifier sups; `σ > 32` the member boxes B1(c) `w60`, `d1`, B2′ `s1`
(`y ≥ 31` for `σ > 32`; coordinator, see the module docstring). -/
def CoreBox (σ w0 w1 w2 : ℝ) : Prop :=
  (σ ≤ 32 → RampBox w0 w1 w2) ∧ (32 < σ → |w0| ≤ 1 / 2 ∧ |w1| ≤ 0.02 ∧ |w2| ≤ 0.6 / 31)

/-- Member boxes on the shell: B1(c) `w60`, `Be0`, B2′ `s1` with `y ≥ 54.75`. -/
def ShellBox (w0 w1 w2 : ℝ) : Prop := |w0| ≤ 1 / 2 ∧ |w1| ≤ 0.0153 ∧ |w2| ≤ 0.6 / 54.75

/-! Shell literals: the smallest 6-significant-digit decimals `≥` the pinned `chart4_shell.json` enclosures
(gate A0 §A.4; re-certified exactly in the addendum, `b_shell.literals`). -/

/-- @cert file=s1spec/step3nl_v4c_chart_addendum/out/chart_addendum.json key=b_shell.literals.Abar0..Abar4 raw=(1.6849117486140952e-44, 2.2597214457346088e-42, 3.0229871578335256e-40, 4.0756862749800153e-38, 5.545524119225127e-36) lit=(1.68492e-44, 2.25973e-42, 3.02299e-40, 4.07569e-38, 5.54553e-36) dir=up kind=c -/
def AshK : Fin 5 → ℝ := ![1.68492e-44, 2.25973e-42, 3.02299e-40, 4.07569e-38, 5.54553e-36]
/-- @cert file=s1spec/step3nl_v4c_chart_addendum/out/chart_addendum.json key=b_shell.literals.Bbar22 raw=3.540388602950622e-40 lit=3.54039e-40 dir=up kind=c -/
def Bsh22 : ℝ := 3.54039e-40
/-- @cert file=s1spec/step3nl_v4c_chart_addendum/out/chart_addendum.json key=b_shell.literals.Bbar32 raw=9.614823705885754e-38 lit=9.61483e-38 dir=up kind=c -/
def Bsh32 : ℝ := 9.61483e-38
/-- @cert file=s1spec/step3nl_v4c_chart_addendum/out/chart_addendum.json key=b_shell.literals.Bbar33 raw=2.586006216799253e-38 lit=2.58601e-38 dir=up kind=c -/
def Bsh33 : ℝ := 2.58601e-38
/-- @cert file=s1spec/step3nl_v4c_chart_addendum/out/chart_addendum.json key=b_shell.literals.Bbar42 raw=2.1823187125247575e-35 lit=2.18232e-35 dir=up kind=c -/
def Bsh42 : ℝ := 2.18232e-35
/-- @cert file=s1spec/step3nl_v4c_chart_addendum/out/chart_addendum.json key=b_shell.literals.Bbar43 raw=8.832213968481104e-36 lit=8.83222e-36 dir=up kind=c -/
def Bsh43 : ℝ := 8.83222e-36
/-- @cert file=s1spec/step3nl_v4c_chart_addendum/out/chart_addendum.json key=b_shell.literals.Bbar44 raw=1.7712175377261657e-36 lit=1.77122e-36 dir=up kind=c -/
def Bsh44 : ℝ := 1.77122e-36
/-- @cert file=s1spec/step3nl_v4c_chart_addendum/out/chart_addendum.json key=b_shell.literals.B422 raw=1.3968402262540758e-36 lit=1.39685e-36 dir=up kind=c -/
def Bsh422 : ℝ := 1.39685e-36
/-- @cert file=s1spec/step3nl_v4c_chart_addendum/out/chart_addendum.json key=b_shell.literals.e raw=1.6036743440259826e-44 lit=1.60368e-44 dir=up kind=c -/
def eSh : ℝ := 1.60368e-44
/-- @cert file=s1spec/step3nl_v4c_chart_addendum/out/chart_addendum.json key=b_shell.literals.eps_c raw=3.919780809153877e-44 lit=3.91979e-44 dir=up kind=c -/
def epsSh : ℝ := 3.91979e-44
/-- @cert file=s1spec/step3nl_v4c_chart_addendum/out/chart_addendum.json key=b_shell.literals.rho_meas raw=2.220446049250314e-16 lit=2.22045e-16 dir=up kind=c -/
def rhoSh : ℝ := 2.22045e-16

/-- **The fixed-number premise of the chart block** (true reading `cs = −σ_tip`). A statement about `S` and `D` only.
Certificates: `n1_chart.py` (ramp, core `σ ≤ 32`), the two-zone core addendum (core `σ > 32`), `chart4_shell.py`
(shell). -/
structure ChartNum (S : Shrinker) (D : SlowData) : Prop where
  /-- C:lem:bd(ii), `χ^add_k`: sup and `W`-integral through one majorant `M` (the certificate's cell step function). -/
  ramp_chi : ∀ k : Fin 4, ∃ M : ℝ → ℝ,
    IntervalIntegrable (fun σ => wW (σ + -S.sigmaTip) * M σ ^ 2) MeasureTheory.volume (14 - ws19) (28 + ws19) ∧
    (∫ σ in (14 - ws19)..(28 + ws19), wW (σ + -S.sigmaTip) * M σ ^ 2) ≤ XRamp k ∧
    ∀ σ ∈ Icc (14 - ws19) (28 + ws19), M σ ≤ chiRamp k ∧
      ∀ α w0 w1 w2 : ℝ, |α| ≤ alpha1 → RampBox w0 w1 w2 →
        |chiAddV D k α (-S.sigmaTip) σ w2 (chartVal S D (-S.sigmaTip) α σ w0 w1 w2)| ≤ M σ
  /-- C:lem:bd(ii), the other ramp quantities. -/
  ramp_jet : ∀ σ ∈ Icc (14 - ws19) (28 + ws19), ∀ α w0 w1 w2 : ℝ, |α| ≤ alpha1 → RampBox w0 w1 w2 →
    |beta22V σ (chartVal S D (-S.sigmaTip) α σ w0 w1 w2)| ≤ b22R ∧
    |beta32V σ (chartVal S D (-S.sigmaTip) α σ w0 w1 w2)| ≤ b32R ∧
    |beta33V σ (chartVal S D (-S.sigmaTip) α σ w0 w1 w2)| ≤ b33R ∧
    |dbeta22V σ (chartVal S D (-S.sigmaTip) α σ w0 w1 w2)| ≤ db22R ∧
    |chartVal S D (-S.sigmaTip) α σ w0 w1 w2 .Y - σ| ≤ eR ∧
    |chartVal S D (-S.sigmaTip) α σ w0 w1 w2 .Y /
        (σ * (PJ 0).eval (chartVal S D (-S.sigmaTip) α σ w0 w1 w2)) - 1| ≤ epsR ∧
    ∀ m : ℕ, m ≤ 3 →
      (PJ 0).eval (chartVal S D (-S.sigmaTip) α σ w0 w1 w2) *
          (σ / chartVal S D (-S.sigmaTip) α σ w0 w1 w2 .Y) ^ (2 * m) *
          wW (chartVal S D (-S.sigmaTip) α σ w0 w1 w2 .Y + -S.sigmaTip) / wW (σ + -S.sigmaTip) ≤ 1 + rhoR
  /-- C:lem:bd(iii), levels 0, 1, two-zone box. -/
  core : ∀ σ ∈ Icc (28 : ℝ) 60, ∀ α w0 w1 w2 : ℝ, |α| ≤ alpha1 → CoreBox σ w0 w1 w2 →
    |chartVal S D (-S.sigmaTip) α σ w0 w1 w2 .Y - σ| ≤ eC ∧
    |chiAddV D 0 α (-S.sigmaTip) σ w2 (chartVal S D (-S.sigmaTip) α σ w0 w1 w2)| ≤ chiC0 ∧
    |chiAddV D 1 α (-S.sigmaTip) σ w2 (chartVal S D (-S.sigmaTip) α σ w0 w1 w2)| ≤ chiC1
  /-- F:lem:chart4: `x`-derivative form, levels `0..4`, box level `|α| ≤ 2.5·10⁻⁴`, member boxes. -/
  shell : ∀ σ ∈ Icc (54.75 : ℝ) 57.76, ∀ α w0 w1 w2 : ℝ, |α| ≤ 2.5e-4 → ShellBox w0 w1 w2 →
    (∀ k : Fin 5, |Ak k σ (chartVal S D (-S.sigmaTip) α σ w0 w1 w2)
        + pExp ^ (k : ℕ) * (Uprof α σ - Uprof α (chartVal S D (-S.sigmaTip) α σ w0 w1 w2 .Y))| ≤ AshK k) ∧
    |Bk2 2 σ (chartVal S D (-S.sigmaTip) α σ w0 w1 w2)| ≤ Bsh22 ∧
    |Bk2 3 σ (chartVal S D (-S.sigmaTip) α σ w0 w1 w2)| ≤ Bsh32 ∧
    |Bk3 3 σ (chartVal S D (-S.sigmaTip) α σ w0 w1 w2)| ≤ Bsh33 ∧
    |Bk2 4 σ (chartVal S D (-S.sigmaTip) α σ w0 w1 w2)| ≤ Bsh42 ∧
    |Bk3 4 σ (chartVal S D (-S.sigmaTip) α σ w0 w1 w2)| ≤ Bsh43 ∧
    |Bk4 4 σ (chartVal S D (-S.sigmaTip) α σ w0 w1 w2)| ≤ Bsh44 ∧
    |EQ 4 (chartVal S D (-S.sigmaTip) α σ w0 w1 w2)| ≤ Bsh422 ∧
    |chartVal S D (-S.sigmaTip) α σ w0 w1 w2 .Y - σ| ≤ eSh ∧
    |chartVal S D (-S.sigmaTip) α σ w0 w1 w2 .Y /
        (σ * (PJ 0).eval (chartVal S D (-S.sigmaTip) α σ w0 w1 w2)) - 1| ≤ epsSh ∧
    ∀ m : ℕ, m ≤ 8 →
      (PJ 0).eval (chartVal S D (-S.sigmaTip) α σ w0 w1 w2) *
          (σ / chartVal S D (-S.sigmaTip) α σ w0 w1 w2 .Y) ^ m ≤ 1 + rhoSh ∧
      (chartVal S D (-S.sigmaTip) α σ w0 w1 w2 .Y / σ) ^ m /
          (PJ 0).eval (chartVal S D (-S.sigmaTip) α σ w0 w1 w2) ≤ 1 + rhoSh

#print ChartNum

end CWFlow.Hairclip.TipRay
