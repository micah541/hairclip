import CWFlow.Hairclip.EIS.Defs

/-!
# W1C (TAKEOVER wave 1): pointwise coefficient functions of flux lemma v2 on `OR = [57, 60]`

Definitions only. Sources: `flux2_lemma_v44.tex` Lemma `F:lem:def`, Lemma `F:lem:flux` (a), (b), Table `F:tab:X`;
stage X1 `flux2_forms.py` (b), (c) and stage X2 `flux2_coef.py` #2, #6.

* `coefD2 i` = the coefficient of `g^{(i)}` in `D₂v = v⁗ − 2ψ′v‴ + (ψ′² − ψ″)v″`, `v = ζg` (`flux2_forms.py` (c1)).
* `kap2` = `2ζζ′ − ψ′ζ²`, so `(Wζv)′ = W(ζ²g′ + kap2·g)` (`flux2_forms.py` (c3)).
* `pc00, pc10, pc20, pc21` = `c_ab/W` for the reduced level-0 form of `W ζ g (J K₄g + J′K₃g + k²K₂g + C_eff ζ′g)`
  after the single integration by parts `∫ 4Wζζ′J g g‴ = −∫ (4Wζζ′J)′ g g″ − ∫ 4Wζζ′J g′g″` (both boundary terms vanish:
  `ζ′(57) = 0`, `ζ(60) = 0`). With `W′/W = −ψ′` these equal the srepr forms of `flux2_forms.pkl` exactly
  (`s1spec/writeup/lean_wp/TAKEOVER/W1C/tools/check_pairs.py`, sympy `simplify(difference) = 0` for all four pairs).
  `J = j = 1 − c`, `J′ = j′`, `C_eff = 7km + q/4 − (aQ_u + bC_u)`.
-/

noncomputable section

namespace CWFlow.Hairclip.Flux3

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.K6 CWFlow.Hairclip.EIS

/-- `s₁ = S^V_1 / 54.75`, the bound of `|g′| = |w″|` on `OR` (box (B-e), `54.75 ≤ y` on `OR`). -/
def s1F : ℝ := 0.6 / 54.75

/-- `W″/W = ψ′² − ψ″`. -/
def psi2W (x : ℝ) : ℝ := dpsi x ^ 2 - psiP2 x

/-- Coefficient of `g^{(i)}` in `D₂v` (`flux2_forms.py` (c1); `i = 4`: `ζ`). -/
def coefD2 : ℕ → ℝ → ℝ
  | 0, x => zj 4 x - 2 * dpsi x * zj 3 x + psi2W x * zj 2 x
  | 1, x => 4 * zj 3 x - 6 * dpsi x * zj 2 x + 2 * psi2W x * zj 1 x
  | 2, x => 6 * zj 2 x - 6 * dpsi x * zj 1 x + psi2W x * zeta x
  | 3, x => 4 * zj 1 x - 2 * dpsi x * zeta x
  | _, x => zeta x

/-- `ϰ₂`-function: `(Wζv)′/W = ζ²g′ + kap2·g`. -/
def kap2 (x : ℝ) : ℝ := 2 * zeta x * zj 1 x - dpsi x * zeta x ^ 2

/-- Reduced level-0 pair `(2,0)` (`g″g`), divided by `W`. -/
def pc20 (x J J' : ℝ) : ℝ :=
  J * (2 * zeta x * zj 2 x - 4 * zj 1 x ^ 2 + 4 * dpsi x * zeta x * zj 1 x) - zeta x * zj 1 x * J'

/-- Reduced level-0 pair `(2,1)` (`g″g′`), divided by `W`. -/
def pc21 (x J : ℝ) : ℝ := -4 * zeta x * zj 1 x * J

/-- Reduced level-0 pair `(1,0)` (`g′g`), divided by `W`. -/
def pc10 (S : Shrinker) (x J J' : ℝ) : ℝ :=
  4 * zeta x * zj 3 x * J + 3 * zeta x * zj 2 x * J' + 2 * zeta x * zj 1 x * S.k x ^ 2

/-- Reduced level-0 pair `(0,0)` (`g²`), divided by `W`; `Ce` is `C_eff`. -/
def pc00 (S : Shrinker) (x J J' Ce : ℝ) : ℝ :=
  zeta x * zj 4 x * J + zeta x * zj 3 x * J' + S.k x ^ 2 * zeta x * zj 2 x + zeta x * zj 1 x * Ce

end CWFlow.Hairclip.Flux3
