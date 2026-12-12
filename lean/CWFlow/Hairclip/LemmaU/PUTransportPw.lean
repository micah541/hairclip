import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Lemma U, unit M4a (part 2): the pointwise real inequality of Lemma T

Records `s1spec/writeup/lean_wp/TAKEOVER/LU_M4A/`. `LU:n` = `lemmaU_v44.tex` line `n`. New file, light (Mathlib only).

All quantities are real numbers at a fixed `s` of the support (`e^{−s} ≤ 1/28`):
`E = η²`, `C = χ²`, `dE, dC` their `s`-derivatives, `W = W(s − s_ρ)`, `Wp = W′`, `D = D(s)`, `dD = D′ = −4gε`,
`φ`, `dφ = −K_b x φ` (`x = e^{−s}`, `ε = e^{−4s}`), `Ψ = E C W D φ`, `Ψ′` the product-rule derivative,
`c = c₀ − β₀x` (`c₀ = ¼ − a`), `β = β₀x`, `z = z_j`, `zo = z₁` (for the `C₂₁ = 1` coupling at `j = 2`).
The mixed term `m_j = jj·z − dl·zo` is `(0, z₁, 2z₂ − z₁)` at `j = 0, 1, 2` (`jj = j`, `dl = δ_{j2}`).

`pw_main` is Lemma T (i)–(iv) pointwise (`LU:110–126`): the left side is `∂_τΨ z² + (cΨ′ + βΨ) z² − 2βΨ z m_j`
(the integrand of `∫∂_τΨ z² + 2∫Ψ z(−∂^j(cz₁))` minus the exact derivative of `−cΨz²`).
-/

open Real

noncomputable section

namespace CWFlow.Hairclip.Step3.LemmaU.PU

theorem pw_main (E C dE dC W Wp D dD φ dφ x ε z zo c0 β0 ab g Kb Γ nj dl Cj jj : ℝ)
    (hE : 0 ≤ E) (hC0 : 0 ≤ C) (hC1 : C ≤ 1) (hdE : 0 ≤ dE) (hW : 0 < W) (hD : 0 < D) (hφ : 0 < φ)
    (hx : 0 < x) (hx28 : x ≤ 1 / 28) (hε : 0 < ε) (hg : 0 ≤ g) (hKb : 0 ≤ Kb)
    (hdD : dD = g * (ε * (-4))) (hdφ : dφ = φ * (Kb * (x * (-1))))
    (hΓ : |Wp * D + W * dD| ≤ Γ * (W * D))
    (hab : 0 ≤ ab) (hab8 : ab ≤ 1 / 8) (hc0lo : 1 / 4 - ab ≤ c0) (hc0hi : c0 ≤ 1 / 4 + ab)
    (hβ : |β0| ≤ ab) (hn : |2 * jj - 1| ≤ nj) (hdl : 0 ≤ dl) (hCj : Γ + nj + dl ≤ Cj) :
    (-c0 * (E * (dC * W + C * Wp) * D * φ)) * z ^ 2
      + ((c0 - β0 * x) * (dE * C * W * D * φ + E * dC * W * D * φ + E * C * Wp * D * φ + E * C * W * dD * φ
            + E * C * W * D * dφ) + β0 * x * (E * C * W * D * φ)) * z ^ 2
      - 2 * (β0 * x) * (E * C * W * D * φ) * z * (jj * z - dl * zo)
    ≤ (1 / 4 + ab + ab / 28) * (dE * (W * D * φ) * z ^ 2)
      - (1 - 4 * ab) * g * (ε * E * C * W * φ * z ^ 2)
      - (((1 / 4 - ab) * Kb - ab * (Cj + Kb / 28)) * (x * (E * C * W * D * φ) * z ^ 2))
      + dl * (ab * (x * (E * C * W * D * φ) * zo ^ 2))
      + ab * (x * |dC| * E * (W * D * φ) * z ^ 2) := by
  have hP0 : 0 < W * D * φ := by positivity
  obtain ⟨P, hP⟩ : ∃ P, P = W * D * φ := ⟨_, rfl⟩
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ, Ψ = E * C * W * D * φ := ⟨_, rfl⟩
  have hPsi : Ψ = E * C * P := by rw [hΨ, hP]; ring
  have hPpos : 0 < P := by rw [hP]; exact hP0
  have hΨ0 : 0 ≤ Ψ := by rw [hPsi]; positivity
  have hz2 : 0 ≤ z ^ 2 := sq_nonneg z
  have hc0pos : 0 < c0 := by linarith
  rw [← hΨ, ← hP]
  have key : (-c0 * (E * (dC * W + C * Wp) * D * φ)) * z ^ 2
      + ((c0 - β0 * x) * (dE * C * W * D * φ + E * dC * W * D * φ + E * C * Wp * D * φ + E * C * W * dD * φ
            + E * C * W * D * dφ) + β0 * x * Ψ) * z ^ 2
      - 2 * (β0 * x) * Ψ * z * (jj * z - dl * zo)
      = c0 * (dE * C * P) * z ^ 2 - c0 * (4 * (g * (ε * E * C * W * φ * z ^ 2)))
        - c0 * (Kb * (x * Ψ * z ^ 2))
        - (β0 * x) * ((dE * C * P + E * dC * P + E * C * (Wp * D + W * dD) * φ) - Kb * x * Ψ - Ψ + 2 * jj * Ψ) * z ^ 2
        + dl * (2 * (β0 * x) * Ψ * z * zo) := by
    rw [hdD, hdφ]; subst hP hΨ; ring
  refine (le_of_eq key).trans ?_
  have hXa0 : 0 ≤ dE * P * z ^ 2 := by positivity
  have hXd0 : 0 ≤ g * (ε * E * C * W * φ * z ^ 2) := by positivity
  have hXs0 : 0 ≤ x * Ψ * z ^ 2 := by positivity
  have hXo0 : 0 ≤ x * Ψ * zo ^ 2 := by positivity
  have hXc0 : 0 ≤ x * |dC| * E * P * z ^ 2 := by positivity
  -- A1
  have h1 : dE * C * P * z ^ 2 ≤ dE * P * z ^ 2 := by
    have : dE * C * P ≤ dE * P := by
      have := mul_nonneg (mul_nonneg hdE hPpos.le) (sub_nonneg.2 hC1)
      linarith
    exact mul_le_mul_of_nonneg_right this hz2
  have A1 : c0 * (dE * C * P) * z ^ 2 ≤ (1 / 4 + ab) * (dE * P * z ^ 2) := by
    have h2 : 0 ≤ dE * C * P * z ^ 2 := by positivity
    calc c0 * (dE * C * P) * z ^ 2 = c0 * (dE * C * P * z ^ 2) := by ring
      _ ≤ (1 / 4 + ab) * (dE * P * z ^ 2) := mul_le_mul hc0hi h1 h2 (by linarith)
  -- A2
  have A2 : c0 * (4 * (g * (ε * E * C * W * φ * z ^ 2))) ≥ (1 - 4 * ab) * (g * (ε * E * C * W * φ * z ^ 2)) := by
    have := mul_nonneg (by linarith : (0:ℝ) ≤ 4 * c0 - (1 - 4 * ab)) hXd0
    linarith
  -- A3
  have A3 : c0 * (Kb * (x * Ψ * z ^ 2)) ≥ (1 / 4 - ab) * (Kb * (x * Ψ * z ^ 2)) := by
    have h0 : 0 ≤ Kb * (x * Ψ * z ^ 2) := by positivity
    have := mul_nonneg (by linarith : (0:ℝ) ≤ c0 - (1 / 4 - ab)) h0
    linarith
  -- B
  have hbeta : |β0 * x| ≤ ab * x := by
    rw [abs_mul, abs_of_pos hx]; exact mul_le_mul_of_nonneg_right hβ hx.le
  have t2 : |E * dC * P| = E * |dC| * P := by
    rw [abs_mul, abs_mul, abs_of_nonneg hE, abs_of_pos hPpos]
  have t3 : |E * C * (Wp * D + W * dD) * φ| ≤ Γ * Ψ := by
    have : E * C * (Wp * D + W * dD) * φ = (E * C * φ) * (Wp * D + W * dD) := by ring
    rw [this, abs_mul, abs_of_nonneg (by positivity : 0 ≤ E * C * φ)]
    calc E * C * φ * |Wp * D + W * dD| ≤ E * C * φ * (Γ * (W * D)) :=
          mul_le_mul_of_nonneg_left hΓ (by positivity)
      _ = Γ * Ψ := by rw [hΨ]; ring
  have t5 : |(2 * jj - 1) * Ψ| ≤ nj * Ψ := by
    rw [abs_mul, abs_of_nonneg hΨ0]; exact mul_le_mul_of_nonneg_right hn hΨ0
  have r1nn : 0 ≤ dE * C * P := by positivity
  have r4nn : 0 ≤ Kb * x * Ψ := by positivity
  obtain ⟨l2, u2⟩ := abs_le.1 (le_of_eq t2)
  obtain ⟨l3, u3⟩ := abs_le.1 t3
  obtain ⟨l5, u5⟩ := abs_le.1 t5
  have hRb : |(dE * C * P + E * dC * P + E * C * (Wp * D + W * dD) * φ) - Kb * x * Ψ - Ψ + 2 * jj * Ψ|
      ≤ dE * C * P + E * |dC| * P + Γ * Ψ + Kb * x * Ψ + nj * Ψ := by
    refine abs_le.2 ⟨?_, ?_⟩ <;> linarith
  have hB0 : |(β0 * x) * ((dE * C * P + E * dC * P + E * C * (Wp * D + W * dD) * φ) - Kb * x * Ψ - Ψ + 2 * jj * Ψ) * z ^ 2|
      ≤ ab * x * (dE * C * P + E * |dC| * P + Γ * Ψ + Kb * x * Ψ + nj * Ψ) * z ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg hz2]
    exact mul_le_mul_of_nonneg_right (mul_le_mul hbeta hRb (abs_nonneg _) (by positivity)) hz2
  have hB := (neg_le_abs _).trans hB0
  have hx1 : x * (dE * C * P * z ^ 2) ≤ 1 / 28 * (dE * P * z ^ 2) := by
    have h2 : 0 ≤ dE * C * P * z ^ 2 := by positivity
    calc x * (dE * C * P * z ^ 2) ≤ 1 / 28 * (dE * C * P * z ^ 2) := mul_le_mul_of_nonneg_right hx28 h2
      _ ≤ 1 / 28 * (dE * P * z ^ 2) := by linarith
  have hx2 : Kb * x * (x * Ψ * z ^ 2) ≤ Kb / 28 * (x * Ψ * z ^ 2) := by
    have : Kb * x ≤ Kb / 28 := by
      have := mul_le_mul_of_nonneg_left hx28 hKb; linarith
    exact mul_le_mul_of_nonneg_right this hXs0
  -- cross term
  have hw : |β0 * x * Ψ| ≤ ab * x * Ψ := by
    rw [abs_mul, abs_of_nonneg hΨ0]; exact mul_le_mul_of_nonneg_right hbeta hΨ0
  have hzz : |2 * z * zo| ≤ z ^ 2 + zo ^ 2 := by
    rw [abs_le]; constructor <;> linarith [sq_nonneg (z + zo), sq_nonneg (z - zo)]
  have hcr : 2 * (β0 * x) * Ψ * z * zo ≤ ab * x * Ψ * (z ^ 2 + zo ^ 2) := by
    have e : 2 * (β0 * x) * Ψ * z * zo = (β0 * x * Ψ) * (2 * z * zo) := by ring
    rw [e]
    calc (β0 * x * Ψ) * (2 * z * zo) ≤ |(β0 * x * Ψ) * (2 * z * zo)| := le_abs_self _
      _ = |β0 * x * Ψ| * |2 * z * zo| := abs_mul _ _
      _ ≤ (ab * x * Ψ) * (z ^ 2 + zo ^ 2) := mul_le_mul hw hzz (abs_nonneg _) (by positivity)
  have hcr' : dl * (2 * (β0 * x) * Ψ * z * zo) ≤ dl * (ab * x * Ψ * (z ^ 2 + zo ^ 2)) :=
    mul_le_mul_of_nonneg_left hcr hdl
  -- final accounting
  have hCj' : ab * (Γ + nj + dl) * (x * Ψ * z ^ 2) ≤ ab * Cj * (x * Ψ * z ^ 2) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCj hab) hXs0
  have hexp : ab * x * (dE * C * P + E * |dC| * P + Γ * Ψ + Kb * x * Ψ + nj * Ψ) * z ^ 2
      = ab * (x * (dE * C * P * z ^ 2)) + ab * (x * |dC| * E * P * z ^ 2) + ab * (Γ + nj) * (x * Ψ * z ^ 2)
        + ab * (Kb * x * (x * Ψ * z ^ 2)) := by ring
  have hmul1 : ab * (x * (dE * C * P * z ^ 2)) ≤ ab * (1 / 28 * (dE * P * z ^ 2)) :=
    mul_le_mul_of_nonneg_left hx1 hab
  have hmul2 : ab * (Kb * x * (x * Ψ * z ^ 2)) ≤ ab * (Kb / 28 * (x * Ψ * z ^ 2)) :=
    mul_le_mul_of_nonneg_left hx2 hab
  have hdlx : dl * (ab * x * Ψ * (z ^ 2 + zo ^ 2)) = dl * ab * (x * Ψ * z ^ 2) + dl * (ab * (x * Ψ * zo ^ 2)) := by ring
  linarith [A1, A2, A3, hB, hexp, hmul1, hmul2, hcr', hdlx, hCj']

/-- info: 'CWFlow.Hairclip.Step3.LemmaU.PU.pw_main' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pw_main

end CWFlow.Hairclip.Step3.LemmaU.PU
