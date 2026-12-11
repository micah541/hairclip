import CWFlow.Hairclip.LemmaU.LaunchDefs
import CWFlow.Hairclip.LemmaU.Profile

/-!
# Lemma U, unit QH: true-quantity definitions of the `NumUHair` meaning fields (besides the 36 launch fields)

`LU:n` = `s1spec/writeup/lemmaU/bulk/fix27_texts_v44/lemmaU_v44.tex`, line `n`.
`EXP:n` = `s1spec/step3nl_v4c_uexport/tools/u_export.py`, line `n`; `GK:n`, `GW:n`, `GP:n`, `GG:n` = the frozen gate
modules `s1spec/step3nl_v4c_uexport/tools/base/{g_K,g_weight,g_prim,g_ghat}.py`, line `n`.

Every definition below is a statement about fixed numbers (GAPS rule 1). For a supremum field the true quantity is
`sSup (k '' D)` for an explicit kernel `k` on an explicit domain `D` (`supOn k D`); several domains are unbounded
(all centres `w ≥ 0`, all `s ≥ ln 28`), so the link `QLink` (file `QHLink.lean`) states the bound **pointwise**,
`∀ p ∈ D, k p ≤ field` (`PwLe`), which implies `BddAbove` and `supOn k D ≤ field` (`supOn_le_of_pwLe`) and is never
vacuous (no junk value of `sSup` can satisfy it by accident). Closed-form fields are plain expressions.

Derivatives: for the smooth weights `iteratedDeriv` is the classical derivative. The inner cutoff `η` is written
with its polynomial extension `uS((s − ln 28)/ln 2)` (`NumUHairBasis.uS`), which agrees with `η = S(t)` on the
ramp `s ∈ [ln 28, ln 56]` and gives the one-sided derivatives at the ends, exactly as the script's `tpoly`
(`GK:58–59`, `GK:82`) does. The A-coefficients use `LemmaO.coefA`, `LemmaO.coefB` (the coefficients of the slope equation
`SA.slopeG`).

Not defined here (see `QH_REPORT.md`): `outer_0..2` (a composite of unexported outer-ramp B&B quantities; the
meaning field is ambiguous until `K^o`, `Kz^o`, `C_ξ` are exported with their own comps).
-/

open Set Real

noncomputable section

namespace CWFlow.Hairclip.Step3.LemmaU.NumUHair

open CWFlow.Hairclip CWFlow.Hairclip.Step3

/-! ### Generic sup and the pointwise link -/

/-- `sup_{p ∈ D} k p` (as `sSup` of the image). -/
def supOn {α : Type*} (k : α → ℝ) (D : Set α) : ℝ := sSup (k '' D)

/-- The pointwise form of `sup_D k ≤ c`. -/
def PwLe {α : Type*} (k : α → ℝ) (D : Set α) (c : ℝ) : Prop := ∀ p ∈ D, k p ≤ c

theorem bddAbove_of_pwLe {α : Type*} {k : α → ℝ} {D : Set α} {c : ℝ} (h : PwLe k D c) : BddAbove (k '' D) :=
  ⟨c, by rintro _ ⟨p, hp, rfl⟩; exact h p hp⟩

theorem supOn_le_of_pwLe {α : Type*} {k : α → ℝ} {D : Set α} {c : ℝ} (hD : D.Nonempty) (h : PwLe k D c) :
    supOn k D ≤ c :=
  csSup_le (hD.image k) (by rintro _ ⟨p, hp, rfl⟩; exact h p hp)

theorem le_supOn_of_pwLe {α : Type*} {k : α → ℝ} {D : Set α} {c : ℝ} (h : PwLe k D c) {p : α} (hp : p ∈ D) :
    k p ≤ supOn k D :=
  le_csSup (bddAbove_of_pwLe h) ⟨p, hp, rfl⟩

/-! ### Weight constants (`LU:93–98`, Remark after Lemma T `LU:139`, Step 1 `LU:294–298`; `GW:1–15`, `GW:83–91`) -/

/-- `Θ = W(s − s_ρ) D(s)` (`LU:97`: `Θ := WD`). -/
def ThetaW (sρ s : ℝ) : ℝ := WU (s - sρ) * DU s

/-- `Θφ` (`LU:97`). -/
def ThetaPhiW (sρ s : ℝ) : ℝ := ThetaW sρ s * phiU s

/-- `Ξ = ε Θ φ`, `ε = e^{−4s}` (`LU:98`, `LU:294`: base terms carry `Ξ := εΨ_ρ`; the cutoff-free part). -/
def XiW (sρ s : ℝ) : ℝ := Real.exp (-(4 * s)) * ThetaPhiW sρ s

/-- The domain of the weight constants: `s ≥ ln 28` (support, `LU:102`) and centres `s_ρ ≥ ln 56` (`LU:96`,
`y_c ≥ 56`; `GW:12`: `θ ∈ [0, θ_max(σ)]` with `y ≥ max(28, 56 e^σ)`). Points are `(s, s_ρ)`. -/
def WtDom : Set (ℝ × ℝ) := {p | Real.log 28 ≤ p.1 ∧ Real.log 56 ≤ p.2}

/-- `|Θ'/Θ|` (`LU:118`, `C_j = Γ₁(Θ) + |2j−1| + δ_{j2}`; `GW:41–47` `G1` at `φ = 1`). -/
def kGam1Theta (p : ℝ × ℝ) : ℝ := |deriv (ThetaW p.2) p.1 / ThetaW p.2 p.1|

/-- `|(Θφ)^{(m)}/(Θφ)|`, `m = 1, 2, 3` (`LU:139`, `LU:295`: `Γ_m(Θφ)`; `GW:83–91` Leibniz transfer). -/
def kGamThetaPhi (m : ℕ) (p : ℝ × ℝ) : ℝ := |iteratedDeriv m (ThetaPhiW p.2) p.1 / ThetaPhiW p.2 p.1|

/-- `|Ξ'/Ξ|` (`LU:296`, `κ̃` in `X ≤ M₁^z(3N₃ + κ̃N₂)`; `GW:5`: `L := (ln εΘ)'`, `GW:90`: `κ̃_φ = κ̃ + K_b/28`). -/
def kKapXi (p : ℝ × ℝ) : ℝ := |deriv (XiW p.2) p.1 / XiW p.2 p.1|

/-- `(Ξ''/Ξ)_+` (`LU:298`, `κ̃₂` in `N_{k+1}² ≤ N_kN_{k+2} + ½κ̃₂N_k²`; `GW:6`: `L² + L' = Ξ''/Ξ`, `GW:47–48`
`max(0, K2)`). -/
def kKap2Xi (p : ℝ × ℝ) : ℝ := max 0 (iteratedDeriv 2 (XiW p.2) p.1 / XiW p.2 p.1)

def T_Gamma1_Theta : ℝ := supOn kGam1Theta WtDom
def T_G1_Theta_phi : ℝ := supOn (kGamThetaPhi 1) WtDom
def T_G2_Theta_phi : ℝ := supOn (kGamThetaPhi 2) WtDom
def T_G3_Theta_phi : ℝ := supOn (kGamThetaPhi 3) WtDom
def T_kap_Theta_phi : ℝ := supOn kKapXi WtDom
def T_kap2_Theta_phi : ℝ := supOn kKap2Xi WtDom

/-- `D(28)φ(28) = (1 + g/28⁴) e^{K_b/28}` (`LU:261, 268, 272`; `EXP:181`). -/
def T_D28phi28 : ℝ := DU (Real.log 28) * phiU (Real.log 28)

/-- `φ(28) = e^{K_b/28}` (`LU:94`; `EXP:182`). -/
def T_phi28 : ℝ := phiU (Real.log 28)

/-- `ℓ₁ = ln 1.5` (`LU:93`; `EXP:183`, a lower-bound field). -/
def T_ell1_lo : ℝ := ell1

/-! ### A-coefficients (`LU:295`, `LU:320`; `GG:5–8`, `GG:41–56`, `EXP:283`) -/

/-- `|a^{(k)}(f)|`, `a = (1+f²)^{-2}` (`LemmaO.coefA`). -/
def kFa (k : ℕ) (f : ℝ) : ℝ := |iteratedDeriv k LemmaO.coefA f|

/-- `|b^{(k)}(f)|`, `b = −3f(1+f²)^{-3}` (`LemmaO.coefB`). -/
def kFb (k : ℕ) (f : ℝ) : ℝ := |iteratedDeriv k LemmaO.coefB f|

/-- `sup_{|f| ≤ M} |a^{(k)}|`: base box `M = M₀ = 3/20` (`LU:107`), ramp box `M = 11/100` (`LU:320`, core box of B2′). -/
def T_Fa (k : ℕ) (M : ℝ) : ℝ := supOn (kFa k) (Icc (-M) M)
def T_Fb (k : ℕ) (M : ℝ) : ℝ := supOn (kFb k) (Icc (-M) M)

/-! ### Inner ramp geometry (`LU:289` `rem^η_m`, Step 3 `LU:320`, Steps 4–5 `LU:329–331`; `GK:1–9`, `GK:64–93`) -/

/-- `D` with a free `g` (the inner B&B covers `g ∈ [3·10⁵, 6.4·10⁵]`, `GK:90–93`, `EXP:280`). -/
def DUg (g s : ℝ) : ℝ := 1 + g * Real.exp (-(4 * s))

/-- `Θφ` for the centre `s_ρ = ln 56 + w` (`w ≥ 0`, `GK:66–74`: `σ = (t − 1)ln 2 − w`), `a_W = 3/10`. -/
def ThPhiIn (w g s : ℝ) : ℝ := WU (s - Real.log 56 - w) * DUg g s * phiU s

/-- `Ξ = εΘφ` on the inner ramp. -/
def XiIn (w g s : ℝ) : ℝ := Real.exp (-(4 * s)) * ThPhiIn w g s

/-- `η` on the inner ramp, polynomial extension (`LU:95`; `η = S(ln(y/28)/ln 2)`, `y = e^s`). -/
def etaP (s : ℝ) : ℝ := uS ((s - Real.log 28) / Real.log 2)

/-- `η²` (polynomial extension). -/
def etaSqP (s : ℝ) : ℝ := etaP s ^ 2

/-- `RP_k = (Θφ)^{(k)}/(Θφ)` (`GK:5`, `GK:80–81`). -/
def RPIn (k : ℕ) (w g s : ℝ) : ℝ := iteratedDeriv k (ThPhiIn w g) s / ThPhiIn w g s

/-- `rem^η_m = Σ_{l=1}^m C(m,l) (η²)^{(l)} (Θφ)^{(m−l)}/(Θφ)` (`LU:289`; `GK:83`). -/
def remIn (m : ℕ) (w g s : ℝ) : ℝ :=
  ∑ l ∈ Finset.Icc 1 m, (m.choose l : ℝ) * iteratedDeriv l etaSqP s * RPIn (m - l) w g s

/-- `L = Ξ'/Ξ` (`LU:329`; `GK:84`: `L = −4 + RP_1`). -/
def LIn (w g s : ℝ) : ℝ := deriv (XiIn w g) s / XiIn w g s

/-- `ρ̂ = ((η²)'' + 2L(η²)')/2`, the interpolation remainder per unit `Ξ` (`LU:299`, `LU:322`; `GK:85`). -/
def rhoIn (w g s : ℝ) : ℝ := (iteratedDeriv 2 etaSqP s + 2 * LIn w g s * deriv etaSqP s) / 2

/-- `(Ξηη')'/Ξ = Lηη' + η'² + ηη''` (`LU:331`; `GK:87`). -/
def cetaIn (w g s : ℝ) : ℝ :=
  LIn w g s * etaP s * deriv etaP s + deriv etaP s ^ 2 + etaP s * iteratedDeriv 2 etaP s

/-- The cutoff-column kernel per unit `εΘφ`: `Σ_{(m,c) ∈ cs} c |rem_m| + Y |ρ̂|` (`LU:320`; `GK:132–139`,
`EXP:289–293`; the inner `dec = 1`). -/
def kerK (cs : UComps) (Y : ℝ) (w g s : ℝ) : ℝ :=
  (cs.map fun mc => mc.2 * |remIn mc.1 w g s|).sum + Y * |rhoIn w g s|

/-- The inner boxes of the B&B: `s ∈ [ln 28, ln 56]` (`t ∈ [0, 1]`), `w ≥ 0`, `g ∈ [3·10⁵, 6.4·10⁵]`
(`GK:90–93`, `EXP:280`). Points are `(s, w, g)`. -/
def InnerDom : Set (ℝ × ℝ × ℝ) :=
  {p | p.1 ∈ Icc (Real.log 28) (Real.log 56) ∧ 0 ≤ p.2.1 ∧ p.2.2 ∈ Icc 300000 640000}

/-- The inner ramp at the production `g = 361147` (`L_max`, `R`; `gate_core.py:177–178`). Points `(s, w)`. -/
def InnerDomU : Set (ℝ × ℝ) := {p | p.1 ∈ Icc (Real.log 28) (Real.log 56) ∧ 0 ≤ p.2}

/-- The ratio domain for `R`: `(w, s₁, s₂)`, `w ≥ 0`, `s₁, s₂ ∈ [ln 28, ln 56]` (`LU:235`, Lemma S hypothesis
`sup_I Ξ ≤ R inf_I Ξ`). -/
def RatioDom : Set (ℝ × ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ p.2.1 ∈ Icc (Real.log 28) (Real.log 56) ∧ p.2.2 ∈ Icc (Real.log 28) (Real.log 56)}

/-- `K`-kernel on the inner boxes as a function of a point `(s, w, g)`. -/
def kK (cs : UComps) (Y : ℝ) (p : ℝ × ℝ × ℝ) : ℝ := kerK cs Y p.2.1 p.2.2 p.1

/-- `|Ξ'/Ξ|` at `g = 361147`. -/
def kLmax (p : ℝ × ℝ) : ℝ := |LIn p.2 gU p.1|

/-- `Ξ(s₁)/Ξ(s₂)` at `g = 361147`. -/
def kRatio (p : ℝ × ℝ × ℝ) : ℝ := XiIn p.1 gU p.2.1 / XiIn p.1 gU p.2.2

/-- `|(Ξηη')'|/Ξ`. -/
def kCeta (p : ℝ × ℝ × ℝ) : ℝ := |cetaIn p.2.1 p.2.2 p.1|

/-- `L_max = sup |Ξ'/Ξ|` on the inner ramp at `g = 361147` (`LU:329`; `EXP:192`). -/
def T_L_max : ℝ := supOn kLmax InnerDomU
/-- `R = sup_I Ξ / inf_I Ξ` (`LU:235, 329`; `EXP:193`; the field is the closed form `exp(L_max ln 2)`). -/
def T_R_ratio : ℝ := supOn kRatio RatioDom
/-- `C_η = sup |(Ξηη')'|/Ξ` over the `g`-range (`LU:331`; `EXP:194`). -/
def T_C_eta : ℝ := supOn kCeta InnerDom
/-- A `Kraw`/`Kz` field: `sup` of the kernel with the exported literal comps `cs` and `Y` (`EXP:296–306`). -/
def T_K (cs : UComps) (Y : ℝ) : ℝ := supOn (kK cs Y) InnerDom

/-! ### Launch (b) constants (`LU:150–155`; `GP:77–107`) -/

/-- `C_A^D = sup_{[28,350]} W(ln(y/56)) D φ y/28` (`LU:153`; `GP:94`). -/
def T_CA_D : ℝ := supOn (c2Fun 56) (Icc 28 350)

/-- The series `Σ_{i≥0} W(σ₀ + iℓ₁)`, `σ₀ = ln(350/56)` (`LU:153`). -/
def qDSeries (i : ℕ) : ℝ := WU (Real.log (350 / 56) + i * ell1)

/-- `q^D = D(350)φ(350) (1/w_min) Σ_{i≥0} W(σ₀ + iℓ₁)` with `w_min` the Lean lower bound `wminU = 0.73492`
(`LU:153`; `GP:97–100` divides by the literal `0.73492`; the consumer bound `Ψ ≥ wminU·…` is `LemmaU/Weight.lean`). -/
def T_qD : ℝ := DU (Real.log 350) * phiU (Real.log 350) * (∑' i : ℕ, qDSeries i) / wminU

/-- `Δ^in_j = p^{2j} c_{δU}² ∫_{ln28}^{ln350} W(s − ln 56) D φ e^{2ps} ds` (`LU:153`; `GP:104–107`, exact `c_δU`). -/
def T_Delta_in (j : ℕ) : ℝ :=
  pExp ^ (2 * j) * cdU ^ 2 *
    ∫ s in Real.log 28..Real.log 350, WU (s - Real.log 56) * DU s * phiU s * Real.exp (2 * pExp * s)

/-! ### Mismatch (`LU:261`; `EXP:339–340`) -/

/-- `δU_j = (p^j c_{δU} 56^p)² ln 2` with the exact `c_{δU}` (`Profile.cdU`; `LU:78`). -/
def T_deltaU (j : ℕ) : ℝ := (pExp ^ j * cdU * (56 : ℝ) ^ pExp) ^ 2 * Real.log 2

/-! ### Forcing (`LU:275`, Step 9 `LU:359`; `GP:61–66`, `GP:170–200`, `EXP:349–352`) -/

/-- `∫_ℝ W(σ) e^{−2σ} dσ` (`LU:275`). The link also asserts integrability (else the Bochner integral is `0`). -/
def T_int_W_em2s : ℝ := ∫ σ, WU σ * Real.exp (-(2 * σ))

/-- `e^{2a_W} = e^{0.6}` (`LU:275`). -/
def T_exp_0p6 : ℝ := Real.exp (3 / 5)

/-- `Φ(U) = 𝔞(U)(p² − p)U + 𝔟(U)p²U²`: the slope nonlinearity `G` (`SA.slopeG`) at `V = U`, `V_s = pV`,
`V_ss = p²V` (`LU:73`, eq. `R`; `GP:180`: `Φ = p(p−1)U/(1+U²)² − 3p²U³/(1+U²)³`). -/
def PhiF (U : ℝ) : ℝ := LemmaO.coefA U * (pExp ^ 2 - pExp) * U + LemmaO.coefB U * pExp ^ 2 * U ^ 2

/-- `(D − c)F` with `D = pU d/dU` (`= y∂_y` on functions of `U₁ = c y^p`; `GP:175–178`). -/
def DopSub (c : ℝ) (F : ℝ → ℝ) : ℝ → ℝ := fun U => pExp * U * deriv F U - c * F U

/-- `(D − 4)^j (D − 2)(D − 3) Φ` (`GP:182–186`: `(D−3)`, then `(D−2)`, then `(D−4)` `j` times). -/
def cpF (j : ℕ) : ℝ → ℝ := (DopSub 4)^[j] (DopSub 2 (DopSub 3 PhiF))

/-- `|(D−4)^j(D−2)(D−3)Φ(U)|/U`. -/
def kCprime (j : ℕ) (U : ℝ) : ℝ := |cpF j U| / U

/-- `c'_j = sup_{0<U≤0.1} |(D−4)^j(D−2)(D−3)Φ(U)|/U` (`LU:275, 359`, v3.2 Prop. B′; `GP:170`). -/
def T_cprime (j : ℕ) : ℝ := supOn (kCprime j) (Ioc 0 (1 / 10))

/-! ### `U₁` at window ends (`LU:379`: `Ū = U₁(1.5ρ)`; `EXP:362–366`) and `pU₁(379.5)` (`LU:250, 303`; `EXP:369`) -/

/-- `U₁(y λ₁) = 1.3056 α₁ y^p` (`LU:66`, `Defs2Far.U1`). -/
def T_U1at (y : ℝ) : ℝ := cU * alpha1 * y ^ pExp

/-- `p U₁(379.5 λ₁)`. -/
def T_pU1_3795 : ℝ := pExp * cU * alpha1 * (379.5 : ℝ) ^ pExp

/-! ### Nonemptiness of the domains -/

theorem log28_le_log56 : Real.log 28 ≤ Real.log 56 := Real.log_le_log (by norm_num) (by norm_num)

theorem wtDom_nonempty : WtDom.Nonempty := ⟨(Real.log 28, Real.log 56), le_rfl, le_rfl⟩

theorem innerDom_nonempty : InnerDom.Nonempty :=
  ⟨(Real.log 28, 0, 300000), ⟨le_rfl, log28_le_log56⟩, le_rfl, by norm_num, by norm_num⟩

theorem innerDomU_nonempty : InnerDomU.Nonempty := ⟨(Real.log 28, 0), ⟨le_rfl, log28_le_log56⟩, le_rfl⟩

theorem ratioDom_nonempty : RatioDom.Nonempty :=
  ⟨(0, Real.log 28, Real.log 28), le_rfl, ⟨le_rfl, log28_le_log56⟩, ⟨le_rfl, log28_le_log56⟩⟩

theorem icc_nonempty {M : ℝ} (hM : 0 ≤ M) : (Icc (-M) M).Nonempty := ⟨0, by linarith, hM⟩

theorem cpDom_nonempty : (Ioc (0 : ℝ) (1 / 10)).Nonempty := ⟨1 / 10, by norm_num, le_rfl⟩

theorem ca_nonempty : (Icc (28 : ℝ) 350).Nonempty := ⟨28, le_rfl, by norm_num⟩

/-! ### Compactness: the A-coefficient and `C_A^D` sups are attained-type (bounded above without any link) -/

theorem contDiff_coefA : ContDiff ℝ ⊤ LemmaO.coefA := by
  unfold LemmaO.coefA
  exact (contDiff_const.add (contDiff_id.pow 2)).pow 2 |>.inv fun p => by positivity

theorem contDiff_coefB : ContDiff ℝ ⊤ LemmaO.coefB := by
  unfold LemmaO.coefB
  exact (contDiff_const.mul contDiff_id).mul
    (((contDiff_const.add (contDiff_id.pow 2)).pow 3).inv fun p => by positivity)

theorem bddAbove_Fa (k : ℕ) (M : ℝ) : BddAbove (kFa k '' Icc (-M) M) :=
  isCompact_Icc.bddAbove_image
    ((contDiff_coefA.continuous_iteratedDeriv k (by exact_mod_cast le_top)).abs.continuousOn)

theorem bddAbove_Fb (k : ℕ) (M : ℝ) : BddAbove (kFb k '' Icc (-M) M) :=
  isCompact_Icc.bddAbove_image
    ((contDiff_coefB.continuous_iteratedDeriv k (by exact_mod_cast le_top)).abs.continuousOn)

theorem bddAbove_CA_D : BddAbove (c2Fun 56 '' Icc 28 350) := by
  refine isCompact_Icc.bddAbove_image ?_
  have hl : ContinuousOn (fun y : ℝ => Real.log y) (Icc 28 350) :=
    continuousOn_log.mono fun y hy => (show (0 : ℝ) < y by linarith [hy.1]).ne'
  have hl2 : ContinuousOn (fun y : ℝ => Real.log (y / 56)) (Icc 28 350) :=
    (continuousOn_id.div_const _).log fun y hy => (show (0 : ℝ) < y / 56 by linarith [hy.1]).ne'
  unfold c2Fun
  exact ((((continuous_WU.comp_continuousOn hl2).mul (continuous_DU.comp_continuousOn hl)).mul
    (continuous_phiU.comp_continuousOn hl)).mul continuousOn_id).div_const _

/-! ### Trivial links (proved here) -/

/-- `sup_{|f|≤M} |a(f)| ≤ 1` (`a = (1+f²)^{-2} ≤ 1`); gives the `Fa_0_*` fields (`1.000000091`, `1.000000049`). -/
theorem kFa0_le_one (f : ℝ) : kFa 0 f ≤ 1 := by
  simp only [kFa, iteratedDeriv_zero, LemmaO.coefA]
  have h1 : (1 : ℝ) ≤ (1 + f ^ 2) ^ 2 := one_le_pow₀ (by nlinarith [sq_nonneg f])
  rw [abs_of_nonneg (by positivity)]
  exact inv_le_one_of_one_le₀ h1

/-- `|Θ'/Θ|`, `|Ξ'/Ξ|`, … are all `≥ 0`; `kKap2Xi ≥ 0`. -/
theorem kKap2Xi_nonneg (p : ℝ × ℝ) : 0 ≤ kKap2Xi p := le_max_left _ _

end CWFlow.Hairclip.Step3.LemmaU.NumUHair
