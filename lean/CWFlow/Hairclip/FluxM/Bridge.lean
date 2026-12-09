import CWFlow.Hairclip.FluxM.OneTime
import CWFlow.Hairclip.TipRay.CanonBS
import CWFlow.Hairclip.SAD1.JetsR
import CWFlow.Hairclip.U1P.Slow

/-!
# W3B (4): the one-time hypotheses `OneHyp` from the shell chart (`ShellData`)

At one time `τ` of a window with `SAReg B τ′`, for a smooth representative `ū` (`w = wOf D α ū = B.w` on
`[−60, 60]`) with the shell data `ShellData S D B τ ū` (W3A: `shellChart_bsCanon`):

* `z_k(x) = (z^A_k ∘ Y)(x + σ_tip)`, `d_k(x) = Dᵏd(x + σ_tip)`, `P_i(x) = P⁽ⁱ⁾(x)`;
* the jet form of the chart identity (`sDer_split`: `Dᵏ(g + d) = Dat(g-jets) + Dᵏd` by `sDer_of_jets`), and the
  `ChartNum.shell` majorant of `χ_k` (`chi_le`);
* the change of variables `y = Y(σ)` (`cov_le`, factor `1 + ρ`, `Y` within `e` of `σ` on the closed shell by
  continuity), then `E^A_k ≤ 2Ê_k` (`k ≤ 2`, `core_energy_leR`) and `X_k` (`k = 3, 4`, the integrand of (BΦ));
* `ShellProfNum` for `d` and `P` (`x ↦ σ = x + σ_tip`).

Main result `oneHyp_of_shell`. No sorry/admit/axiom/native_decide; no number.
-/

open Set MeasureTheory intervalIntegral Filter Topology
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.FluxM

open CWFlow.Hairclip Step3 TipRay K6 EIS Flux3 U1

/-! ### Smoothness on the far piece -/

section smooth

variable (D : SlowData5)

theorem psi3_cdo : ContDiffOn ℝ ∞ D.psi3 (Ioi 28) := fun x hx =>
  (D.psi3_contDiffAt_far (by rw [abs_of_pos (lt_trans (by norm_num) hx)]; exact hx)).contDiffWithinAt

theorem h2_cdo : ContDiffOn ℝ ∞ D.h2 (Ioi 28) := fun x hx =>
  (D.h2_contDiffAt_far (by rw [abs_of_pos (lt_trans (by norm_num) hx)]; exact hx)).contDiffWithinAt

theorem wOf_cdo {ub : ℝ → ℝ} (hub : ContDiff ℝ ∞ ub) (α : ℝ) :
    ContDiffOn ℝ ∞ (wOf D.toSlowData α ub) (Ioi 28) := by
  show ContDiffOn ℝ ∞ (fun x => ub x - α * D.psi3 x - α ^ 2 * D.h2 x) (Ioi 28)
  exact (hub.contDiffOn.sub (contDiffOn_const.mul (psi3_cdo D))).sub (contDiffOn_const.mul (h2_cdo D))

/-- `d_c` is `C^∞` on `(26, ∞)` for `c ∈ [2.249, 2.25]`. -/
theorem dProfC_cdo (α : ℝ) {cs : ℝ} (hcs : 2 ≤ cs) :
    ContDiffOn ℝ ∞ (SA.D1.TR.dProfC D.toSlowData α cs) (Ioi 26) := by
  have hψ : ContDiffOn ℝ ∞ (deriv D.psi3) (Ioi 28) :=
    ((contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi).1 (psi3_cdo D)).2
  have hh : ContDiffOn ℝ ∞ (deriv D.h2) (Ioi 28) :=
    ((contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi).1 (h2_cdo D)).2
  have hm : MapsTo (fun y : ℝ => y + cs) (Ioi 26) (Ioi 28) := fun y hy => by
    show (28 : ℝ) < y + cs; have : (26 : ℝ) < y := hy; linarith
  have h1 : ContDiffOn ℝ ∞ (fun y => deriv D.psi3 (y + cs)) (Ioi 26) :=
    hψ.comp (contDiff_id.add contDiff_const).contDiffOn hm
  have h2 : ContDiffOn ℝ ∞ (fun y => deriv D.h2 (y + cs)) (Ioi 26) :=
    hh.comp (contDiff_id.add contDiff_const).contDiffOn hm
  have h3 : ContDiffOn ℝ ∞ (fun y : ℝ => y ^ pExp) (Ioi 26) := fun y hy =>
    (Real.contDiffAt_rpow_const_of_ne (ne_of_gt (lt_trans (by norm_num) hy))).contDiffWithinAt
  show ContDiffOn ℝ ∞ (fun y => α * (deriv D.psi3 (y + cs) - cU * y ^ pExp) + α ^ 2 * deriv D.h2 (y + cs)) _
  exact (contDiffOn_const.mul (h1.sub (contDiffOn_const.mul h3))).add (contDiffOn_const.mul h2)

end smooth

/-! ### `Dᵏ(g + d)` in jet form -/

theorem sDer_dP {dP : ℝ → ℝ} (hd : ContDiffOn ℝ ∞ dP (Ioi 26)) {σ : ℝ} (hσ : 26 < σ) {k : ℕ} (hk : k ≤ 4) :
    sDer k dP (Real.log σ) = ChartSys.Dat k σ (fun m => iteratedDeriv m dP σ) :=
  sDer_of_jets (J := fun m s => iteratedDeriv m dP s) isOpen_Ioi (fun s hs => lt_trans (by norm_num) hs) hk
    (fun s _ => by simp) (fun j _ s hs => hasDerivAt_iteratedDeriv_of_cdo isOpen_Ioi hd j hs) hσ

theorem sDer_split {c : ℝ} (hc : CB c) {w W' dP : ℝ → ℝ} (hw : ContDiffOn ℝ ∞ w (Ioi 28))
    (hd : ContDiffOn ℝ ∞ dP (Ioi 26)) (heq : EqOn w W' (Icc (-XS) XS)) {x : ℝ} (hx : x ∈ Ioo (57 : ℝ) 60)
    {k : ℕ} (hk : k ≤ 4) :
    sDer k (fun σ' => deriv W' (σ' + -c) + dP σ') (Real.log (x + c)) =
      Gd c w k x + sDer k dP (Real.log (x + c)) := by
  obtain ⟨c1, c2⟩ := hc
  set N : Set ℝ := Ioo (56 + c) (60 + c) with hN
  have hσN : x + c ∈ N := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hpos : ∀ s ∈ N, 0 < s := fun s hs => by linarith [hs.1]
  have hin : ∀ s ∈ N, s + -c ∈ Ioo (-XS) XS := fun s hs =>
    ⟨by unfold XS; linarith [hs.1], by unfold XS; linarith [hs.2]⟩
  have h28 : ∀ s ∈ N, s + -c ∈ Ioi (28 : ℝ) := fun s hs => by show (28 : ℝ) < s + -c; linarith [hs.1]
  have h26 : ∀ s ∈ N, s ∈ Ioi (26 : ℝ) := fun s hs => by show (26 : ℝ) < s; linarith [hs.1]
  have key := sDer_of_jets (g := fun σ' => deriv W' (σ' + -c) + dP σ')
    (J := fun m s => gj w m (s + -c) + iteratedDeriv m dP s) isOpen_Ioo hpos hk
    (fun s hs => by
      have hev : w =ᶠ[𝓝 (s + -c)] W' :=
        Filter.eventually_of_mem (Icc_mem_nhds (hin s hs).1 (hin s hs).2) fun y hy => heq hy
      simp only [gj, iteratedDeriv_one, iteratedDeriv_zero, zero_add]
      rw [hev.deriv_eq])
    (fun j _ s hs => by
      have a1 := (hasDerivAt_iteratedDeriv_of_cdo isOpen_Ioi hw (j + 1) (h28 s hs)).comp_add_const s (-c)
      have a2 := hasDerivAt_iteratedDeriv_of_cdo isOpen_Ioi hd j (h26 s hs)
      exact a1.add a2) hσN
  rw [key, Dat_add, sDer_dP hd (h26 _ hσN) hk]
  congr 1
  unfold Gd
  congr 1
  funext m
  congr 1; ring

/-! ### The majorant of `χ_k` -/

/-- `u⁽ⁱ⁺¹⁾ = g⁽ⁱ⁾ + P⁽ⁱ⁾` on the far piece. -/
theorem ub_jet (D : SlowData5) {ub : ℝ → ℝ} (hub : ContDiff ℝ ∞ ub) (α : ℝ) {x : ℝ} (hx : 28 < x) (i : ℕ) :
    iteratedDeriv (i + 1) ub x = gj (wOf D.toSlowData α ub) i x + Pj D.toSlowData α i x := by
  have hψ : ContDiffAt ℝ (i + 1 : ℕ) D.psi3 x :=
    (D.psi3_contDiffAt_far (by rw [abs_of_pos (lt_trans (by norm_num) hx)]; exact hx)).of_le
      (by exact_mod_cast le_top)
  have hh : ContDiffAt ℝ (i + 1 : ℕ) D.h2 x :=
    (D.h2_contDiffAt_far (by rw [abs_of_pos (lt_trans (by norm_num) hx)]; exact hx)).of_le
      (by exact_mod_cast le_top)
  have hu : ContDiffAt ℝ (i + 1 : ℕ) ub x := (hub.of_le (by exact_mod_cast le_top)).contDiffAt
  simp only [gj, Pj, Glue.iteratedDeriv_wOf hu hψ hh]
  ring

theorem Bk2_zero {k : ℕ} (hk : k ≤ 1) (σ : ℝ) (v : BA → ℝ) : Bk2 k σ v = 0 := by
  rw [Bk2, EB2_eq_zero hk]; interval_cases k <;> simp [st2]
theorem Bk3_zero {k : ℕ} (hk : k ≤ 2) (σ : ℝ) (v : BA → ℝ) : Bk3 k σ v = 0 := by
  rw [Bk3, EB3_eq_zero hk]; interval_cases k <;> simp [st3]
theorem Bk4_zero {k : ℕ} (hk : k ≤ 3) (σ : ℝ) (v : BA → ℝ) : Bk4 k σ v = 0 := by
  rw [Bk4, EB4_eq_zero hk]; interval_cases k <;> simp [st4]
theorem EQ_zero {k : ℕ} (hk : k ≤ 3) (v : BA → ℝ) : EQ k v = 0 := EQ_eq_zero hk v

theorem sq_add_le_two (a b : ℝ) : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by nlinarith [sq_nonneg (a - b)]

/-- **The `χ` majorant** from `ShellBounds` (`u⁽ⁱ⁺¹⁾ = g⁽ⁱ⁾ + P⁽ⁱ⁾`). -/
theorem chi_le {σ α : ℝ} {v : BA → ℝ} (hB : ShellBounds σ α v) {w : ℝ → ℝ} {P : ℕ → ℝ → ℝ} {x : ℝ}
    {u3 u4 u5 : ℝ} (e3 : u3 = gj w 2 x + P 2 x) (e4 : u4 = gj w 3 x + P 3 x) (e5 : u5 = gj w 4 x + P 4 x)
    {k : ℕ} (hk : k ≤ 4) :
    |(Ak k σ v + pExp ^ k * (Uprof α σ - Uprof α (v .Y))) + Bk2 k σ v * u3 + Bk3 k σ v * u4 + Bk4 k σ v * u5 +
      EQ k v * u3 ^ 2| ≤ chiB w P k x := by
  obtain ⟨hA, h22, h32, h33, h42, h43, h44, hQ, -⟩ := hB
  have a3 : |u3| ≤ |gj w 2 x| + |P 2 x| := by rw [e3]; exact abs_add_le _ _
  have a4 : |u4| ≤ |gj w 3 x| + |P 3 x| := by rw [e4]; exact abs_add_le _ _
  have a5 : |u5| ≤ |gj w 4 x| + |P 4 x| := by rw [e5]; exact abs_add_le _ _
  have q3 : u3 ^ 2 ≤ 2 * gj w 2 x ^ 2 + 2 * P 2 x ^ 2 := by rw [e3]; exact sq_add_le_two _ _
  interval_cases k
  · have := hA 0
    simp only [Bk2_zero (k := 0) (by norm_num), Bk3_zero (k := 0) (by norm_num), Bk4_zero (k := 0) (by norm_num),
      EQ_zero (k := 0) (by norm_num), zero_mul, add_zero, chiB]
    simpa using this
  · have := hA 1
    simp only [Bk2_zero (k := 1) (by norm_num), Bk3_zero (k := 1) (by norm_num), Bk4_zero (k := 1) (by norm_num),
      EQ_zero (k := 1) (by norm_num), zero_mul, add_zero, chiB]
    simpa using this
  · have := hA 2
    simp only [Bk3_zero (k := 2) (by norm_num), Bk4_zero (k := 2) (by norm_num),
      EQ_zero (k := 2) (by norm_num), zero_mul, add_zero, chiB]
    have h1 : |Ak 2 σ v + pExp ^ 2 * (Uprof α σ - Uprof α (v .Y))| ≤ AshK 2 := by simpa using this
    have h2 : |Bk2 2 σ v * u3| ≤ Bsh22 * (|gj w 2 x| + |P 2 x|) := by
      rw [abs_mul]; exact mul_le_mul h22 a3 (abs_nonneg _) (consts_pos.2.2.2.2.2.2.1)
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  · have := hA 3
    simp only [Bk4_zero (k := 3) (by norm_num), EQ_zero (k := 3) (by norm_num), zero_mul, add_zero, chiB]
    have h1 : |Ak 3 σ v + pExp ^ 3 * (Uprof α σ - Uprof α (v .Y))| ≤ AshK 3 := by simpa using this
    have h2 : |Bk2 3 σ v * u3| ≤ Bsh32 * (|gj w 2 x| + |P 2 x|) := by
      rw [abs_mul]; exact mul_le_mul h32 a3 (abs_nonneg _) (consts_pos.2.2.2.2.2.2.2.1)
    have h3 : |Bk3 3 σ v * u4| ≤ Bsh33 * (|gj w 3 x| + |P 3 x|) := by
      rw [abs_mul]; exact mul_le_mul h33 a4 (abs_nonneg _) (consts_pos.2.2.2.2.2.2.2.2.1)
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) h3)
  · have := hA 4
    simp only [chiB]
    have h1 : |Ak 4 σ v + pExp ^ 4 * (Uprof α σ - Uprof α (v .Y))| ≤ AshK 4 := by simpa using this
    obtain ⟨-, -, -, -, -, -, -, -, -, b42, b43, b44, b422, -⟩ := consts_pos
    have h2 : |Bk2 4 σ v * u3| ≤ Bsh42 * (|gj w 2 x| + |P 2 x|) := by
      rw [abs_mul]; exact mul_le_mul h42 a3 (abs_nonneg _) b42
    have h3 : |Bk3 4 σ v * u4| ≤ Bsh43 * (|gj w 3 x| + |P 3 x|) := by
      rw [abs_mul]; exact mul_le_mul h43 a4 (abs_nonneg _) b43
    have h4 : |Bk4 4 σ v * u5| ≤ Bsh44 * (|gj w 4 x| + |P 4 x|) := by
      rw [abs_mul]; exact mul_le_mul h44 a5 (abs_nonneg _) b44
    have h5 : |EQ 4 v * u3 ^ 2| ≤ Bsh422 * (2 * gj w 2 x ^ 2 + 2 * P 2 x ^ 2) := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg u3)]; exact mul_le_mul hQ q3 (sq_nonneg _) b422
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) h3)) h4)) h5)

/-! ### Change of variables `y = Y(σ)` -/

/-- **Change of variables on the shell.** `Y` continuous with continuous `Y′`, `Y′ > 0`, `Y/(σY′) ≤ 1 + ρ` on the
open shell, `|Y − σ| ≤ e` on the closed shell, `ζ` continuous on `(ln 14, ln 700)`; `κom ≥ 1` where `28 ≤ eˢ ≤ y_max`.
Then `‖ζ ∘ log ∘ Y‖_S² ≤ (1 + ρ) κ ∫_{ln 28}^{L₁} om ζ²` (`ln 60 ≤ L₁ < ln 700`). -/
theorem cov_le {c : ℝ} (hc : CB c) {Y dY : ℝ → ℝ} (hYc : Continuous Y) (hdYc : Continuous dY)
    (hD : ∀ x ∈ Ioo (57 : ℝ) 60, HasDerivAt Y (dY (x + c)) (x + c))
    (hpos : ∀ x ∈ Ioo (57 : ℝ) 60, 0 < dY (x + c))
    (hrat : ∀ x ∈ Ioo (57 : ℝ) 60, (Y (x + c) / (x + c)) ^ 1 / dY (x + c) ≤ 1 + rhoSh)
    (hYb : ∀ x ∈ Icc (57 : ℝ) 60, |Y (x + c) - (x + c)| ≤ eSh)
    {ζ : ℝ → ℝ} (hζ : ContinuousOn ζ (Ioo (Real.log 14) (Real.log 700)))
    {om : ℝ → ℝ} (hom : Continuous om) (hom0 : ∀ s, 0 ≤ om s) {κ L1 : ℝ} (hκ0 : 0 ≤ κ)
    (hκ : ∀ s, Real.exp s ≤ ymax → 1 ≤ κ * om s) (hL1 : Real.log 60 ≤ L1) (hL1' : L1 < Real.log 700) :
    Nn c (fun x => ζ (Real.log (Y (x + c)))) ^ 2 ≤ (1 + rhoSh) * κ * ∫ s in Real.log 28..L1, om s * ζ s ^ 2 := by
  obtain ⟨c1, c2⟩ := hc
  have heS : (0 : ℝ) ≤ eSh ∧ eSh ≤ 1e-40 := by norm_num [eSh]
  have hρ : (0 : ℝ) ≤ rhoSh := by norm_num [rhoSh]
  -- bounds of `Y` on the closed shell
  have hYlo : ∀ x ∈ Icc (57 : ℝ) 60, 54 ≤ Y (x + c) := fun x hx => by
    have := (abs_le.1 (hYb x hx)).1; linarith [hx.1, heS.2]
  have hYhi : ∀ x ∈ Icc (57 : ℝ) 60, Y (x + c) ≤ 57.751 + eSh := fun x hx => by
    have := (abs_le.1 (hYb x hx)).2; linarith [hx.2]
  have hYpos : ∀ x ∈ Icc (57 : ℝ) 60, 0 < Y (x + c) := fun x hx => by linarith [hYlo x hx]
  set φ : ℝ → ℝ := fun x => Real.log (Y (x + c)) with hφ
  set φ' : ℝ → ℝ := fun x => dY (x + c) / Y (x + c) with hφ'
  have hYcc : Continuous fun x => Y (x + c) := hYc.comp (continuous_id.add continuous_const)
  have hφc : ContinuousOn φ (Icc (57 : ℝ) 60) := hYcc.continuousOn.log fun x hx => (hYpos x hx).ne'
  have hφ'c : ContinuousOn φ' (Icc (57 : ℝ) 60) :=
    (hdYc.comp (continuous_id.add continuous_const)).continuousOn.div hYcc.continuousOn
      fun x hx => (hYpos x hx).ne'
  have l14 : Real.log 14 < Real.log 28 := Real.log_lt_log (by norm_num) (by norm_num)
  have hφin : ∀ x ∈ Icc (57 : ℝ) 60, φ x ∈ Icc (Real.log 28) (Real.log 60) := fun x hx =>
    ⟨Real.log_le_log (by norm_num) (by linarith [hYlo x hx]),
      Real.log_le_log (hYpos x hx) (by linarith [hYhi x hx, heS.2])⟩
  have hsub : Icc (Real.log 28) L1 ⊆ Ioo (Real.log 14) (Real.log 700) := fun s hs =>
    ⟨lt_of_lt_of_le l14 hs.1, lt_of_le_of_lt hs.2 hL1'⟩
  have hsub60 : Icc (Real.log 28) (Real.log 60) ⊆ Icc (Real.log 28) L1 := Icc_subset_Icc le_rfl hL1
  have hζ2 : ContinuousOn (fun s => ζ s ^ 2) (Icc (Real.log 28) L1) := (hζ.mono hsub).pow 2
  have hζφ : ContinuousOn (fun x => ζ (φ x)) (Icc (57 : ℝ) 60) :=
    (hζ.comp hφc fun x hx => hsub (hsub60 (hφin x hx)))
  -- (a)+(b)+(c): `‖ζ ∘ φ‖² ≤ (1 + ρ) ∫ ζ(φ)² φ′`
  have hab : Nn c (fun x => ζ (φ x)) ^ 2 ≤ (1 + rhoSh) * ∫ x in (57 : ℝ)..60, ζ (φ x) ^ 2 * φ' x := by
    rw [Nn_sq ⟨c1, c2⟩, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on_of_le_Ioo h5760 (ii_of_cont ⟨c1, c2⟩ hζφ)
      ((((hζφ.pow 2).mul hφ'c).intervalIntegrable_of_Icc h5760).const_mul _) fun x hx => ?_
    have hx' := Ioo_subset_Icc_self hx
    have hσ : 0 < x + c := sig_pos ⟨c1, c2⟩ hx'
    have hY := hYpos x hx'
    have hdy := hpos x hx
    have hr := hrat x hx
    rw [pow_one, div_div, div_le_iff₀ (mul_pos hσ hdy)] at hr
    have hW : Wt c x ≤ (1 + rhoSh) * φ' x := by
      simp only [Wt, hφ']
      have n1 := hσ.ne'; have n2 := hY.ne'
      have e : (1 + rhoSh) * (dY (x + c) / Y (x + c)) =
          (1 + rhoSh) * ((x + c) * dY (x + c)) / Y (x + c) / (x + c) := by field_simp
      rw [e, inv_eq_one_div]
      gcongr
      rw [le_div_iff₀ hY, one_mul]; exact hr
    calc Wt c x * ζ (φ x) ^ 2 ≤ (1 + rhoSh) * φ' x * ζ (φ x) ^ 2 :=
          mul_le_mul_of_nonneg_right hW (sq_nonneg _)
      _ = (1 + rhoSh) * (ζ (φ x) ^ 2 * φ' x) := by ring
  -- (d) substitution
  have hsubst : (∫ x in (57 : ℝ)..60, ζ (φ x) ^ 2 * φ' x) = ∫ s in φ 57..φ 60, ζ s ^ 2 := by
    have := intervalIntegral.integral_comp_mul_deriv'' (a := 57) (b := 60) (f := φ) (f' := φ')
      (g := fun s => ζ s ^ 2) (by rw [uIcc_of_le h5760]; exact hφc)
      (fun x hx => by
        rw [min_eq_left h5760, max_eq_right h5760] at hx
        have hx' := Ioo_subset_Icc_self hx
        have h1 : HasDerivAt (fun x => Y (x + c)) (dY (x + c)) x := (hD x hx).comp_add_const x c
        exact (h1.log (hYpos x hx').ne').hasDerivWithinAt)
      (by rw [uIcc_of_le h5760]; exact hφ'c)
      (by
        rw [uIcc_of_le h5760]
        refine hζ2.mono ?_
        rintro _ ⟨x, hx, rfl⟩; exact hsub60 (hφin x hx))
    simpa [Function.comp] using this
  -- (e) weight
  have hφ57 := hφin 57 ⟨le_rfl, h5760⟩
  have hφ60 := hφin 60 ⟨h5760, le_rfl⟩
  have hφle : φ 57 ≤ φ 60 := by
    show Real.log (Y (57 + c)) ≤ Real.log (Y (60 + c))
    refine Real.log_le_log (hYpos 57 ⟨le_rfl, h5760⟩) ?_
    have a := (abs_le.1 (hYb 57 ⟨le_rfl, h5760⟩)).2
    have b := (abs_le.1 (hYb 60 ⟨h5760, le_rfl⟩)).1
    linarith [heS.2]
  have hIs : Icc (φ 57) (φ 60) ⊆ Icc (Real.log 28) L1 :=
    Icc_subset_Icc hφ57.1 (hφ60.2.trans hL1)
  have he : (∫ s in φ 57..φ 60, ζ s ^ 2) ≤ κ * ∫ s in φ 57..φ 60, om s * ζ s ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hφle ((hζ2.mono hIs).intervalIntegrable_of_Icc hφle)
      ((((hom.continuousOn.mul hζ2).mono hIs).intervalIntegrable_of_Icc hφle).const_mul _) fun s hs => ?_
    have hes : Real.exp s ≤ ymax := by
      have h1 : Real.exp s ≤ Real.exp (φ 60) := Real.exp_le_exp.2 hs.2
      rw [hφ, Real.exp_log (hYpos 60 ⟨h5760, le_rfl⟩)] at h1
      have := hYhi 60 ⟨h5760, le_rfl⟩
      unfold ymax; linarith
    have := hκ s hes
    calc ζ s ^ 2 ≤ (κ * om s) * ζ s ^ 2 := le_mul_of_one_le_left (sq_nonneg _) this
      _ = κ * (om s * ζ s ^ 2) := by ring
  -- (f) extend the interval
  have hext : (∫ s in φ 57..φ 60, om s * ζ s ^ 2) ≤ ∫ s in Real.log 28..L1, om s * ζ s ^ 2 := by
    have hL : Real.log 28 ≤ L1 := hφ57.1.trans (hφle.trans (hφ60.2.trans hL1))
    refine intervalIntegral.integral_mono_interval hφ57.1 hφle (hφ60.2.trans hL1) ?_
      ((hom.continuousOn.mul hζ2).intervalIntegrable_of_Icc hL)
    exact Filter.Eventually.of_forall fun s => mul_nonneg (hom0 s) (sq_nonneg _)
  calc Nn c (fun x => ζ (φ x)) ^ 2 ≤ (1 + rhoSh) * ∫ x in (57 : ℝ)..60, ζ (φ x) ^ 2 * φ' x := hab
    _ = (1 + rhoSh) * ∫ s in φ 57..φ 60, ζ s ^ 2 := by rw [hsubst]
    _ ≤ (1 + rhoSh) * (κ * ∫ s in Real.log 28..L1, om s * ζ s ^ 2) :=
        mul_le_mul_of_nonneg_left (he.trans (mul_le_mul_of_nonneg_left hext hκ0)) (by linarith)
    _ = (1 + rhoSh) * κ * ∫ s in Real.log 28..L1, om s * ζ s ^ 2 := by ring

/-! ### The objects at one time -/

/-- `z_k(x) = z^A_k(Y(x + σ_tip))`. -/
def zS (S : Shrinker) (D : SlowData) (B : BSData) (τ : ℝ) (ub : ℝ → ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  sDer k (B.vA τ) (Real.log ((chartW S D (-S.sigmaTip) (B.alpha τ) ub).Y (x + S.sigmaTip)))
/-- `d_k(x) = Dᵏd(x + σ_tip)`. -/
def dS (S : Shrinker) (D : SlowData) (B : BSData) (τ : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  sDer k (SA.D1.TR.dProfC D (B.alpha τ) (-S.sigmaTip)) (Real.log (x + S.sigmaTip))
/-- `P⁽ⁱ⁾(x)`. -/
def PS (D : SlowData) (B : BSData) (τ : ℝ) (i : ℕ) (x : ℝ) : ℝ := Pj D (B.alpha τ) i x
/-- `Z₃ = (1 + ρ)^{1/2} (y_max⁵/28 · X₁(τ))^{1/2}`, `Z₄` with `X₂`. -/
def ZS (B : BSData) (j : Fin 3) (τ : ℝ) : ℝ := √(1 + rhoSh) * √(ymax ^ 5 / 28 * SA.XA B j τ)

theorem Xd_nonneg (v : ℝ → ℝ) (j : ℕ) : 0 ≤ SA.Xd v j := by
  unfold SA.Xd
  refine intervalIntegral.integral_nonneg (Real.log_le_log (by norm_num) (by norm_num)) fun s _ => ?_
  exact mul_nonneg (by unfold SA.epsOm; positivity) (sq_nonneg _)

theorem XA_nonneg (B : BSData) (j : Fin 3) (τ : ℝ) : 0 ≤ SA.XA B j τ := Xd_nonneg _ _

/-- `|Y − σ| ≤ e` on the closed shell (continuity at `x = 60`). -/
theorem Ybd_closed {S : Shrinker} {D : SlowData} {B : BSData} {τ : ℝ} {ub : ℝ → ℝ} (hub : ContDiff ℝ ∞ ub)
    (hSh : TipRay.ShellData S D B τ ub) :
    ∀ x ∈ Icc (57 : ℝ) 60, |(chartW S D (-S.sigmaTip) (B.alpha τ) ub).Y (x + S.sigmaTip) - (x + S.sigmaTip)| ≤ eSh := by
  have hYc : Continuous fun x => (chartW S D (-S.sigmaTip) (B.alpha τ) ub).Y (x + S.sigmaTip) := by
    show Continuous fun x => S.rayY (S.Psi (x + S.sigmaTip + -S.sigmaTip) (ub (x + S.sigmaTip + -S.sigmaTip)))
    exact (contDiff_tipY S hub).continuous.comp ((continuous_id.add continuous_const).add continuous_const)
  have hF : ContinuousOn (fun x => |(chartW S D (-S.sigmaTip) (B.alpha τ) ub).Y (x + S.sigmaTip) -
      (x + S.sigmaTip)|) (closure (Ico (57 : ℝ) 60)) :=
    ((hYc.sub (continuous_id.add continuous_const)).abs).continuousOn
  intro x hx
  rw [← closure_Ico (by norm_num : (57 : ℝ) ≠ 60)] at hx
  refine le_on_closure (fun y hy => ?_) hF continuousOn_const hx
  obtain ⟨-, -, -, hB⟩ := hSh y hy
  have := hB.2.2.2.2.2.2.2.2.1
  rwa [chartW_Y S D hub]

/-! ### `OneHyp` from the shell data -/

variable {S : Shrinker} {D : SlowData5} {B : BSData} {K : BSConsts} {τ τ' : ℝ} {ub : ℝ → ℝ} {r : MDataWit}

theorem zS_cont (hTE : SA.D1.TR.TipEncl S) (hSR : SA.D1.SAReg B τ') (hτ : τ ∈ Icc B.τ₁ τ')
    (hub : ContDiff ℝ ∞ ub) (hSh : TipRay.ShellData S D.toSlowData B τ ub) (k : ℕ) :
    ContinuousOn (zS S D.toSlowData B τ ub k) (Icc (57 : ℝ) 60) := by
  obtain ⟨c1, c2⟩ := SA.D1.TR.tipEncl_bounds hTE
  have hYb := Ybd_closed hub hSh
  have heS : (0 : ℝ) ≤ eSh ∧ eSh ≤ 1e-40 := by norm_num [eSh]
  have hYc : Continuous fun x => (chartW S D.toSlowData (-S.sigmaTip) (B.alpha τ) ub).Y (x + S.sigmaTip) := by
    show Continuous fun x => S.rayY (S.Psi (x + S.sigmaTip + -S.sigmaTip) (ub (x + S.sigmaTip + -S.sigmaTip)))
    exact (contDiff_tipY S hub).continuous.comp ((continuous_id.add continuous_const).add continuous_const)
  have hζ : ContinuousOn (sDer k (B.vA τ)) (Ioo (Real.log 14) (Real.log 700)) :=
    ((SA.D1.within_continuousOnR hSR hτ k).mono Ioo_subset_Icc_self).congr fun s hs =>
      SA.D1.sDer_eq_withinR hSR hτ k hs
  have hpos : ∀ x ∈ Icc (57 : ℝ) 60, 0 < (chartW S D.toSlowData (-S.sigmaTip) (B.alpha τ) ub).Y (x + S.sigmaTip) :=
    fun x hx => by have := (abs_le.1 (hYb x hx)).1; linarith [hx.1]
  refine hζ.comp (hYc.continuousOn.log fun x hx => (hpos x hx).ne') fun x hx => ?_
  have a := abs_le.1 (hYb x hx)
  exact ⟨Real.log_lt_log (by norm_num) (by linarith [a.1, hx.1]),
    Real.log_lt_log (hpos x hx) (by linarith [a.2, hx.2])⟩

theorem dS_cont (hTE : SA.D1.TR.TipEncl S) (k : ℕ) (hk : k ≤ 4) :
    ContinuousOn (dS S D.toSlowData B τ k) (Icc (57 : ℝ) 60) := by
  obtain ⟨c1, c2⟩ := SA.D1.TR.tipEncl_bounds hTE
  have hd := dProfC_cdo D (B.alpha τ) (cs := -S.sigmaTip) (by linarith)
  have hJ : ContinuousOn (fun σ => ChartSys.Dat k σ (fun m => iteratedDeriv m
      (SA.D1.TR.dProfC D.toSlowData (B.alpha τ) (-S.sigmaTip)) σ)) (Ioi 26) := by
    have c0 := continuousOn_iteratedDeriv_of_cdo isOpen_Ioi hd 0
    have c1' := continuousOn_iteratedDeriv_of_cdo isOpen_Ioi hd 1
    have c2' := continuousOn_iteratedDeriv_of_cdo isOpen_Ioi hd 2
    have c3' := continuousOn_iteratedDeriv_of_cdo isOpen_Ioi hd 3
    have c4' := continuousOn_iteratedDeriv_of_cdo isOpen_Ioi hd 4
    have s : ContinuousOn (fun σ : ℝ => σ) (Ioi (26 : ℝ)) := continuousOn_id
    rcases k with _ | _ | _ | _ | _ | k
    · exact c0
    · exact s.mul c1'
    · exact (s.mul c1').add ((s.pow 2).mul c2')
    · exact ((s.mul c1').add ((continuousOn_const.mul (s.pow 2)).mul c2')).add ((s.pow 3).mul c3')
    · exact (((s.mul c1').add ((continuousOn_const.mul (s.pow 2)).mul c2')).add
        ((continuousOn_const.mul (s.pow 3)).mul c3')).add ((s.pow 4).mul c4')
    · exact continuousOn_const
  have hmap : MapsTo (fun x : ℝ => x + S.sigmaTip) (Icc (57 : ℝ) 60) (Ioi 26) := fun x hx => by
    show (26 : ℝ) < x + S.sigmaTip; linarith [hx.1]
  refine (hJ.comp (continuous_id.add continuous_const).continuousOn hmap).congr fun x hx => ?_
  exact sDer_dP hd (hmap hx) hk

theorem PS_cont (i : ℕ) : ContinuousOn (PS D.toSlowData B τ i) (Icc (57 : ℝ) 60) := by
  have h1 := (continuousOn_iteratedDeriv_of_cdo isOpen_Ioi (psi3_cdo D) (i + 1)).mono Icc_sub_Ioi
  have h2 := (continuousOn_iteratedDeriv_of_cdo isOpen_Ioi (h2_cdo D) (i + 1)).mono Icc_sub_Ioi
  exact (continuousOn_const.mul h1).add (continuousOn_const.mul h2)

/-- **`OneHyp` from the shell chart** at one time. -/
theorem oneHyp_of_shell (hTE : SA.D1.TR.TipEncl S) (hSP : ShellProfNum S D) (hr : r.ok K)
    (hSR : SA.D1.SAReg B τ') (hτ : τ ∈ Icc B.τ₁ τ') (hub : ContDiff ℝ ∞ ub) (hα : |B.alpha τ| ≤ 2.5e-4)
    (heq : EqOn (wOf D.toSlowData (B.alpha τ) ub) (B.w D.toSlowData τ) (Icc (-XS) XS))
    (hSh : TipRay.ShellData S D.toSlowData B τ ub)
    (hE : ∀ j < 3, energyA (B.vA τ) j ≤ 2 * K.Eh j) :
    OneHyp S.sigmaTip (wOf D.toSlowData (B.alpha τ) ub) (zS S D.toSlowData B τ ub) (dS S D.toSlowData B τ)
      (PS D.toSlowData B τ) r (ZS B 1 τ) (ZS B 2 τ) := by
  obtain ⟨c1, c2⟩ := SA.D1.TR.tipEncl_bounds hTE
  have hc : CB S.sigmaTip := ⟨c1, c2⟩
  have hw := wOf_cdo D hub (B.alpha τ)
  have hd := dProfC_cdo D (B.alpha τ) (cs := -S.sigmaTip) (by linarith)
  set Yf := (chartW S D.toSlowData (-S.sigmaTip) (B.alpha τ) ub).Y with hYf
  set dYf := (chartW S D.toSlowData (-S.sigmaTip) (B.alpha τ) ub).dY with hdYf
  have hYc : Continuous Yf := by
    show Continuous fun σ => S.rayY (S.Psi (σ + -S.sigmaTip) (ub (σ + -S.sigmaTip)))
    exact (contDiff_tipY S hub).continuous.comp (continuous_id.add continuous_const)
  have hdYc : Continuous dYf := by
    show Continuous fun σ => (1 - S.k (σ + -S.sigmaTip) * ub (σ + -S.sigmaTip)) * S.rayY (S.T (σ + -S.sigmaTip)) -
      deriv ub (σ + -S.sigmaTip) * S.rayH (S.T (σ + -S.sigmaTip))
    exact (contDiff_tipYp S hub).continuous.comp (continuous_id.add continuous_const)
  have hYb := Ybd_closed hub hSh
  -- the change of variables for `z^A_k`
  have hcov : ∀ k : ℕ, ∀ {om : ℝ → ℝ} {κ L1 : ℝ}, Continuous om → (∀ s, 0 ≤ om s) → 0 ≤ κ →
      (∀ s, Real.exp s ≤ ymax → 1 ≤ κ * om s) → Real.log 60 ≤ L1 → L1 < Real.log 700 →
      Nn S.sigmaTip (zS S D.toSlowData B τ ub k) ^ 2 ≤
        (1 + rhoSh) * κ * ∫ s in Real.log 28..L1, om s * sDer k (B.vA τ) s ^ 2 := by
    intro k om κ L1 hom hom0 hκ0 hκ hL1 hL1'
    have hζ : ContinuousOn (sDer k (B.vA τ)) (Ioo (Real.log 14) (Real.log 700)) :=
      ((SA.D1.within_continuousOnR hSR hτ k).mono Ioo_subset_Icc_self).congr fun s hs =>
        SA.D1.sDer_eq_withinR hSR hτ k hs
    refine cov_le hc hYc hdYc (fun x hx => (hSh x (Ioo_subset_Ico_self hx)).1)
      (fun x hx => (hSh x (Ioo_subset_Ico_self hx)).2.1) (fun x hx => ?_) hYb hζ hom hom0 hκ0 hκ hL1 hL1'
    have hB := (hSh x (Ioo_subset_Ico_self hx)).2.2.2
    have := (hB.2.2.2.2.2.2.2.2.2.2 1 (by norm_num)).2
    rwa [← chartW_Y S D.toSlowData hub, ← chartW_dY S D.toSlowData hub] at this
  have l60 : Real.log 60 < Real.log 700 := Real.log_lt_log (by norm_num) (by norm_num)
  have l350 : Real.log 60 ≤ Real.log 350 := Real.log_le_log (by norm_num) (by norm_num)
  have l350' : Real.log 350 < Real.log 700 := Real.log_lt_log (by norm_num) (by norm_num)
  have hym : 0 < ymax := consts_pos.2.2.2.2.2.1
  -- `k ≤ 2`: `om = 28/y`, `κ = y_max/28`
  have hzE : ∀ j : Fin 3, Nn S.sigmaTip (zS S D.toSlowData B τ ub j) ≤ r.zq j := by
    intro j
    have h1 := hcov j (om := fun s => 28 / Real.exp s) (κ := ymax / 28) (L1 := Real.log 60)
      SA.D1.continuous_omega (fun s => by positivity) (by positivity)
      (fun s hs => by
        rw [div_mul_div_comm, mul_comm, le_div_iff₀ (by positivity), one_mul]
        nlinarith [Real.exp_pos s]) le_rfl l60
    have h2 := SA.D1.core_energy_leR hSR hτ j
    have h3 : SA.EA B j τ ≤ 2 * K.Eh j := hE j j.isLt
    refine Nn_le_of_int hc (hr.zq j).1 (C := Nn S.sigmaTip (zS S D.toSlowData B τ ub j) ^ 2) ?_ ?_
    · rw [Nn_sq hc]
    · refine h1.trans ?_
      refine le_trans ?_ (hr.zq j).2
      unfold QE
      have hκ : 0 ≤ (1 + rhoSh) * (ymax / 28) := by norm_num [rhoSh]; positivity
      calc (1 + rhoSh) * (ymax / 28) * (∫ s in Real.log 28..Real.log 60, 28 / Real.exp s * sDer j (B.vA τ) s ^ 2)
          ≤ (1 + rhoSh) * (ymax / 28) * (2 * K.Eh j) :=
            mul_le_mul_of_nonneg_left (h2.trans h3) hκ
        _ = (1 + rhoSh) * (ymax / 28) * 2 * K.Eh j := by ring
  -- `k = 3, 4`: `om = ε om`, `κ = y_max⁵/28`
  have hzX : ∀ j : Fin 3, 1 ≤ (j : ℕ) →
      Nn S.sigmaTip (zS S D.toSlowData B τ ub ((j : ℕ) + 2)) ≤ ZS B j τ := by
    intro j _
    have h1 := hcov ((j : ℕ) + 2) (om := SA.epsOm) (κ := ymax ^ 5 / 28) (L1 := Real.log 350)
      SA.D1.continuous_epsOm (fun s => by unfold SA.epsOm; positivity) (by positivity)
      (fun s hs => by
        unfold SA.epsOm
        have he : Real.exp (-(4 * s)) = (Real.exp s ^ 4)⁻¹ := by
          rw [← Real.exp_nat_mul, ← Real.exp_neg]; ring_nf
        rw [he]
        have hes : 0 < Real.exp s := Real.exp_pos s
        have h5 : Real.exp s ^ 5 ≤ ymax ^ 5 := pow_le_pow_left₀ hes.le hs 5
        field_simp
        nlinarith [pow_pos hes 5]) l350 l350'
    have hX : (∫ s in Real.log 28..Real.log 350, SA.epsOm s * sDer ((j : ℕ) + 2) (B.vA τ) s ^ 2) = SA.XA B j τ :=
      rfl
    rw [hX] at h1
    have hXn := XA_nonneg B j τ
    have e : (1 + rhoSh) * (ymax ^ 5 / 28) * SA.XA B j τ = (ZS B j τ) ^ 2 := by
      unfold ZS
      rw [mul_pow, Real.sq_sqrt (by norm_num [rhoSh]), Real.sq_sqrt (by positivity)]; ring
    rw [e] at h1
    exact (pow_le_pow_iff_left₀ (Nn_nonneg _) (by unfold ZS; positivity) (by norm_num)).1 h1
  refine
    { hc := hc
      w_smooth := hw
      z_cont := fun k _ => zS_cont hTE hSR hτ hub hSh k
      d_cont := fun k hk => dS_cont hTE k hk
      P_cont := fun i _ => PS_cont i
      ident := ?_
      z0 := hzE 0
      z1 := hzE 1
      z2 := hzE 2
      z3 := hzX 1 (by norm_num)
      z4 := hzX 2 (by norm_num)
      dk := ?_
      P2 := ?_
      P3 := ?_
      P4 := ?_
      P2sq := ?_
      rS := hr.rS
      isq := hr.isq }
  · -- the jet form of the chart identity
    intro x hx k hk
    obtain ⟨-, -, hId, hB⟩ := hSh x (Ioo_subset_Ico_self hx)
    have e1 := hId k hk
    have e2 := sDer_split hc hw hd heq hx hk
    have hx28 : 28 < x := by linarith [hx.1]
    have hχ := chi_le hB (w := wOf D.toSlowData (B.alpha τ) ub) (P := PS D.toSlowData B τ) (x := x)
      (u3 := iteratedDeriv 3 ub x) (u4 := iteratedDeriv 4 ub x) (u5 := iteratedDeriv 5 ub x)
      (ub_jet D hub (B.alpha τ) hx28 2) (ub_jet D hub (B.alpha τ) hx28 3) (ub_jet D hub (B.alpha τ) hx28 4) hk
    have hz : zS S D.toSlowData B τ ub k x = Gd S.sigmaTip (wOf D.toSlowData (B.alpha τ) ub) k x +
        dS S D.toSlowData B τ k x +
        ((Ak k (x + S.sigmaTip) (cv S D.toSlowData (-S.sigmaTip) (B.alpha τ) ub (x + S.sigmaTip)) +
            pExp ^ k * (Uprof (B.alpha τ) (x + S.sigmaTip) -
              Uprof (B.alpha τ) (cv S D.toSlowData (-S.sigmaTip) (B.alpha τ) ub (x + S.sigmaTip) .Y))) +
          Bk2 k (x + S.sigmaTip) (cv S D.toSlowData (-S.sigmaTip) (B.alpha τ) ub (x + S.sigmaTip)) *
            iteratedDeriv 3 ub x +
          Bk3 k (x + S.sigmaTip) (cv S D.toSlowData (-S.sigmaTip) (B.alpha τ) ub (x + S.sigmaTip)) *
            iteratedDeriv 4 ub x +
          Bk4 k (x + S.sigmaTip) (cv S D.toSlowData (-S.sigmaTip) (B.alpha τ) ub (x + S.sigmaTip)) *
            iteratedDeriv 5 ub x +
          EQ k (cv S D.toSlowData (-S.sigmaTip) (B.alpha τ) ub (x + S.sigmaTip)) * iteratedDeriv 3 ub x ^ 2) := by
      unfold zS dS
      rw [e1, e2]; ring
    rw [hz]
    have e3 : Gd S.sigmaTip (wOf D.toSlowData (B.alpha τ) ub) k x -
        (Gd S.sigmaTip (wOf D.toSlowData (B.alpha τ) ub) k x + dS S D.toSlowData B τ k x +
          ((Ak k (x + S.sigmaTip) (cv S D.toSlowData (-S.sigmaTip) (B.alpha τ) ub (x + S.sigmaTip)) +
            pExp ^ k * (Uprof (B.alpha τ) (x + S.sigmaTip) -
              Uprof (B.alpha τ) (cv S D.toSlowData (-S.sigmaTip) (B.alpha τ) ub (x + S.sigmaTip) .Y))) +
          Bk2 k (x + S.sigmaTip) (cv S D.toSlowData (-S.sigmaTip) (B.alpha τ) ub (x + S.sigmaTip)) *
            iteratedDeriv 3 ub x +
          Bk3 k (x + S.sigmaTip) (cv S D.toSlowData (-S.sigmaTip) (B.alpha τ) ub (x + S.sigmaTip)) *
            iteratedDeriv 4 ub x +
          Bk4 k (x + S.sigmaTip) (cv S D.toSlowData (-S.sigmaTip) (B.alpha τ) ub (x + S.sigmaTip)) *
            iteratedDeriv 5 ub x +
          EQ k (cv S D.toSlowData (-S.sigmaTip) (B.alpha τ) ub (x + S.sigmaTip)) * iteratedDeriv 3 ub x ^ 2) -
          dS S D.toSlowData B τ k x) =
        -((Ak k (x + S.sigmaTip) (cv S D.toSlowData (-S.sigmaTip) (B.alpha τ) ub (x + S.sigmaTip)) +
            pExp ^ k * (Uprof (B.alpha τ) (x + S.sigmaTip) -
              Uprof (B.alpha τ) (cv S D.toSlowData (-S.sigmaTip) (B.alpha τ) ub (x + S.sigmaTip) .Y))) +
          Bk2 k (x + S.sigmaTip) (cv S D.toSlowData (-S.sigmaTip) (B.alpha τ) ub (x + S.sigmaTip)) *
            iteratedDeriv 3 ub x +
          Bk3 k (x + S.sigmaTip) (cv S D.toSlowData (-S.sigmaTip) (B.alpha τ) ub (x + S.sigmaTip)) *
            iteratedDeriv 4 ub x +
          Bk4 k (x + S.sigmaTip) (cv S D.toSlowData (-S.sigmaTip) (B.alpha τ) ub (x + S.sigmaTip)) *
            iteratedDeriv 5 ub x +
          EQ k (cv S D.toSlowData (-S.sigmaTip) (B.alpha τ) ub (x + S.sigmaTip)) * iteratedDeriv 3 ub x ^ 2) := by
      ring
    rw [e3, abs_neg]
    exact hχ
  · intro k
    have h := hSP.dDint (B.alpha τ) hα k
    refine Nn_le_of_int hc (hr.rD k).1 (C := dShI k) ?_ (hr.rD k).2
    have e : (∫ x in (57 : ℝ)..60, Wt S.sigmaTip x * dS S D.toSlowData B τ k x ^ 2) =
        ∫ σ in (57 + S.sigmaTip)..(60 + S.sigmaTip),
          sDer k (SA.D1.TR.dProfC D.toSlowData (B.alpha τ) (-S.sigmaTip)) (Real.log σ) ^ 2 / σ := by
      rw [← intervalIntegral.integral_comp_add_right]
      refine intervalIntegral.integral_congr fun x _ => ?_
      simp only [Wt, dS]; rw [div_eq_mul_inv, mul_comm]
    rw [e]; exact h
  · have h := hSP.Pint (B.alpha τ) hα 0
    refine Nn_le_of_int hc hr.rP2.1 (C := PShI 0) ?_ hr.rP2.2
    refine le_of_eq_of_le ?_ h
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [Wt, PS, Fin.val_zero, zero_add]; rw [div_eq_mul_inv, mul_comm]
  · have h := hSP.Pint (B.alpha τ) hα 1
    refine Nn_le_of_int hc hr.rP3.1 (C := PShI 1) ?_ hr.rP3.2
    refine le_of_eq_of_le ?_ h
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [Wt, PS, Fin.val_one]; rw [div_eq_mul_inv, mul_comm]
  · have h := hSP.Pint (B.alpha τ) hα 2
    refine Nn_le_of_int hc hr.rP4.1 (C := PShI 2) ?_ hr.rP4.2
    refine le_of_eq_of_le ?_ h
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [Wt, PS, Fin.val_two]; rw [div_eq_mul_inv, mul_comm]
  · have h := hSP.P2sq (B.alpha τ) hα
    refine Nn_le_of_int hc hr.rP2sq.1 (C := P2sqSh) ?_ hr.rP2sq.2
    refine le_of_eq_of_le ?_ h
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [Wt, PS]; rw [div_eq_mul_inv, mul_comm, ← pow_mul]

/-! ### Axiom checks -/

/-- info: 'CWFlow.Hairclip.FluxM.cov_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cov_le
/-- info: 'CWFlow.Hairclip.FluxM.oneHyp_of_shell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms oneHyp_of_shell

end CWFlow.Hairclip.FluxM
