import CWFlow.Hairclip.LemmaU.PUEnergyLeib
import CWFlow.Hairclip.LemmaU.ForcingNorm

/-!
# Lemma U, unit M4b (part 3): the pointwise split of `2Ψ z_j ∂_s^j vRHS`

Records `s1spec/writeup/lean_wp/TAKEOVER/LU_M4B/`. New file; nothing existing is edited.

On the open chart interval `I = (ln 14, ln Ymax(t))` (where `s ↦ v(t, eˢ)` is `C^∞`), with M2's
`vRHS = −c z₁ − ε L[A₂z₂ + A₁z₁ + A₀z₀] + R̂` (`vRHS_eq_coef`):

* `iteratedDeriv_vRHS`: `∂^j vRHS = −∂^j(c z₁) − EJ_j + ∂^j R̂`, where `EJ_j` is the Leibniz expansion of `∂^j(ε L𝒢)`
  in the jets `ε^{(k)} = (−4)^k ε`, `A_i^{(r)} = aJ i r`, `z_k = zU k` (`GJ n` = jets of `𝒢`);
* `tSum_eq` (`ring`): `−2 X₀ z_j EJ_j = Σ_i T_{j,i}(ε, X, A_i-jets, z)` — the integrands of `SAD1/DivAlg*`;
* `pair_split`: `Ψ·2z_j∂^j vRHS = 2Ψz_j(−∂^j(cz₁)) + Σ_i T_{j,i}(ε, psiJ, aJ, zU) + 2Ψz_j∂^jR̂` (`j < 3`).
-/

open Set Real MeasureTheory intervalIntegral Filter Topology
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.Step3.LemmaU.PUE

open CWFlow.Hairclip CWFlow.Hairclip.Step3 CWFlow.Hairclip.Step3.LemmaU.PU
open CWFlow.Hairclip.Step3.SA.D1.Div

/-! ### Scalar jet algebra -/

/-- `Σ_i T_{j,i}` (`SAD1/DivAlg*`). -/
def tSum (j : ℕ) (e : ℝ) (X : ℕ → ℝ) (a : ℕ → ℕ → ℝ) (z : ℕ → ℝ) : ℝ :=
  match j with
  | 0 => T_0_0 e X (a 0) z + T_0_1 e X (a 1) z + T_0_2 e X (a 2) z
  | 1 => T_1_0 e X (a 0) z + T_1_1 e X (a 1) z + T_1_2 e X (a 2) z
  | _ => T_2_0 e X (a 0) z + T_2_1 e X (a 1) z + T_2_2 e X (a 2) z

/-- The jets of `𝒢 = Σ_i A_i z_i`: `𝒢^{(n)} = Σ_i Σ_l C(n,l) A_i^{(l)} z_{n−l+i}`. -/
def GJ (a : ℕ → ℕ → ℝ) (z : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range 3, ∑ l ∈ Finset.range (n + 1), (n.choose l : ℝ) * a i l * z (n - l + i)

/-- The jets of `ε L𝒢`: `(εL𝒢)^{(j)} = Σ_k C(j,k)(−4)^kε (𝒢^{(j−k+2)} − 5𝒢^{(j−k+1)} + 6𝒢^{(j−k)})`. -/
def EJ (e : ℝ) (a : ℕ → ℕ → ℝ) (z : ℕ → ℝ) (j : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (j + 1), (j.choose k : ℝ) * ((-4) ^ k * e) *
    (GJ a z (j - k + 2) - 5 * GJ a z (j - k + 1) + 6 * GJ a z (j - k))

/-- **The generated `T_{j,i}` are the `A_i` shares of `−2Ξz_jD^j(εL𝒢)`** (`ring`, levels 0, 1, 2). -/
theorem tSum_eq (j : ℕ) (hj : j < 3) (e : ℝ) (X : ℕ → ℝ) (a : ℕ → ℕ → ℝ) (z : ℕ → ℝ) :
    -2 * X 0 * z j * EJ e a z j = tSum j e X a z := by
  interval_cases j <;>
    simp only [EJ, GJ, tSum, T_0_0, T_0_1, T_0_2, T_1_0, T_1_1, T_1_2, T_2_0, T_2_1, T_2_2,
      Finset.sum_range_succ, Finset.sum_range_zero] <;>
    norm_num [Nat.choose] <;> ring

/-! ### Analytic jets on the open chart interval -/

section jets

variable {B : BSData} {σ : ℝ}

/-- `𝒢 = A₂z₂ + A₁z₁ + A₀z₀` (the form inside `vRHS_eq_coef`). -/
def GA (B : BSData) (t : ℝ) : ℝ → ℝ := fun s' => A2U B t s' * sDer 2 (B.v t) s'
  + A1U B t s' * sDer 1 (B.v t) s' + A0U B t s' * sDer 0 (B.v t) s'

/-- The open chart interval at time `t`. -/
abbrev IU (B : BSData) (t : ℝ) : Set ℝ := Ioo (Real.log 14) (Real.log (B.Ymax t))

theorem AU_contDiffOn' (hpos : lamPos_input B σ) (hsm : smooth_input B σ) {t : ℝ} (ht : t ∈ Icc B.τ₁ σ)
    (i : ℕ) : ContDiffOn ℝ ∞ (AU B t i) (IU B t) := by
  have hV : ContDiffOn ℝ ∞ (SA.D1.Vsl B t) (IU B t) := (fexp_contDiffOn hsm ht).mono Ioo_subset_Icc_self
  obtain ⟨h2, h1', h0⟩ := AU_contDiffOn (lam1_pos hpos ht) (hpos t ht) isOpen_Ioo hV
  rcases i with _ | _ | i
  · exact h0
  · exact h1'
  · exact h2

theorem sDer_contDiffOn (hpos : lamPos_input B σ) (hsm : smooth_input B σ) {t : ℝ} (ht : t ∈ Icc B.τ₁ σ)
    (k : ℕ) : ContDiffOn ℝ ∞ (fun s => sDer k (B.v t) s) (IU B t) :=
  contDiffOn_iteratedDeriv_open isOpen_Ioo (vsl_contDiffOn hpos hsm ht) k

theorem GA_eq (B : BSData) (t : ℝ) :
    GA B t = AU B t 0 * iteratedDeriv 0 (fun s => B.v t (Real.exp s))
      + AU B t 1 * iteratedDeriv 1 (fun s => B.v t (Real.exp s))
      + AU B t 2 * iteratedDeriv 2 (fun s => B.v t (Real.exp s)) := by
  funext s
  simp only [GA, Pi.add_apply, Pi.mul_apply, AU, sDer]
  ring

theorem GA_contDiffOn (hpos : lamPos_input B σ) (hsm : smooth_input B σ) {t : ℝ} (ht : t ∈ Icc B.τ₁ σ) :
    ContDiffOn ℝ ∞ (GA B t) (IU B t) := by
  have hv := vsl_contDiffOn hpos hsm ht
  rw [GA_eq]
  exact (((AU_contDiffOn' hpos hsm ht 0).mul (contDiffOn_iteratedDeriv_open isOpen_Ioo hv 0)).add
    ((AU_contDiffOn' hpos hsm ht 1).mul (contDiffOn_iteratedDeriv_open isOpen_Ioo hv 1))).add
    ((AU_contDiffOn' hpos hsm ht 2).mul (contDiffOn_iteratedDeriv_open isOpen_Ioo hv 2))

/-- `𝒢^{(n)} = GJ n` on the open chart interval. -/
theorem iteratedDeriv_GA (hpos : lamPos_input B σ) (hsm : smooth_input B σ) {t : ℝ} (ht : t ∈ Icc B.τ₁ σ)
    (n : ℕ) {s : ℝ} (hs : s ∈ IU B t) :
    iteratedDeriv n (GA B t) s = GJ (fun i r => aJ B t i r s) (fun k => zU B k t s) n := by
  have hv := vsl_contDiffOn hpos hsm ht
  set vS := fun s => B.v t (Real.exp s)
  have cA : ∀ i, ContDiffAt ℝ n (AU B t i) s := fun i =>
    ((AU_contDiffOn' hpos hsm ht i).contDiffAt (isOpen_Ioo.mem_nhds hs)).of_le (by exact_mod_cast le_top)
  have cZ : ∀ k, ContDiffAt ℝ n (iteratedDeriv k vS) s := fun k =>
    (contDiffAt_iteratedDeriv_open isOpen_Ioo hv k hs).of_le (by exact_mod_cast le_top)
  have hprod : ∀ i, iteratedDeriv n (AU B t i * iteratedDeriv i vS) s =
      ∑ l ∈ Finset.range (n + 1), (n.choose l : ℝ) * aJ B t i l s * zU B (n - l + i) t s := by
    intro i
    rw [iteratedDeriv_mul (cA i) (cZ i)]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [iteratedDeriv_iteratedDeriv']
    rfl
  have p0 : ContDiffAt ℝ n (AU B t 0 * iteratedDeriv 0 vS) s := (cA 0).mul (cZ 0)
  have p1 : ContDiffAt ℝ n (AU B t 1 * iteratedDeriv 1 vS) s := (cA 1).mul (cZ 1)
  have p2 : ContDiffAt ℝ n (AU B t 2 * iteratedDeriv 2 vS) s := (cA 2).mul (cZ 2)
  have p01 : ContDiffAt ℝ n (AU B t 0 * iteratedDeriv 0 vS + AU B t 1 * iteratedDeriv 1 vS) s := p0.add p1
  rw [GA_eq, iteratedDeriv_add p01 p2, iteratedDeriv_add p0 p1, hprod 0, hprod 1, hprod 2]
  simp only [GJ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]

/-- `(L g)^{(m)} = g^{(m+2)} − 5g^{(m+1)} + 6g^{(m)}` on an open set where `g` is `C^∞`. -/
theorem iteratedDeriv_Lop {g : ℝ → ℝ} {O : Set ℝ} (hO : IsOpen O) (hg : ContDiffOn ℝ ∞ g O) (m : ℕ) {s : ℝ}
    (hs : s ∈ O) :
    iteratedDeriv m (SA.D1.Lop g) s =
      iteratedDeriv (m + 2) g s - 5 * iteratedDeriv (m + 1) g s + 6 * iteratedDeriv m g s := by
  have c : ∀ k, ContDiffAt ℝ m (iteratedDeriv k g) s := fun k =>
    (contDiffAt_iteratedDeriv_open hO hg k hs).of_le (by exact_mod_cast le_top)
  have e : SA.D1.Lop g = iteratedDeriv 2 g - (5 : ℝ) • iteratedDeriv 1 g + (6 : ℝ) • iteratedDeriv 0 g := by
    funext x
    simp only [SA.D1.Lop, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, iteratedDeriv_one,
      iteratedDeriv_zero]
  have q1 : ContDiffAt ℝ m ((5 : ℝ) • iteratedDeriv 1 g) s := (c 1).const_smul (5 : ℝ)
  have q0 : ContDiffAt ℝ m ((6 : ℝ) • iteratedDeriv 0 g) s := (c 0).const_smul (6 : ℝ)
  have q21 : ContDiffAt ℝ m (iteratedDeriv 2 g - (5 : ℝ) • iteratedDeriv 1 g) s := (c 2).sub q1
  rw [e, iteratedDeriv_add q21 q0,
    iteratedDeriv_sub (c 2) q1, iteratedDeriv_const_smul (c 1),
    iteratedDeriv_const_smul (c 0), iteratedDeriv_iteratedDeriv', iteratedDeriv_iteratedDeriv',
    iteratedDeriv_iteratedDeriv']
  simp only [smul_eq_mul, add_zero]

theorem Rhat_contDiff {t : ℝ} (cθ : ℝ) (h1 : 0 < B.lam1) (hl : 0 < B.lam t) : ContDiff ℝ ∞ (Rhat B cθ t) := by
  have e : Rhat B cθ t = fun s => B.b t * cθ * pExp * (pExp - 1) ^ 0 * Real.exp (-s) * U1s B t s
      - Real.exp (-(4 * s)) * NumUHair.cpF 0 (U1s B t s) := by
    funext s
    have := Rhat_jet h1 hl cθ 0 s
    rwa [iteratedDeriv_zero] at this
  have hU := U1s_contDiff (B := B) h1 hl
  have hc := contDiff_cpF 0
  rw [e]; fun_prop

theorem contDiff_cOf (a b cθ : ℝ) : ContDiff ℝ ∞ (SA.D1.cOf a b cθ) := by unfold SA.D1.cOf; fun_prop

/-- **`∂^j vRHS = −∂^j(c z₁) − EJ_j + ∂^j R̂`** on the open chart interval. -/
theorem iteratedDeriv_vRHS (hpos : lamPos_input B σ) (hsm : smooth_input B σ) {t : ℝ} (ht : t ∈ Icc B.τ₁ σ)
    (cθ : ℝ) (j : ℕ) {s : ℝ} (hs : s ∈ IU B t) :
    iteratedDeriv j (vRHS B cθ t) s =
      -iteratedDeriv j (fun s' => SA.D1.cOf (B.a t) (B.b t) cθ s' * sDer 1 (B.v t) s') s
        - EJ (epsU s) (fun i r => aJ B t i r s) (fun k => zU B k t s) j + iteratedDeriv j (Rhat B cθ t) s := by
  have h1 := lam1_pos hpos ht
  have hl := hpos t ht
  have hO : IsOpen (IU B t) := isOpen_Ioo
  have hV : ContDiffOn ℝ ∞ (SA.D1.Vsl B t) (IU B t) := (fexp_contDiffOn hsm ht).mono Ioo_subset_Icc_self
  have hG := GA_contDiffOn hpos hsm ht
  have ev : vRHS B cθ t =ᶠ[𝓝 s] fun s' => (-(SA.D1.cOf (B.a t) (B.b t) cθ s' * sDer 1 (B.v t) s')
      - epsU s' * SA.D1.Lop (GA B t) s') + Rhat B cθ t s' := by
    filter_upwards [hO.mem_nhds hs] with y hy
    rw [vRHS_eq_coef h1 hl hO hy hV]
    rfl
  -- smoothness at `s`
  have cZ1 : ContDiffAt ℝ ∞ (fun s' => sDer 1 (B.v t) s') s :=
    (sDer_contDiffOn hpos hsm ht 1).contDiffAt (hO.mem_nhds hs)
  have cC : ContDiffAt ℝ ∞ (fun s' => SA.D1.cOf (B.a t) (B.b t) cθ s' * sDer 1 (B.v t) s') s :=
    (contDiff_cOf _ _ _).contDiffAt.mul cZ1
  have cL : ContDiffOn ℝ ∞ (SA.D1.Lop (GA B t)) (IU B t) := by
    have e : SA.D1.Lop (GA B t) = fun x => iteratedDeriv 2 (GA B t) x - 5 * iteratedDeriv 1 (GA B t) x
        + 6 * iteratedDeriv 0 (GA B t) x := by
      funext x; simp only [SA.D1.Lop, iteratedDeriv_one, iteratedDeriv_zero]
    rw [e]
    exact (((contDiffOn_iteratedDeriv_open hO hG 2).sub (contDiffOn_const.mul
      (contDiffOn_iteratedDeriv_open hO hG 1))).add (contDiffOn_const.mul (contDiffOn_iteratedDeriv_open hO hG 0)))
  have cLs : ContDiffAt ℝ ∞ (SA.D1.Lop (GA B t)) s := cL.contDiffAt (hO.mem_nhds hs)
  have cE : ContDiffAt ℝ ∞ (fun s' => epsU s' * SA.D1.Lop (GA B t) s') s := contDiff_epsU.contDiffAt.mul cLs
  have cR : ContDiffAt ℝ ∞ (Rhat B cθ t) s := (Rhat_contDiff cθ h1 hl).contDiffAt
  have j1 : ∀ {f : ℝ → ℝ}, ContDiffAt ℝ ∞ f s → ContDiffAt ℝ j f s := fun h => h.of_le (by exact_mod_cast le_top)
  rw [ev.iteratedDeriv_eq j, iteratedDeriv_fun_add (j1 (cC.neg.sub cE)) (j1 cR),
    iteratedDeriv_fun_sub (j1 cC.neg) (j1 cE), iteratedDeriv_fun_neg,
    iteratedDeriv_fun_mul (j1 contDiff_epsU.contDiffAt) (j1 cLs)]
  congr 2
  unfold EJ
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [iteratedDeriv_epsU, iteratedDeriv_Lop hO hG _ hs, iteratedDeriv_GA hpos hsm ht _ hs,
    iteratedDeriv_GA hpos hsm ht _ hs, iteratedDeriv_GA hpos hsm ht _ hs]

/-- **The pointwise split of the pairing** (`j < 3`), at `s ∈ I`. -/
theorem pair_split (hpos : lamPos_input B σ) (hsm : smooth_input B σ) {t : ℝ} (ht : t ∈ Icc B.τ₁ σ)
    (cθ ρ : ℝ) {j : ℕ} (hj : j < 3) {s : ℝ} (hs : s ∈ IU B t) :
    PsiU B.lam1 (B.lam t) ρ s * (2 * zU B j t s * iteratedDeriv j (vRHS B cθ t) s) =
      2 * (PsiU B.lam1 (B.lam t) ρ s * zU B j t s *
          -iteratedDeriv j (fun s' => SA.D1.cOf (B.a t) (B.b t) cθ s' * sDer 1 (B.v t) s') s)
        + tSum j (epsU s) (fun m => WJ.psiJ B.lam1 (B.lam t) ρ m s) (fun i r => aJ B t i r s)
            (fun k => zU B k t s)
        + 2 * (PsiU B.lam1 (B.lam t) ρ s * sDer j (B.v t) s * iteratedDeriv j (Rhat B cθ t) s) := by
  have h1 := lam1_pos hpos ht
  have hl := hpos t ht
  rw [iteratedDeriv_vRHS hpos hsm ht cθ j hs, ← tSum_eq j hj]
  have hX : WJ.psiJ B.lam1 (B.lam t) ρ 0 s = PsiU B.lam1 (B.lam t) ρ s := WJ.psiJ_zero_eq ρ h1 hl s
  simp only [hX, zU]
  ring

end jets

/-- info: 'CWFlow.Hairclip.Step3.LemmaU.PUE.tSum_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms tSum_eq
/-- info: 'CWFlow.Hairclip.Step3.LemmaU.PUE.pair_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms pair_split

end CWFlow.Hairclip.Step3.LemmaU.PUE
