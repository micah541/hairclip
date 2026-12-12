import CWFlow.Hairclip.LemmaU.PUEnergyAlg

/-!
# Lemma U, unit M4b (part 4): **the energy identity `EnergyIdSpec` at `puTerms`** (`j = 0, 1, 2`)

Records `s1spec/writeup/lean_wp/TAKEOVER/LU_M4B/`. New file; nothing existing is edited. `LU:n` = `lemmaU_v44.tex`.

Step 0 of Prop. U (`LU:281–289`): for `t ∈ (τ₁, σ)` and `j < 3`,

  `𝔈_j′(t) = trans_j + qB_j + qI_j + qO_j + forc_j`   (the fields of `PU.puTerms P B ρ cθ`),

with `cθ` the constant of the slope equation (`SlopeOn B σ cθ`; R_PUT F-3). Proof: `EU_hasDerivAt` (moving weight and
moving upper limit), `pair_split` (the `vRHS` jets), `divForm_j_i` (`SAD1/DivAlg*`, `X = psiJ` the jets of `Ψ`,
`e = e^{−4s}`, break set `BkU` built at `λ(t)`, R_PUS N-6/LU_M1 F-a), and `czSum_congr` + `psiJ_eq_parts` +
`czSum_add3` (R_PUT F-2(a)) with the separate integrability of the three parts (`czSum_intervalIntegrable`, F-2(b)).

Main results:
* `EdPU` (the sum), `EU_hasDerivAt_EdPU` (`UReg.E_deriv` producer, `t ∈ (τ₁, σ)`);
* **`energyIdSpec_puTerms`**: `EnergyIdSpec B ρ τρ σ Sd (puTerms P B ρ cθ) j` for every `USide` whose `Ed` is the
  derivative of `𝔈_j` on `(τρ, σ)` (e.g. from `UReg.E_deriv`), `τ₁ ≤ τρ`, `j < 3`;
* `energyIdSpec_EdSide`: the same with `Sd.Ed = EdPU` (holds by definition);
* `EU_nonneg`: `UReg.E_nonneg`.
-/

open Set Real MeasureTheory intervalIntegral Filter Topology
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.Step3.LemmaU.PUE

open CWFlow.Hairclip CWFlow.Hairclip.Step3 CWFlow.Hairclip.Step3.LemmaU.PU
open CWFlow.Hairclip.Step3.SA.D1.Div

/-! ### One `T_{j,i}` / `CZ_{j,i}` at a time -/

/-- `T_{j,i}` selected by `(j, i)`. -/
def tOne (j i : ℕ) (e : ℝ) (X a z : ℕ → ℝ) : ℝ :=
  match j, i with
  | 0, 0 => T_0_0 e X a z
  | 0, 1 => T_0_1 e X a z
  | 0, _ => T_0_2 e X a z
  | 1, 0 => T_1_0 e X a z
  | 1, 1 => T_1_1 e X a z
  | 1, _ => T_1_2 e X a z
  | _, 0 => T_2_0 e X a z
  | _, 1 => T_2_1 e X a z
  | _, _ => T_2_2 e X a z

/-- `CZ_{j,i}` selected by `(j, i)`. -/
def czOne (j i : ℕ) (e : ℝ) (X a z : ℕ → ℝ) : ℝ :=
  match j, i with
  | 0, 0 => CZ_0_0 e X a z
  | 0, 1 => CZ_0_1 e X a z
  | 0, _ => CZ_0_2 e X a z
  | 1, 0 => CZ_1_0 e X a z
  | 1, 1 => CZ_1_1 e X a z
  | 1, _ => CZ_1_2 e X a z
  | _, 0 => CZ_2_0 e X a z
  | _, 1 => CZ_2_1 e X a z
  | _, _ => CZ_2_2 e X a z

theorem tOne_continuousOn {S : Set ℝ} (j i : ℕ) {e : ℝ → ℝ} {X a z : ℕ → ℝ → ℝ} (he : ContinuousOn e S)
    (hX : ContinuousOn (X 0) S) (ha : ∀ r, ContinuousOn (a r) S) (hz : ∀ k, ContinuousOn (z k) S) :
    ContinuousOn (fun s => tOne j i (e s) (fun m => X m s) (fun r => a r s) (fun k => z k s)) S := by
  have a0 := ha 0; have a1 := ha 1; have a2 := ha 2; have a3 := ha 3; have a4 := ha 4
  have z0 := hz 0; have z1 := hz 1; have z2 := hz 2; have z3 := hz 3; have z4 := hz 4; have z5 := hz 5
  have z6 := hz 6
  rcases j with _ | _ | j <;> rcases i with _ | _ | i <;>
    simp only [tOne, T_0_0, T_0_1, T_0_2, T_1_0, T_1_1, T_1_2, T_2_0, T_2_1, T_2_2] <;> fun_prop

theorem czOne_lin (j i : ℕ) (e : ℝ) (X a z : ℕ → ℝ) :
    czOne j i e X a z = X 0 * czOne j i e (ind 0) a z + X 1 * czOne j i e (ind 1) a z
      + X 2 * czOne j i e (ind 2) a z + X 3 * czOne j i e (ind 3) a z := by
  rcases j with _ | _ | j <;> rcases i with _ | _ | i <;>
    simp only [czOne, CZ_0_0, CZ_0_1, CZ_0_2, CZ_1_0, CZ_1_1, CZ_1_2, CZ_2_0, CZ_2_1, CZ_2_2, ind] <;>
    norm_num <;> ring

theorem czOne_coef_continuousOn {S : Set ℝ} (j i : ℕ) (c : ℕ → ℝ) {e : ℝ → ℝ} {a z : ℕ → ℝ → ℝ}
    (he : ContinuousOn e S) (ha : ∀ r, ContinuousOn (a r) S) (hz : ∀ k, ContinuousOn (z k) S) :
    ContinuousOn (fun s => czOne j i (e s) c (fun r => a r s) (fun k => z k s)) S := by
  have a0 := ha 0; have a1 := ha 1; have a2 := ha 2; have a3 := ha 3
  have z0 := hz 0; have z1 := hz 1; have z2 := hz 2; have z3 := hz 3; have z4 := hz 4
  rcases j with _ | _ | j <;> rcases i with _ | _ | i <;>
    simp only [czOne, CZ_0_0, CZ_0_1, CZ_0_2, CZ_1_0, CZ_1_1, CZ_1_2, CZ_2_0, CZ_2_1, CZ_2_2] <;> fun_prop

theorem czOne_intervalIntegrable {lo hi : ℝ} (hlh : lo ≤ hi) (j i : ℕ) {e : ℝ → ℝ} {X a z : ℕ → ℝ → ℝ}
    (he : ContinuousOn e (Icc lo hi)) (ha : ∀ r, ContinuousOn (a r) (Icc lo hi))
    (hz : ∀ k, ContinuousOn (z k) (Icc lo hi)) (hX : ∀ m ≤ 3, IntegrableOn (X m) (Icc lo hi)) :
    IntervalIntegrable (fun s => czOne j i (e s) (fun m => X m s) (fun r => a r s) (fun k => z k s))
      volume lo hi := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hlh]
  have hk : IsCompact (Icc lo hi) := isCompact_Icc
  have t : ∀ m ≤ 3, IntegrableOn (fun s => X m s * czOne j i (e s) (ind m) (fun r => a r s) (fun k => z k s))
      (Icc lo hi) := fun m hm =>
    (hX m hm).mul_continuousOn (czOne_coef_continuousOn j i (ind m) he ha hz) hk
  have e1 : (fun s => czOne j i (e s) (fun m => X m s) (fun r => a r s) (fun k => z k s)) =
      fun s => X 0 s * czOne j i (e s) (ind 0) (fun r => a r s) (fun k => z k s)
        + X 1 s * czOne j i (e s) (ind 1) (fun r => a r s) (fun k => z k s)
        + X 2 s * czOne j i (e s) (ind 2) (fun r => a r s) (fun k => z k s)
        + X 3 s * czOne j i (e s) (ind 3) (fun r => a r s) (fun k => z k s) :=
    funext fun s => czOne_lin j i (e s) (fun m => X m s) _ _
  rw [e1]
  exact (((t 0 (by norm_num)).add (t 1 (by norm_num))).add (t 2 (by norm_num))).add (t 3 (by norm_num))

/-! ### The divergence-form step, all three levels -/

/-- **`∫ Σ_i T_{j,i} = ∫ czSum_j`** for weight jets with break set `Bk` vanishing at both ends (`j < 3`). -/
theorem int_tSum_eq {j : ℕ} (hj : j < 3) {lo hi : ℝ} (hlh : lo ≤ hi) (Bk : Finset ℝ) {e : ℝ → ℝ}
    {X : ℕ → ℝ → ℝ} {a : ℕ → ℕ → ℝ → ℝ} {z : ℕ → ℝ → ℝ}
    (hed : ∀ s ∈ Ioo lo hi, HasDerivAt e (-4 * e s) s)
    (hXd : ∀ s ∈ Ioo lo hi, s ∉ Bk → ∀ m < 3, HasDerivAt (X m) (X (m + 1) s) s)
    (had : ∀ i r, ∀ s ∈ Ioo lo hi, HasDerivAt (a i r) (a i (r + 1) s) s)
    (hzd : ∀ k, ∀ s ∈ Ioo lo hi, HasDerivAt (z k) (z (k + 1) s) s)
    (he : ContinuousOn e (Icc lo hi)) (hX : ∀ m < 3, ContinuousOn (X m) (Icc lo hi))
    (ha : ∀ i r, ContinuousOn (a i r) (Icc lo hi)) (hz : ∀ k, ContinuousOn (z k) (Icc lo hi))
    (hXlo : ∀ m < 3, X m lo = 0) (hXhi : ∀ m < 3, X m hi = 0) (hX3 : IntegrableOn (X 3) (Icc lo hi)) :
    ∫ s in lo..hi, tSum j (e s) (fun m => X m s) (fun i r => a i r s) (fun k => z k s)
      = ∫ s in lo..hi, czSum j (e s) (fun m => X m s) (fun i r => a i r s) (fun k => z k s) := by
  have hXi : ∀ m ≤ 3, IntegrableOn (X m) (Icc lo hi) := fun m hm => by
    rcases Nat.lt_or_ge m 3 with h | h
    · exact (hX m h).integrableOn_Icc
    · rw [show m = 3 by omega]; exact hX3
  have T : ∀ i, IntervalIntegrable (fun s => tOne j i (e s) (fun m => X m s) (fun r => a i r s) (fun k => z k s))
      volume lo hi := fun i =>
    (tOne_continuousOn j i he (hX 0 (by norm_num)) (ha i) hz).intervalIntegrable_of_Icc hlh
  have C : ∀ i, IntervalIntegrable (fun s => czOne j i (e s) (fun m => X m s) (fun r => a i r s) (fun k => z k s))
      volume lo hi := fun i => czOne_intervalIntegrable hlh j i he (ha i) hz hXi
  have hd : ∀ i (M R K : ℕ), M ≤ 3 → ∀ s ∈ Ioo lo hi, s ∉ Bk → HasDerivAt e (-4 * e s) s ∧
      (∀ m < M, HasDerivAt (X m) (X (m + 1) s) s) ∧ (∀ r < R, HasDerivAt (a i r) (a i (r + 1) s) s) ∧
      (∀ k < K, HasDerivAt (z k) (z (k + 1) s) s) := fun i M R K hM s hs hB =>
    ⟨hed s hs, fun m hm => hXd s hs hB m (by omega), fun r _ => had i r s hs, fun k _ => hzd k s hs⟩
  have hcX : ∀ M, M ≤ 3 → ∀ m < M, ContinuousOn (X m) (Icc lo hi) := fun M hM m hm => hX m (by omega)
  have hlo : ∀ M, M ≤ 3 → ∀ m < M, X m lo = 0 := fun M hM m hm => hXlo m (by omega)
  have hhi : ∀ M, M ≤ 3 → ∀ m < M, X m hi = 0 := fun M hM m hm => hXhi m (by omega)
  have e1 : (fun s => tSum j (e s) (fun m => X m s) (fun i r => a i r s) (fun k => z k s)) =
      fun s => tOne j 0 (e s) (fun m => X m s) (fun r => a 0 r s) (fun k => z k s)
        + tOne j 1 (e s) (fun m => X m s) (fun r => a 1 r s) (fun k => z k s)
        + tOne j 2 (e s) (fun m => X m s) (fun r => a 2 r s) (fun k => z k s) := by
    funext s; rcases j with _ | _ | j <;> rfl
  have e2 : (fun s => czSum j (e s) (fun m => X m s) (fun i r => a i r s) (fun k => z k s)) =
      fun s => czOne j 0 (e s) (fun m => X m s) (fun r => a 0 r s) (fun k => z k s)
        + czOne j 1 (e s) (fun m => X m s) (fun r => a 1 r s) (fun k => z k s)
        + czOne j 2 (e s) (fun m => X m s) (fun r => a 2 r s) (fun k => z k s) := by
    funext s; rcases j with _ | _ | j <;> rfl
  have d : ∀ i, ∫ s in lo..hi, tOne j i (e s) (fun m => X m s) (fun r => a i r s) (fun k => z k s)
      = ∫ s in lo..hi, czOne j i (e s) (fun m => X m s) (fun r => a i r s) (fun k => z k s) := by
    intro i
    interval_cases j <;> rcases i with _ | _ | i
    · exact divForm_0_0 hlh Bk (hd 0 1 1 2 (by norm_num)) he (hcX 1 (by norm_num)) (fun r _ => ha 0 r)
        (fun k _ => hz k) (hlo 1 (by norm_num)) (hhi 1 (by norm_num)) (T 0) (C 0)
    · exact divForm_0_1 hlh Bk (hd 1 2 2 3 (by norm_num)) he (hcX 2 (by norm_num)) (fun r _ => ha 1 r)
        (fun k _ => hz k) (hlo 2 (by norm_num)) (hhi 2 (by norm_num)) (T 1) (C 1)
    · exact divForm_0_2 hlh Bk (hd (i + 2) 3 2 4 (by norm_num)) he (hcX 3 (by norm_num)) (fun r _ => ha (i + 2) r)
        (fun k _ => hz k) (hlo 3 (by norm_num)) (hhi 3 (by norm_num)) (T (i + 2)) (C (i + 2))
    · exact divForm_1_0 hlh Bk (hd 0 1 3 3 (by norm_num)) he (hcX 1 (by norm_num)) (fun r _ => ha 0 r)
        (fun k _ => hz k) (hlo 1 (by norm_num)) (hhi 1 (by norm_num)) (T 0) (C 0)
    · exact divForm_1_1 hlh Bk (hd 1 2 3 4 (by norm_num)) he (hcX 2 (by norm_num)) (fun r _ => ha 1 r)
        (fun k _ => hz k) (hlo 2 (by norm_num)) (hhi 2 (by norm_num)) (T 1) (C 1)
    · exact divForm_1_2 hlh Bk (hd (i + 2) 3 3 5 (by norm_num)) he (hcX 3 (by norm_num)) (fun r _ => ha (i + 2) r)
        (fun k _ => hz k) (hlo 3 (by norm_num)) (hhi 3 (by norm_num)) (T (i + 2)) (C (i + 2))
    · exact divForm_2_0 hlh Bk (hd 0 2 4 4 (by norm_num)) he (hcX 2 (by norm_num)) (fun r _ => ha 0 r)
        (fun k _ => hz k) (hlo 2 (by norm_num)) (hhi 2 (by norm_num)) (T 0) (C 0)
    · exact divForm_2_1 hlh Bk (hd 1 2 4 5 (by norm_num)) he (hcX 2 (by norm_num)) (fun r _ => ha 1 r)
        (fun k _ => hz k) (hlo 2 (by norm_num)) (hhi 2 (by norm_num)) (T 1) (C 1)
    · exact divForm_2_2 hlh Bk (hd (i + 2) 3 4 6 (by norm_num)) he (hcX 3 (by norm_num)) (fun r _ => ha (i + 2) r)
        (fun k _ => hz k) (hlo 3 (by norm_num)) (hhi 3 (by norm_num)) (T (i + 2)) (C (i + 2))
  rw [e1, e2, intervalIntegral.integral_add ((T 0).add (T 1)) (T 2), intervalIntegral.integral_add (T 0) (T 1),
    intervalIntegral.integral_add ((C 0).add (C 1)) (C 2), intervalIntegral.integral_add (C 0) (C 1), d 0, d 1, d 2]

/-! ### Integrability of the three weight parts -/

section parts

variable {B : BSData} {ρ t : ℝ}

theorem etaSq_isJ3 : WJ.IsJ3 WJ.etaSqJ {Real.log 28, Real.log 56} := WJ.isJ3_etaJ.mul WJ.isJ3_etaJ

theorem chiSq_isJ3 (v : ℝ) : WJ.IsJ3 (WJ.chiSqJ v) {Real.log 253 + v, Real.log 253 + v + ell1} :=
  (WJ.isJ3_chiJ v).mul (WJ.isJ3_chiJ v)

theorem isJ3_integrableOn {J : ℕ → ℝ → ℝ} {Bk : Finset ℝ} (h : WJ.IsJ3 J Bk) {l : ℕ} (hl : l ≤ 3) (lo hi : ℝ) :
    IntegrableOn (J l) (Icc lo hi) := by
  rcases Nat.lt_or_ge l 3 with h' | h'
  · exact (h.cont l h').integrableOn_Icc
  · rw [show l = 3 by omega]; exact h.i3 lo hi

theorem continuous_thJ (sρ : ℝ) (m : ℕ) : Continuous (WJ.thJ sρ m) :=
  (WJ.contDiff_ThPhi sρ).continuous_iteratedDeriv m (by exact_mod_cast le_top)

theorem XBase_integrableOn (m : ℕ) (lo hi : ℝ) : IntegrableOn (XBase B ρ t m) (Icc lo hi) := by
  have h1 := etaSq_isJ3.c0
  have h2 := (chiSq_isJ3 (vSh B t)).c0
  have h3 := continuous_thJ (sRho B ρ t) m
  exact (by unfold XBase; fun_prop : Continuous (XBase B ρ t m)).integrableOn_Icc

theorem remJ_integrableOn {J : ℕ → ℝ → ℝ} {Bk : Finset ℝ} (h : WJ.IsJ3 J Bk) (sρ : ℝ) {m : ℕ} (hm : m ≤ 3)
    (lo hi : ℝ) :
    IntegrableOn (fun s => ∑ l ∈ Finset.Icc 1 m, (m.choose l : ℝ) * J l s * WJ.thJ sρ (m - l) s) (Icc lo hi) := by
  refine integrable_finsetSum _ fun l hl => ?_
  have hl3 : l ≤ 3 := (Finset.mem_Icc.1 hl).2.trans hm
  exact IntegrableOn.mul_continuousOn ((isJ3_integrableOn h hl3 lo hi).const_mul _)
    (continuous_thJ sρ (m - l)).continuousOn isCompact_Icc

theorem XIn_integrableOn {m : ℕ} (hm : m ≤ 3) (lo hi : ℝ) : IntegrableOn (XIn B ρ t m) (Icc lo hi) := by
  have := IntegrableOn.continuousOn_mul (chiSq_isJ3 (vSh B t)).c0.continuousOn
    (remJ_integrableOn etaSq_isJ3 (sRho B ρ t) hm lo hi) isCompact_Icc
  exact this

theorem XOut_integrableOn {m : ℕ} (hm : m ≤ 3) (lo hi : ℝ) : IntegrableOn (XOut B ρ t m) (Icc lo hi) := by
  have := IntegrableOn.continuousOn_mul etaSq_isJ3.c0.continuousOn
    (remJ_integrableOn (chiSq_isJ3 (vSh B t)) (sRho B ρ t) hm lo hi) isCompact_Icc
  exact this

end parts

/-! ### The assembled identity -/

section assembly

variable {B : BSData} {σ ρ : ℝ}

/-- **`𝔈′_j = trans + qB + qI + qO + forc`** (the right-hand side of `EnergyIdSpec`). -/
def EdPU (P : PUConsts) (B : BSData) (ρ cθ : ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  (puTerms P B ρ cθ).trans j t + (puTerms P B ρ cθ).qB j t + (puTerms P B ρ cθ).qI j t
    + (puTerms P B ρ cθ).qO j t + (puTerms P B ρ cθ).forc j t

theorem continuous_PG {t : ℝ} (h1 : 0 < B.lam1) (ρ : ℝ) : Continuous fun s => PG B ρ t s := by
  have hd := continuous_deriv_Gchw (B := B) h1 ρ
  have he := continuous_etaU_exp
  have hD := WJ.contDiff_DU.continuous
  have hp := WJ.contDiff_phiU.continuous
  unfold PG
  exact ((he.pow 2).mul (hd.comp (continuous_id.add continuous_const))).mul hD |>.mul hp

/-- **Step 0: the energy identity** (`HasDerivAt` form, every `t ∈ (τ₁, σ)`, `j < 3`). -/
theorem EU_hasDerivAt_EdPU (hpos : lamPos_input B σ) (hF : frame_input B σ) (hsm : smooth_input B σ)
    (hab : modAB_input B σ) {cθ : ℝ} (hsl : SlopeOn B σ cθ) (hρ : 0 < ρ) (P : PUConsts) {j : ℕ} (hj : j < 3)
    {t0 : ℝ} (ht0 : t0 ∈ Ioo B.τ₁ σ) :
    HasDerivAt (EU B ρ j) (EdPU P B ρ cθ j t0) t0 := by
  have ht0I : t0 ∈ Icc B.τ₁ σ := Ioo_subset_Icc_self ht0
  have h1 := lam1_pos hpos ht0I
  have hl := hpos t0 ht0I
  have hle := lam_le_lam1 hF hpos hab ht0I
  set lo := Real.log 28
  set T := supTop B t0
  have hlT : lo ≤ T := log28_le_supTop hpos hF hab ht0I
  have hsub : Icc lo T ⊆ IU B t0 := by
    intro s hs
    refine ⟨lt_of_lt_of_le (Real.log_lt_log (by norm_num) (by norm_num)) hs.1, ?_⟩
    rw [logYmax_eq h1 hl]; linarith [hs.2, dTop_pos]
  have hO : IsOpen (IU B t0) := isOpen_Ioo
  have hv := vsl_contDiffOn hpos hsm ht0I
  -- continuity facts on `[lo, T]`
  have cz : ∀ k, ContinuousOn (fun s => zU B k t0 s) (Icc lo T) := fun k =>
    (continuousOn_iteratedDeriv_open hO hv k).mono hsub
  have ca : ∀ i r, ContinuousOn (fun s => aJ B t0 i r s) (Icc lo T) := fun i r =>
    (continuousOn_iteratedDeriv_open hO (AU_contDiffOn' hpos hsm ht0I i) r).mono hsub
  have cP : ContinuousOn (fun s => PsiU B.lam1 (B.lam t0) ρ s) (Icc lo T) := (continuous_PsiU h1 hl).continuousOn
  have hdP : ∀ s, deriv (fun t' => PsiU B.lam1 (B.lam t') ρ s) t0 = -(1 / 4 - B.a t0) * PG B ρ t0 s :=
    fun s => (hasDerivAt_PsiU_G hρ h1 hl (hF t0 ht0I) (s := s)).deriv
  have cdP : ContinuousOn (fun s => deriv (fun t' => PsiU B.lam1 (B.lam t') ρ s) t0) (Icc lo T) := by
    simp only [hdP]; exact (continuous_const.mul (continuous_PG h1 ρ)).continuousOn
  have cC : ContinuousOn (fun s => iteratedDeriv j
      (fun s' => SA.D1.cOf (B.a t0) (B.b t0) cθ s' * sDer 1 (B.v t0) s') s) (Icc lo T) :=
    (continuousOn_iteratedDeriv_open hO ((contDiff_cOf _ _ _).contDiffOn.mul
      (sDer_contDiffOn hpos hsm ht0I 1)) j).mono hsub
  have cR : ContinuousOn (fun s => iteratedDeriv j (Rhat B cθ t0) s) (Icc lo T) :=
    (Rhat_jet_continuous h1 hl).continuousOn
  have ce : ContinuousOn epsU (Icc lo T) := contDiff_epsU.continuous.continuousOn
  -- the pieces
  set f1 := fun s => deriv (fun t' => PsiU B.lam1 (B.lam t') ρ s) t0 * zU B j t0 s ^ 2
  set f2 := fun s => 2 * (PsiU B.lam1 (B.lam t0) ρ s * zU B j t0 s *
      -iteratedDeriv j (fun s' => SA.D1.cOf (B.a t0) (B.b t0) cθ s' * sDer 1 (B.v t0) s') s)
  set f3 := fun s => tSum j (epsU s) (fun m => WJ.psiJ B.lam1 (B.lam t0) ρ m s) (fun i r => aJ B t0 i r s)
      (fun k => zU B k t0 s)
  set f4 := fun s => 2 * (PsiU B.lam1 (B.lam t0) ρ s * sDer j (B.v t0) s * iteratedDeriv j (Rhat B cθ t0) s)
  have i1 : IntervalIntegrable f1 volume lo T := (cdP.mul ((cz j).pow 2)).intervalIntegrable_of_Icc hlT
  have i2 : IntervalIntegrable f2 volume lo T :=
    (continuousOn_const.mul ((cP.mul (cz j)).mul cC.neg)).intervalIntegrable_of_Icc hlT
  obtain ⟨-, hXd, hXc, hXlo, hXhi, hX3, hX0⟩ := WJ.psiJ_divForm ρ h1 hl hle
  have cX0 : ContinuousOn (WJ.psiJ B.lam1 (B.lam t0) ρ 0) (Icc lo T) := hXc 0 (by norm_num)
  have i3 : IntervalIntegrable f3 volume lo T := by
    have e : f3 = fun s => tOne j 0 (epsU s) (fun m => WJ.psiJ B.lam1 (B.lam t0) ρ m s)
          (fun r => aJ B t0 0 r s) (fun k => zU B k t0 s)
        + tOne j 1 (epsU s) (fun m => WJ.psiJ B.lam1 (B.lam t0) ρ m s) (fun r => aJ B t0 1 r s)
          (fun k => zU B k t0 s)
        + tOne j 2 (epsU s) (fun m => WJ.psiJ B.lam1 (B.lam t0) ρ m s) (fun r => aJ B t0 2 r s)
          (fun k => zU B k t0 s) := by
      funext s; rcases j with _ | _ | j <;> rfl
    rw [e]
    exact (((tOne_continuousOn j 0 ce cX0 (ca 0) cz).add (tOne_continuousOn j 1 ce cX0 (ca 1) cz)).add
      (tOne_continuousOn j 2 ce cX0 (ca 2) cz)).intervalIntegrable_of_Icc hlT
  have i4 : IntervalIntegrable f4 volume lo T :=
    (continuousOn_const.mul ((cP.mul (cz j)).mul cR)).intervalIntegrable_of_Icc hlT
  -- the derivative from the moving-limit Leibniz rule, split pointwise
  have hD := EU_hasDerivAt hpos hF hsm hab hsl hρ j ht0
  have hsplit : (∫ s in lo..T, (deriv (fun t' => PsiU B.lam1 (B.lam t') ρ s) t0 * zU B j t0 s ^ 2
      + PsiU B.lam1 (B.lam t0) ρ s * (2 * zU B j t0 s * iteratedDeriv j (vRHS B cθ t0) s)))
      = ∫ s in lo..T, (f1 s + f2 s + f3 s + f4 s) := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le hlT] at hs
    simp only [f1, f2, f3, f4]
    rw [pair_split hpos hsm ht0I cθ ρ hj (hsub hs)]
    ring
  rw [hsplit, intervalIntegral.integral_add ((i1.add i2).add i3) i4, intervalIntegral.integral_add (i1.add i2) i3,
    intervalIntegral.integral_add i1 i2] at hD
  refine hD.congr_deriv ?_
  -- the divergence form and the split of `psiJ`
  have hdiv : ∫ s in lo..T, f3 s = ∫ s in lo..T, czSum j (epsU s) (fun m => WJ.psiJ B.lam1 (B.lam t0) ρ m s)
      (fun i r => aJ B t0 i r s) (fun k => zU B k t0 s) :=
    int_tSum_eq hj hlT (WJ.BkU B.lam1 (B.lam t0)) (fun s _ => hasDerivAt_epsU s) hXd
      (fun i r s hs => hasDerivAt_iteratedDeriv_open hO (AU_contDiffOn' hpos hsm ht0I i) r (hsub (Ioo_subset_Icc_self hs)))
      (fun k s hs => hasDerivAt_iteratedDeriv_open hO hv k (hsub (Ioo_subset_Icc_self hs)))
      ce hXc ca cz hXlo hXhi hX3
  have hparts : ∫ s in lo..T, czSum j (epsU s) (fun m => WJ.psiJ B.lam1 (B.lam t0) ρ m s)
      (fun i r => aJ B t0 i r s) (fun k => zU B k t0 s) =
      (puTerms P B ρ cθ).qB j t0 + (puTerms P B ρ cθ).qI j t0 + (puTerms P B ρ cθ).qO j t0 := by
    have hXi : ∀ (X : ℕ → ℝ → ℝ), (∀ m ≤ 3, IntegrableOn (X m) (Icc lo T)) →
        IntervalIntegrable (fun s => czSum j (epsU s) (fun m => X m s) (fun i r => aJ B t0 i r s)
          (fun k => zU B k t0 s)) volume lo T :=
      fun X hX => czSum_intervalIntegrable hlT j ce ca cz hX
    have jB := hXi (XBase B ρ t0) fun m _ => XBase_integrableOn m lo T
    have jI := hXi (XIn B ρ t0) fun m hm => XIn_integrableOn hm lo T
    have jO := hXi (XOut B ρ t0) fun m hm => XOut_integrableOn hm lo T
    have e : (fun s => czSum j (epsU s) (fun m => WJ.psiJ B.lam1 (B.lam t0) ρ m s) (fun i r => aJ B t0 i r s)
        (fun k => zU B k t0 s)) = fun s =>
          czSum j (epsU s) (fun m => XBase B ρ t0 m s) (fun i r => aJ B t0 i r s) (fun k => zU B k t0 s)
          + czSum j (epsU s) (fun m => XIn B ρ t0 m s) (fun i r => aJ B t0 i r s) (fun k => zU B k t0 s)
          + czSum j (epsU s) (fun m => XOut B ρ t0 m s) (fun i r => aJ B t0 i r s) (fun k => zU B k t0 s) := by
      funext s
      rw [czSum_congr j (epsU s) (fun m hm => psiJ_eq_parts h1 hl hle hm s), czSum_add3]
    rw [e, intervalIntegral.integral_add (jB.add jI) jO, intervalIntegral.integral_add jB jI]
    rfl
  rw [hdiv, hparts]
  simp only [EdPU, puTerms, transPU, forcPU, f1, f2, f4]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  ring

/-- **`EnergyIdSpec` at `puTerms`** (`j < 3`): for every `USide` whose `Ed` is the derivative of `𝔈_j` on `(τρ, σ)`
(the `UReg.E_deriv` field), `τ₁ ≤ τρ`, `cθ` the slope-equation constant. -/
theorem energyIdSpec_puTerms (hpos : lamPos_input B σ) (hF : frame_input B σ) (hsm : smooth_input B σ)
    (hab : modAB_input B σ) {cθ : ℝ} (hsl : SlopeOn B σ cθ) (hρ : 0 < ρ) (P : PUConsts) {τρ : ℝ}
    (hτρ : B.τ₁ ≤ τρ) {Sd : USide} {j : ℕ} (hj : j < 3)
    (hEd : ∀ t ∈ Ioo τρ σ, HasDerivAt (EU B ρ j) (Sd.Ed j t) t) :
    EnergyIdSpec B ρ τρ σ Sd (puTerms P B ρ cθ) j := by
  intro t ht
  have ht' : t ∈ Ioo B.τ₁ σ := ⟨lt_of_le_of_lt hτρ ht.1, ht.2⟩
  exact (hEd t ht).unique (EU_hasDerivAt_EdPU hpos hF hsm hab hsl hρ P hj ht')

/-- The same from a `UReg` record. -/
theorem energyIdSpec_of_UReg (hpos : lamPos_input B σ) (hF : frame_input B σ) (hsm : smooth_input B σ)
    (hab : modAB_input B σ) {cθ : ℝ} (hsl : SlopeOn B σ cθ) (hρ : 0 < ρ) (P : PUConsts) {τρ : ℝ}
    (hτρ : B.τ₁ ≤ τρ) {Sd : USide} (hR : UReg B ρ τρ σ Sd) {j : ℕ} (hj : j < 3) :
    EnergyIdSpec B ρ τρ σ Sd (puTerms P B ρ cθ) j :=
  energyIdSpec_puTerms hpos hF hsm hab hsl hρ P hτρ hj (hR.E_deriv j hj)

/-- The side record with `Ed = EdPU` (for building `UReg`). -/
def edSide (P : PUConsts) (B : BSData) (ρ cθ : ℝ) (o phi : ℕ → ℝ → ℝ) : USide where
  Ed := EdPU P B ρ cθ
  o := o
  phi := phi

/-- With `Ed = EdPU`, `EnergyIdSpec` holds by definition, and `UReg.E_deriv` holds on `(τρ, σ)`. -/
theorem energyIdSpec_EdSide (P : PUConsts) (ρ cθ : ℝ) (o phi : ℕ → ℝ → ℝ) (τρ : ℝ) (j : ℕ) :
    EnergyIdSpec B ρ τρ σ (edSide P B ρ cθ o phi) (puTerms P B ρ cθ) j := fun _ _ => rfl

theorem E_deriv_EdSide (hpos : lamPos_input B σ) (hF : frame_input B σ) (hsm : smooth_input B σ)
    (hab : modAB_input B σ) {cθ : ℝ} (hsl : SlopeOn B σ cθ) (hρ : 0 < ρ) (P : PUConsts) {τρ : ℝ}
    (hτρ : B.τ₁ ≤ τρ) (o phi : ℕ → ℝ → ℝ) :
    ∀ j < 3, ∀ t ∈ Ioo τρ σ, HasDerivAt (EU B ρ j) ((edSide P B ρ cθ o phi).Ed j t) t :=
  fun _ hj _ ht => EU_hasDerivAt_EdPU hpos hF hsm hab hsl hρ P hj ⟨lt_of_le_of_lt hτρ ht.1, ht.2⟩

/-- `UReg.E_nonneg`. -/
theorem EU_nonneg (hpos : lamPos_input B σ) (hF : frame_input B σ) (hab : modAB_input B σ) {τρ : ℝ}
    (hτρ : B.τ₁ ≤ τρ) : ∀ j < 3, ∀ t ∈ Icc τρ σ, 0 ≤ EU B ρ j t := by
  intro j _ t ht
  have htI : t ∈ Icc B.τ₁ σ := ⟨hτρ.trans ht.1, ht.2⟩
  exact intervalIntegral.integral_nonneg (log28_le_supTop hpos hF hab htI)
    fun s _ => mul_nonneg (PsiU_nonneg _ _ _ _) (sq_nonneg _)

end assembly

/-- info: 'CWFlow.Hairclip.Step3.LemmaU.PUE.int_tSum_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms int_tSum_eq
/-- info: 'CWFlow.Hairclip.Step3.LemmaU.PUE.EU_hasDerivAt_EdPU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms EU_hasDerivAt_EdPU
/-- info: 'CWFlow.Hairclip.Step3.LemmaU.PUE.energyIdSpec_puTerms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms energyIdSpec_puTerms
/-- info: 'CWFlow.Hairclip.Step3.LemmaU.PUE.energyIdSpec_of_UReg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms energyIdSpec_of_UReg
/-- info: 'CWFlow.Hairclip.Step3.LemmaU.PUE.E_deriv_EdSide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms E_deriv_EdSide
/-- info: 'CWFlow.Hairclip.Step3.LemmaU.PUE.EU_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms EU_nonneg

set_option pp.parens true in
#print EdPU
#check @EU_hasDerivAt_EdPU
#check @energyIdSpec_puTerms
#check @energyIdSpec_of_UReg

end CWFlow.Hairclip.Step3.LemmaU.PUE
