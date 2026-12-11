import CWFlow.Hairclip.Zone3V2.ConeLocal
import CWFlow.Hairclip.Zone3V2.Z4Reg

/-!
# Z6 (B4 open), part 1: the jets of a graph function in the curve parametrisation

Unit Z6P (`TAKEOVER/Z6P`). For a graph arc of a curve diffusion flow over a cylinder `C` (axis `e`, unit `L`), at a
point `(τ, x)` of the closed cylinder with parameter `u ∈ J(t)`, `t = t_a + L⁴τ`, and `a_k = ∂_u^k γ(t, u) ē`:

* `h_x = Im a₁ / Re a₁`;
* `h_xx = L (Im a₂ Re a₁ − Im a₁ Re a₂) / Re a₁³`;
* `h_xxx = L² ((Im a₃ Re a₁ − Im a₁ Re a₃) Re a₁ − 3 (Im a₂ Re a₁ − Im a₁ Re a₂) Re a₂) / Re a₁⁵`

(`dx_graphFn_eq`). The derivatives are the within-derivatives `LemmaO.dx` on `[−X, X]` (one-sided at the ends;
the local inverse of `Gauge.std_local` gives a `C^∞` extension at every closed point).
-/

open Set Real Filter Topology
open scoped ComplexConjugate ContDiff

noncomputable section

namespace CWFlow.Hairclip.Zone3V2.Z6

open CWFlow.Curve CWFlow.Hairclip CWFlow.Hairclip.Chart
open CWFlow.Hairclip.Gauge (Cyl GraphArc graphFn stdCurve stdGraph stdInv locGraph)
open CWFlow.Hairclip.LemmaO (dx)

/-! ### Formulas for one complex curve -/

/-- `J₁ = Im c′ / Re c′`. -/
def J1 (c : ℝ → ℂ) (u : ℝ) : ℝ := (deriv c u).im / (deriv c u).re

/-- `J₂ = (Im c″ Re c′ − Im c′ Re c″) / Re c′³`. -/
def J2 (c : ℝ → ℂ) (u : ℝ) : ℝ :=
  ((deriv (deriv c) u).im * (deriv c u).re - (deriv c u).im * (deriv (deriv c) u).re) / (deriv c u).re ^ 3

/-- `J₃ = ((Im c‴ Re c′ − Im c′ Re c‴) Re c′ − 3 (Im c″ Re c′ − Im c′ Re c″) Re c″) / Re c′⁵`. -/
def J3 (c : ℝ → ℂ) (u : ℝ) : ℝ :=
  (((deriv (deriv (deriv c)) u).im * (deriv c u).re - (deriv c u).im * (deriv (deriv (deriv c)) u).re) *
      (deriv c u).re -
    3 * ((deriv (deriv c) u).im * (deriv c u).re - (deriv c u).im * (deriv (deriv c) u).re) *
      (deriv (deriv c) u).re) / (deriv c u).re ^ 5

theorem hasDerivAt_re' {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (h : HasDerivAt f f' x) :
    HasDerivAt (fun y => (f y).re) f'.re x := Gauge.hasDerivAt_re h

theorem hasDerivAt_im' {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (h : HasDerivAt f f' x) :
    HasDerivAt (fun y => (f y).im) f'.im x := Gauge.hasDerivAt_im h

section jets

variable {c : ℝ → ℂ} (hc : ContDiff ℝ ∞ c)
include hc

theorem cd1 : ContDiff ℝ ∞ (deriv c) := (contDiff_infty_iff_deriv.mp hc).2
theorem cd2 : ContDiff ℝ ∞ (deriv (deriv c)) := (contDiff_infty_iff_deriv.mp (cd1 hc)).2
theorem cd3 : ContDiff ℝ ∞ (deriv (deriv (deriv c))) := (contDiff_infty_iff_deriv.mp (cd2 hc)).2

theorem hd0 (u : ℝ) : HasDerivAt c (deriv c u) u :=
  ((hc.differentiable (by simp)) u).hasDerivAt
theorem hd1 (u : ℝ) : HasDerivAt (deriv c) (deriv (deriv c) u) u :=
  (((cd1 hc).differentiable (by simp)) u).hasDerivAt
theorem hd2 (u : ℝ) : HasDerivAt (deriv (deriv c)) (deriv (deriv (deriv c)) u) u :=
  (((cd2 hc).differentiable (by simp)) u).hasDerivAt

/-- `J₁′ = J₂ · Re c′`. -/
theorem hasDerivAt_J1 {u : ℝ} (hu : 0 < (deriv c u).re) :
    HasDerivAt (J1 c) (J2 c u * (deriv c u).re) u := by
  have h1 := hasDerivAt_im' (hd1 hc u)
  have h2 := hasDerivAt_re' (hd1 hc u)
  refine (h1.div h2 hu.ne').congr_deriv ?_
  unfold J2
  field_simp

/-- `J₂′ = J₃ · Re c′`. -/
theorem hasDerivAt_J2 {u : ℝ} (hu : 0 < (deriv c u).re) :
    HasDerivAt (J2 c) (J3 c u * (deriv c u).re) u := by
  have a1 := hasDerivAt_im' (hd1 hc u)
  have a2 := hasDerivAt_re' (hd1 hc u)
  have b1 := hasDerivAt_im' (hd2 hc u)
  have b2 := hasDerivAt_re' (hd2 hc u)
  have hN := (b1.mul a2).sub (a1.mul b2)
  have hD := a2.pow 3
  refine (hN.div hD (pow_ne_zero 3 hu.ne')).congr_deriv ?_
  simp only [Pi.pow_apply, Pi.sub_apply, Pi.mul_apply, Nat.cast_ofNat, show (3 : ℕ) - 1 = 2 from rfl]
  unfold J3
  field_simp
  ring

/-- **The jets of `y ↦ Im c(ψ(y))`** where `ψ` inverts `Re c` on an open set with `Re c′(ψ) > 0`. -/
theorem jets_comp {ψ : ℝ → ℝ} {O : Set ℝ} (hO : IsOpen O) (hψ : ContDiffOn ℝ 5 ψ O)
    (hre : ∀ y ∈ O, (c (ψ y)).re = y) (hpos : ∀ y ∈ O, 0 < (deriv c (ψ y)).re) {y : ℝ} (hy : y ∈ O) :
    iteratedDeriv 1 (fun z => (c (ψ z)).im) y = J1 c (ψ y) ∧
      iteratedDeriv 2 (fun z => (c (ψ z)).im) y = J2 c (ψ y) ∧
      iteratedDeriv 3 (fun z => (c (ψ z)).im) y = J3 c (ψ y) := by
  have hψd : ∀ z ∈ O, DifferentiableAt ℝ ψ z := fun z hz =>
    (hψ.differentiableOn (by norm_num) z hz).differentiableAt (hO.mem_nhds hz)
  have hcψ : ∀ z ∈ O, HasDerivAt (fun w => c (ψ w)) (deriv ψ z • deriv c (ψ z)) z := fun z hz =>
    (hd0 hc (ψ z)).scomp z (hψd z hz).hasDerivAt
  have hψ' : ∀ z ∈ O, HasDerivAt ψ (1 / (deriv c (ψ z)).re) z := by
    intro z hz
    have h1 := hasDerivAt_re' (hcψ z hz)
    have hev : (fun w => (c (ψ w)).re) =ᶠ[𝓝 z] fun w => w :=
      Filter.eventually_of_mem (hO.mem_nhds hz) fun w hw => hre w hw
    have h2 := h1.congr_of_eventuallyEq hev.symm
    have e : deriv ψ z * (deriv c (ψ z)).re = 1 := by
      have := h2.unique (hasDerivAt_id' z)
      simpa [Complex.smul_re] using this
    have hp := hpos z hz
    have : deriv ψ z = 1 / (deriv c (ψ z)).re := by
      rw [eq_div_iff hp.ne']; linear_combination e
    rw [← this]
    exact (hψd z hz).hasDerivAt
  -- first derivative
  have hk1 : ∀ z ∈ O, HasDerivAt (fun w => (c (ψ w)).im) (J1 c (ψ z)) z := by
    intro z hz
    refine (hasDerivAt_im' ((hd0 hc (ψ z)).scomp z (hψ' z hz))).congr_deriv ?_
    simp only [Complex.smul_im, smul_eq_mul, Complex.real_smul, Complex.im_ofReal_mul, J1]
    field_simp
  have e1 : deriv (fun w => (c (ψ w)).im) =ᶠ[𝓝 y] fun w => J1 c (ψ w) :=
    Filter.eventually_of_mem (hO.mem_nhds hy) fun z hz => (hk1 z hz).deriv
  -- second derivative
  have hk2 : ∀ z ∈ O, HasDerivAt (fun w => J1 c (ψ w)) (J2 c (ψ z)) z := by
    intro z hz
    refine ((hasDerivAt_J1 hc (hpos z hz)).comp z (hψ' z hz)).congr_deriv ?_
    have := (hpos z hz).ne'
    field_simp
  have e2 : deriv (deriv (fun w => (c (ψ w)).im)) =ᶠ[𝓝 y] fun w => J2 c (ψ w) := by
    filter_upwards [e1.eventuallyEq_nhds, hO.mem_nhds hy] with z hz hzO
    rw [hz.deriv_eq]
    exact (hk2 z hzO).deriv
  -- third derivative
  have hk3 : HasDerivAt (fun w => J2 c (ψ w)) (J3 c (ψ y)) y := by
    refine ((hasDerivAt_J2 hc (hpos y hy)).comp y (hψ' y hy)).congr_deriv ?_
    have := (hpos y hy).ne'
    field_simp
  refine ⟨?_, ?_, ?_⟩
  · rw [iteratedDeriv_one]; exact (hk1 y hy).deriv
  · rw [Z4.iD_two']; exact e2.self_of_nhds
  · rw [Z4.iD_three', e2.deriv_eq]; exact hk3.deriv

end jets

/-! ### The physical jets -/

/-- `∂_u γ`, `∂_u² γ`, `∂_u³ γ`. -/
def A1 (γ : ℝ × ℝ → ℂ) : ℝ × ℝ → ℂ := pθ γ
/-- See `A1`. -/
def A2 (γ : ℝ × ℝ → ℂ) : ℝ × ℝ → ℂ := pθ (pθ γ)
/-- See `A1`. -/
def A3 (γ : ℝ × ℝ → ℂ) : ℝ × ℝ → ℂ := pθ (pθ (pθ γ))

/-- `h_x` from `a_k = A_k ē`. -/
def F1 (γ : ℝ × ℝ → ℂ) (e : ℂ) (q : ℝ × ℝ) : ℝ := (A1 γ q * conj e).im / (A1 γ q * conj e).re

/-- `h_xx` from `a_k = A_k ē` (unit `L`). -/
def F2 (γ : ℝ × ℝ → ℂ) (e : ℂ) (L : ℝ) (q : ℝ × ℝ) : ℝ :=
  L * ((A2 γ q * conj e).im * (A1 γ q * conj e).re - (A1 γ q * conj e).im * (A2 γ q * conj e).re) /
    (A1 γ q * conj e).re ^ 3

/-- `h_xxx` from `a_k = A_k ē` (unit `L`). -/
def F3 (γ : ℝ × ℝ → ℂ) (e : ℂ) (L : ℝ) (q : ℝ × ℝ) : ℝ :=
  L ^ 2 * (((A3 γ q * conj e).im * (A1 γ q * conj e).re - (A1 γ q * conj e).im * (A3 γ q * conj e).re) *
      (A1 γ q * conj e).re -
    3 * ((A2 γ q * conj e).im * (A1 γ q * conj e).re - (A1 γ q * conj e).im * (A2 γ q * conj e).re) *
      (A2 γ q * conj e).re) / (A1 γ q * conj e).re ^ 5

/-- The `k`-th graph jet. -/
def Fk (γ : ℝ × ℝ → ℂ) (e : ℂ) (L : ℝ) : ℕ → ℝ × ℝ → ℝ
  | 1 => F1 γ e
  | 2 => F2 γ e L
  | 3 => F3 γ e L
  | _ => fun _ => 0

section phys

variable {I : Set ℝ} {γ : ℝ × ℝ → ℂ}

theorem slice_A1 (hγ : IsCDF I γ) {t : ℝ} (ht : t ∈ I) :
    ContDiff ℝ ∞ (fun u => A1 γ (t, u)) :=
  contDiff_slice (contDiffOn_G1 hγ.isOpen hγ.smooth) ht

theorem slice_A2 (hγ : IsCDF I γ) {t : ℝ} (ht : t ∈ I) :
    ContDiff ℝ ∞ (fun u => A2 γ (t, u)) :=
  contDiff_slice (contDiffOn_pθ (isOpen_U hγ.isOpen) (contDiffOn_G1 hγ.isOpen hγ.smooth)) ht

/-- The slice `c = γ̂(τ, ·)` in cylinder units and its derivatives. -/
theorem std_derivs (hγ : IsCDF I γ) (C : Cyl) {ta τ : ℝ} (ht : ta + C.L ^ 4 * τ ∈ I) :
    deriv (fun u => stdCurve γ C ta (τ, u)) =
        (fun u => A1 γ (ta + C.L ^ 4 * τ, u) * (conj C.e / (C.L : ℂ))) ∧
      deriv (deriv (fun u => stdCurve γ C ta (τ, u))) =
        (fun u => A2 γ (ta + C.L ^ 4 * τ, u) * (conj C.e / (C.L : ℂ))) ∧
      deriv (deriv (deriv (fun u => stdCurve γ C ta (τ, u)))) =
        (fun u => A3 γ (ta + C.L ^ 4 * τ, u) * (conj C.e / (C.L : ℂ))) := by
  have e1 : deriv (fun u => stdCurve γ C ta (τ, u)) =
      (fun u => A1 γ (ta + C.L ^ 4 * τ, u) * (conj C.e / (C.L : ℂ))) := by
    funext u; exact Gauge.pθ_stdCurve hγ ht u
  have e2 : deriv (deriv (fun u => stdCurve γ C ta (τ, u))) =
      (fun u => A2 γ (ta + C.L ^ 4 * τ, u) * (conj C.e / (C.L : ℂ))) := by
    rw [e1]; funext u
    exact deriv_mul_const (((slice_A1 hγ ht).differentiable (by simp)) u) _
  refine ⟨e1, e2, ?_⟩
  rw [e2]; funext u
  exact deriv_mul_const (((slice_A2 hγ ht).differentiable (by simp)) u) _

theorem re_mulw (A e : ℂ) {L : ℝ} : (A * (conj e / (L : ℂ))).re = (A * conj e).re / L := by
  rw [← mul_div_assoc, Complex.div_ofReal_re]

theorem im_mulw (A e : ℂ) {L : ℝ} : (A * (conj e / (L : ℂ))).im = (A * conj e).im / L := by
  rw [← mul_div_assoc, Complex.div_ofReal_im]

/-- **The graph jets in the curve parametrisation** (all closed points of the cylinder). -/
theorem dx_graphFn_eq (hγ : IsCDF I γ) {C : Cyl} {ta tb : ℝ} {um up : ℝ → ℝ} (hsub : Icc ta tb ⊆ I)
    (hab : ta < tb) (hJ : GraphArc γ C ta tb um up) {τ x : ℝ} (hτ : τ ∈ Icc 0 ((tb - ta) / C.L ^ 4))
    (hx : x ∈ Icc (-C.X) C.X) :
    0 < (A1 γ (ta + C.L ^ 4 * τ, Gauge.stdParam γ C ta um up (τ, x)) * conj C.e).re ∧
    ∀ k : ℕ, 1 ≤ k → k ≤ 3 →
      dx C.X (graphFn γ C ta um up) k τ x =
        Fk γ C.e C.L k (ta + C.L ^ 4 * τ, Gauge.stdParam γ C ta um up (τ, x)) := by
  set γ' := stdCurve γ C ta with hγ'
  set I' := {τ : ℝ | ta + C.L ^ 4 * τ ∈ I} with hI'
  set t₁ := (tb - ta) / C.L ^ 4 with ht₁def
  have hγ'c : IsCDF I' γ' := Gauge.isCDF_stdCurve C ta hγ
  have hsub' : Icc 0 t₁ ⊆ I' := Gauge.time_sub C hsub
  have ht₁ : 0 < t₁ := div_pos (by linarith) (pow_pos C.L_pos 4)
  have hX : 0 < C.X := C.X_pos
  have hM := Gauge.monoArc_std C hJ
  set um' := Gauge.stdEnd C ta um
  set up' := Gauge.stdEnd C ta up
  set F : ℝ × ℝ → ℝ := fun q => (γ' q).re with hFdef
  set R := Icc 0 t₁ ×ˢ Icc (-C.X) C.X with hR
  have hV : IsOpen (I' ×ˢ (univ : Set ℝ)) := isOpen_U hγ'c.isOpen
  have hFV : ContDiffOn ℝ ∞ F (I' ×ˢ univ) := Complex.reCLM.contDiff.comp_contDiffOn hγ'c.smooth
  set U := {q | q ∈ I' ×ˢ (univ : Set ℝ) ∧ 0 < pθ F q} with hUdef
  have hU : IsOpen U := isOpen_posSet hV hFV
  have hFU : ContDiffOn ℝ ∞ F U := hFV.mono fun q hq => hq.1
  have hposU : ∀ q ∈ U, 0 < pθ F q := fun q hq => hq.2
  have hJU : ∀ t ∈ Icc 0 t₁, ∀ u ∈ Icc (um' t) (up' t), (t, u) ∈ U := fun t ht u hu =>
    ⟨⟨hsub' ht, trivial⟩, hM.pos t ht u hu⟩
  obtain ⟨Ψ, hΨ, hev, heq⟩ := invCoord_local hU hFU hposU hM hJU (p := (τ, x)) ⟨hτ, hx⟩
  have hτI : τ ∈ I' := hsub' hτ
  have hUp : ((τ, x).1, Ψ (τ, x)) ∈ U := hev.self_of_nhds.2
  have hpos : 0 < (pθ γ' (τ, Ψ (τ, x))).re := by
    have := hUp.2
    rwa [Gauge.pθ_re ((hγ'c.slice_contDiff hτI).differentiable (by simp) _)] at this
  have hF : ∀ᶠ q in 𝓝 (τ, x), (γ' (q.1, Ψ q)).re = q.2 := hev.mono fun q hq => hq.1
  set H := locGraph γ' Ψ with hHdef
  have hHeq : stdGraph γ' um' up' =ᶠ[𝓝[R] (τ, x)] H := heq.mono fun q hq => by
    show (γ' (q.1, invCoord F um' up' q.1 q.2)).im = (γ' (q.1, Ψ q)).im
    rw [hq]
  have hval : Ψ (τ, x) = Gauge.stdParam γ C ta um up (τ, x) := heq.self_of_nhdsWithin ⟨hτ, hx⟩
  have hHC := Gauge.contDiffAt_locGraph hγ'c hτI hΨ
  -- `dx` = ordinary derivatives of the local function
  have hc : Tendsto (fun y : ℝ => ((τ, y) : ℝ × ℝ)) (𝓝 x) (𝓝 (τ, x)) :=
    (continuous_const.prodMk continuous_id).tendsto x
  have h0 : ∀ᶠ q in 𝓝 (τ, x), q ∈ R → stdGraph γ' um' up' q = H q := eventually_nhdsWithin_iff.1 hHeq
  have hnest : ∀ᶠ y in 𝓝 x, ∀ᶠ y' in 𝓝 y, (τ, y') ∈ R → stdGraph γ' um' up' (τ, y') = H (τ, y') := by
    filter_upwards [hc.eventually h0.eventually_nhds] with y hy
    exact ((continuous_const.prodMk continuous_id).tendsto y).eventually hy
  have hH5 : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 5 (fun y => H (τ, y)) y := by
    have h5 : ∀ᶠ q in 𝓝 (τ, x), ContDiffAt ℝ 5 H q :=
      (hHC.of_le (WithTop.coe_le_coe.2 le_top)).eventually (by simp)
    filter_upwards [hc.eventually h5] with y hy
    exact ContDiffAt.comp y (f := fun y : ℝ => ((τ, y) : ℝ × ℝ)) hy (contDiffAt_const.prodMk contDiffAt_id)
  have hdx : ∀ j : ℕ, j ≤ 5 →
      dx C.X (stdGraph γ' um' up') j τ x = iteratedDeriv j (fun y => H (τ, y)) x := by
    intro j hj
    unfold dx
    have hEq : (fun y' => stdGraph γ' um' up' (τ, y')) =ᶠ[𝓝[Icc (-C.X) C.X] x] fun y' => H (τ, y') := by
      rw [eventuallyEq_nhdsWithin_iff]
      filter_upwards [hnest.self_of_nhds] with y' hy' hy's
      exact hy' ⟨hτ, hy's⟩
    rw [hEq.iteratedDerivWithin_eq (hEq.self_of_nhdsWithin hx)]
    exact iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by linarith))
      (hH5.self_of_nhds.of_le (by exact_mod_cast hj)) hx
  -- the slice jets
  obtain ⟨O, hO, hxO, hψ5, hre, hposO⟩ := Gauge.exists_slice_nbhd hγ'c hτI hΨ hF hpos
  have hcs : ContDiff ℝ ∞ (fun θ => γ' (τ, θ)) := hγ'c.slice_contDiff hτI
  obtain ⟨j1, j2, j3⟩ := jets_comp hcs hO hψ5 hre hposO hxO
  have htI : ta + C.L ^ 4 * τ ∈ I := hτI
  obtain ⟨d1, d2, d3⟩ := std_derivs hγ C htI
  have d1' : deriv (fun θ => γ' (τ, θ)) = fun u => A1 γ (ta + C.L ^ 4 * τ, u) * (conj C.e / (C.L : ℂ)) := d1
  have d2' : deriv (deriv (fun θ => γ' (τ, θ))) =
      fun u => A2 γ (ta + C.L ^ 4 * τ, u) * (conj C.e / (C.L : ℂ)) := d2
  have d3' : deriv (deriv (deriv (fun θ => γ' (τ, θ)))) =
      fun u => A3 γ (ta + C.L ^ 4 * τ, u) * (conj C.e / (C.L : ℂ)) := d3
  have hL : C.L ≠ 0 := C.L_pos.ne'
  set u := Gauge.stdParam γ C ta um up (τ, x) with hu
  have hpos' : 0 < (A1 γ (ta + C.L ^ 4 * τ, u) * conj C.e).re := by
    have : (pθ γ' (τ, Ψ (τ, x))).re = (A1 γ (ta + C.L ^ 4 * τ, u) * conj C.e).re / C.L := by
      show (deriv (fun θ => γ' (τ, θ)) (Ψ (τ, x))).re = _
      rw [d1', hval, re_mulw]
    rw [this] at hpos
    exact (div_pos_iff_of_pos_right C.L_pos).1 hpos
  refine ⟨hpos', fun k hk1 hk3 => ?_⟩
  have hgr : graphFn γ C ta um up = stdGraph γ' um' up' := rfl
  rw [hgr, hdx k (by omega)]
  have hHs : (fun y => H (τ, y)) = fun y => ((fun θ => γ' (τ, θ)) ((fun y => Ψ (τ, y)) y)).im := rfl
  rw [hHs]
  have hLpos := C.L_pos
  interval_cases k
  · rw [j1, hval]
    unfold J1
    rw [d1']
    simp only [Fk, F1, re_mulw, im_mulw]
    field_simp
  · rw [j2, hval]
    unfold J2
    rw [d2', d1']
    simp only [Fk, F2, re_mulw, im_mulw]
    field_simp
  · rw [j3, hval]
    unfold J3
    rw [d3', d2', d1']
    simp only [Fk, F3, re_mulw, im_mulw]
    field_simp

end phys

/-- info: 'CWFlow.Hairclip.Zone3V2.Z6.dx_graphFn_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms dx_graphFn_eq

end CWFlow.Hairclip.Zone3V2.Z6
