import CWFlow.Hairclip.Glue.ContTip
import CWFlow.Hairclip.U1P.Slice

/-!
# B4: continuity in `τ` of the far-field (ray-chart) bootstrap quantities

`SCOPE_REG_CONT_SLOPE.md` §2.2, §2.4 row B4; `PROGRESS_LOG.md` §27 (what `Glue/ContTip.lean` left open) and §28
(this module). Step towards `cont_left_statement` / `cont_right_statement` (`Glue/BootstrapInst.lean`).

## Route
* **Generic (`U1dVConcl`)** — `contOn_ray_of_U1dV`: for any `BSData` `B` whose path is the U-1 (d) path on
  `[τ₁, τ′]`, with members GS, G there, `Ymax ≥ 700` there, and `λ` (continuous, `> 0`) and `α` (continuous) on the
  window:
  * `B.f = ∂_y H` on the closed region `14 ≤ y ≤ Ymax` (`U1P.f_smoothV_of_U1dV`), hence jointly continuous;
  * `B.fD = y ∂_y² H` on the open strip `14 < y < Ymax` (`fD_eq_of_U1dV`; `derivWithin` on `[14, Ymax]` is the
    two-sided derivative at interior points), hence jointly continuous there;
  * the `.b2core` far parts: `sup_{[28,60]²}(|v_A| + |d|)` (`supR_compact_continuousOn`, `dProf` jointly
    continuous since `ψ̂₃, ĥ₂ ∈ C⁴`), `sup_{[28,60]} |f|`, `sup_{[28,60]} |y f_y|` (`supR_Icc_continuousOn`);
  * the energies `E^A_j(τ) = ∫_{ln 14}^{ln 700} 28 e^{−s} η_A² (∂_s^j v_A)²`: on the open interval
    `∂_s^j v_A = pxk j Ĝ − cU α p^j e^{ps}` with `Ĝ(τ, s) = ∂_y H(τ, eˢ)` (`U1P.iteratedDeriv_slice`); at the two
    end points the integrand is `0` on both sides because `η_A(14) = η_A(700) = 0`, so **no a.e. argument is
    needed**; then `U1P.contOn_param`;
  * `qB3bc`: the set `{56 ≤ y, λy < r_χλ₁}` is `[56, Yb(τ))`, `Yb = r_χλ₁/λ = (253/700) Ymax ≥ 253 > 56`,
    `Yb < Ymax`; `supR_moving_continuousOn` (B-M1).
* **`bsOfMod`** — `contOn_ray_bsOfMod`: the premises of `Far.slopeEq_input_bsOfMod` / `smooth_input_bsOfMod` give
  `U1dVConcl` (`U1dV_of_tipS`), `Ymax ≥ 700` (`lam_le_of_path` from `a ≤ ¼`), path continuity; together with the
  `wD2` part of `Glue.contOn_tip_bsOfMod` this is the **full** `bsQ .b2core`, all `bsQ (.b2E j)` and `bsQ .b3bc`.
* **One-sided forms** in the exact shape of the use sites:
  * `contLeft_ray_bsOfMod` (closing point, `cont_left`): `a ≤ ¼` is assumed only on `[τ₁, σ)` (where `Mem` holds);
    at `σ` it follows by continuity of `a = 𝒜₀(P)` (`a_continuousOn_bsOfMod`, `ContinuousWithinAt.closure_le`);
  * `contRight_ray_bsOfMod` (open point, `cont_right`): `a < ¼` is assumed only on `[τ₁, σ]` (from (F2) in `BS σ`,
    `a_lt_quarter_of_F2`); continuity of `a` gives `a < ¼` on `[σ, ρ′]` for some `ρ′ ∈ (σ, ρ]`, and the window is
    shrunk to `[τ₁, ρ′]`.

## Provenance of the hypotheses (bsOfMod theorems)
* `hN : Num.TipS S`, `htip : SigmaTipBox S` — shrinker numerics (S₁ facts; as `smooth_input_bsOfMod`);
* `hγ : IsCDF I γ`, `hsym : SymAbout I γ θtip` — flow side, G6a (`flowIend_of_maxCDF` / `flowIend_of_gamma0`);
* `hsol` — solution clause of `U1P.modulation_bc` on the closed window (G4/G5, `exists_bsOfMod`);
* `hreg` — bootstrap member `Reg` (`MemReg`) on the window: exactly the `Reg` premises of `cont_left_statement`
  (`[τ₁, σ]`) and `cont_right_statement` (`[τ₁, ρ]`);
* `ha` — (F2) from the member hypotheses: `Step3.Mem` on `[τ₁, σ)` (left; via `a_le_quarter_of_F2`) and `BS σ` on
  `[τ₁, σ]` (right; via `a_lt_quarter_of_F2`). **Nothing is assumed at σ (left) or to the right of σ (right).**
No hypothesis mentions continuity of a bootstrap quantity; no new `…Hyp` structure.
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.Glue

open CWFlow.Curve CWFlow.Hairclip Step3 U1 U1P M1

/-! ### Generic facts -/

/-- **Clipped suprema over a compact set of a jointly continuous function are continuous** (as
`supR_Icc_continuousOn`, for any compact `K` in a pseudo-metric space). -/
theorem supR_compact_continuousOn {X : Type*} [PseudoMetricSpace X] {K : Set X} (hK : IsCompact K)
    {F : ℝ × X → ℝ} {a b : ℝ} (hF : ContinuousOn F (Icc a b ×ˢ K)) :
    ContinuousOn (fun τ => supR K fun x => F (τ, x)) (Icc a b) := by
  have hu := (isCompact_Icc.prod hK).uniformContinuousOn_of_continuous hF
  refine supR_continuousOn_of_unif (F := fun τ x => F (τ, x)) ?_
  intro τ hτ ε hε
  obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff.1 hu ε hε
  refine ⟨δ, hδ, fun τ' hτ' hd x hx => ?_⟩
  have hd' : dist ((τ', x) : ℝ × X) (τ, x) < δ := by
    rw [Prod.dist_eq]; simp only [dist_self, Real.dist_eq]
    exact max_lt hd hδ
  have := hδ' _ ⟨hτ', hx⟩ _ ⟨hτ, hx⟩ hd'
  rw [Real.dist_eq] at this
  exact this.le

theorem pExp_nonneg : (0 : ℝ) ≤ pExp := by norm_num [pExp]

theorem continuous_Uprof : Continuous fun q : ℝ × ℝ => Uprof q.1 q.2 := by
  unfold Uprof
  exact (continuous_const.mul continuous_fst).mul
    ((Real.continuous_rpow_const pExp_nonneg).comp continuous_snd)

theorem continuous_U1At (c d : ℝ) : Continuous fun q : ℝ × ℝ => U1At c d q.1 q.2 := by
  unfold U1At U1
  exact continuous_const.mul ((Real.continuous_rpow_const pExp_nonneg).comp
    ((continuous_fst.mul continuous_snd).div_const _))

/-- `d(α, y)` is jointly continuous (`ψ̂₃, ĥ₂ ∈ C⁴`, so `ψ̂₃′, ĥ₂′` are continuous). -/
theorem continuous_dProf (Ds : SlowData) : Continuous fun q : ℝ × ℝ => dProf Ds q.1 q.2 := by
  have h1 : Continuous (deriv Ds.psi3) := Ds.psi3_contDiff.continuous_deriv (by norm_num)
  have h2 : Continuous (deriv Ds.h2) := Ds.h2_contDiff.continuous_deriv (by norm_num)
  have hr : Continuous fun y : ℝ => y ^ pExp := Real.continuous_rpow_const pExp_nonneg
  unfold dProf
  exact (continuous_fst.mul ((h1.comp (continuous_snd.add continuous_const)).sub
    (continuous_const.mul (hr.comp continuous_snd)))).add
    ((continuous_fst.pow 2).mul (h2.comp (continuous_snd.add continuous_const)))

theorem continuous_etaA_exp : Continuous fun s : ℝ => etaA (Real.exp s) := by
  have hs : Continuous LemmaO.sstep := LemmaO.contDiff_sstep.continuous
  have hl : ∀ c : ℝ, 0 < c → Continuous fun s : ℝ => Real.log (Real.exp s / c) / Real.log 2 := fun c hc =>
    ((Real.continuous_exp.div_const c).log fun s => (div_pos (Real.exp_pos s) hc).ne').div_const _
  unfold etaA etaIn etaOut
  exact (hs.comp (hl 14 (by norm_num))).mul (continuous_const.sub (hs.comp (hl 350 (by norm_num))))

theorem etaA_14 : etaA 14 = 0 := by
  simp [etaA, etaIn_of_le (by norm_num : (0 : ℝ) < 14) le_rfl]

theorem etaA_700 : etaA 700 = 0 := by
  simp [etaA, etaOut_of_ge (le_refl (700 : ℝ))]

/-- The premise `ha` of `contRight_ray_bsOfMod` from member (F2) (`|a| ≤ 10⁻⁶`, part of `BS σ`). -/
theorem a_lt_quarter_of_F2 {B : BSData} {τ : ℝ} (h : MemF2 B τ) : B.a τ < 1 / 4 :=
  (abs_le.1 h.1).2.trans_lt (by norm_num)

/-! ### From the U-1 (d) conclusion -/

section ray

variable {S : Shrinker} {γ : ℝ × ℝ → ℂ} {θtip : ℝ} {t lam xi α : ℝ → ℝ} {τ₁ τ' : ℝ}
  {W : Set (ℝ × ℝ)} {Θr H : ℝ × ℝ → ℝ} {B : BSData}

/-- `y f_y = y ∂_y² H` at interior points of the chart interval (`derivWithin` on `[14, Ymax]` is two-sided
there). -/
theorem fD_eq_of_U1dV (hfeq : ∀ p ∈ regionV τ₁ τ' yG0 B.Ymax, B.f p.1 p.2 = pθ H p) {τ y : ℝ}
    (hτ : τ ∈ Icc τ₁ τ') (hy : y ∈ Ioo yG0 (B.Ymax τ)) :
    B.fD τ y = y * pθ (pθ H) (τ, y) := by
  have hn : Icc yG0 (B.Ymax τ) ∈ 𝓝 y := Icc_mem_nhds hy.1 hy.2
  have hev : B.f τ =ᶠ[𝓝 y] fun z => pθ H (τ, z) :=
    Filter.eventuallyEq_of_mem hn fun z hz => hfeq (τ, z) ⟨hτ, hz⟩
  show y * derivWithin (B.f τ) (Icc yG0 (B.Ymax τ)) y = _
  rw [derivWithin_of_mem_nhds hn, hev.deriv_eq]
  rfl

/-- **Continuity of the far-field bootstrap quantities from U-1 (d)** (generic `BSData`, window `[τ₁, τ′]`):
the three far parts of `qB2core`, every energy `E^A_j`, and `qB3bc`.

Premises and producers:
* `hU : U1dVConcl … τ₁ τ′ B.Ymax W Θr H` — `U1P.U1dV_holds` / `U1dV_of_tipS` (needs `Ymax > 184` on the window);
* `hP` — the U-1 path is `B.P` (`extPath_of_le` for `bsOfMod`);
* `hmem` — members GS, G (`MemReg`, bootstrap `Reg`);
* `hY : 700 ≤ Ymax` — `λ ≤ λ₁` (`ymax_ge_of_lam_le`, from `a ≤ ¼` via `lam_le_of_path`; i.e. (F2));
* `hlc`, `hlp`, `hαc` — `λ`, `α` continuous, `λ > 0` (path continuity, `P τ ∈ OMod`). -/
theorem contOn_ray_of_U1dV (Ds : SlowData) (hU : U1dVConcl S γ θtip t lam xi α τ₁ τ' B.Ymax W Θr H)
    (hP : ∀ τ ∈ Icc τ₁ τ', B.P τ = ⟨t τ, lam τ, xi τ, α τ⟩)
    (hmem : ∀ τ ∈ Icc τ₁ τ', MemGS S γ θtip B τ ∧ MemG S γ θtip B τ)
    (hY : ∀ τ ∈ Icc τ₁ τ', 700 ≤ B.Ymax τ)
    (hlc : ContinuousOn B.lam (Icc τ₁ τ')) (hlp : ∀ τ ∈ Icc τ₁ τ', 0 < B.lam τ)
    (hαc : ContinuousOn B.alpha (Icc τ₁ τ')) :
    ContinuousOn (fun τ => supR (Icc (28 : ℝ) 60 ×ˢ Icc (28 : ℝ) 60) fun p =>
      (|B.vA τ p.1| + |dProf Ds (B.alpha τ) p.2|) / 0.0153) (Icc τ₁ τ') ∧
    ContinuousOn (fun τ => supR (Icc (28 : ℝ) 60) fun y => |B.f τ y| / 0.11) (Icc τ₁ τ') ∧
    ContinuousOn (fun τ => supR (Icc (28 : ℝ) 60) fun y => |B.fD τ y| / 0.52) (Icc τ₁ τ') ∧
    (∀ j : ℕ, ContinuousOn (fun τ => energyA (B.vA τ) j) (Icc τ₁ τ')) ∧
    ContinuousOn (qB3bc B) (Icc τ₁ τ') := by
  have hY0 : ∀ τ ∈ Icc τ₁ τ', yG0 < B.Ymax τ := fun τ hτ =>
    lt_of_lt_of_le (by norm_num [yG0]) (hY τ hτ)
  have hfeq : ∀ p ∈ regionV τ₁ τ' yG0 B.Ymax, B.f p.1 p.2 = pθ H p :=
    (f_smoothV_of_U1dV hU hP hY0 hmem).1
  have hpH : ContDiffOn ℝ ∞ (pθ H) W := contDiffOn_pθ hU.W_open hU.H_smooth
  have hppH : ContDiffOn ℝ ∞ (pθ (pθ H)) W := contDiffOn_pθ hU.W_open hpH
  -- joint continuity of `f` on the closed region and of `y f_y` on the open strip
  have hcf : ContinuousOn (fun p : ℝ × ℝ => B.f p.1 p.2) (regionV τ₁ τ' yG0 B.Ymax) :=
    (hpH.continuousOn.mono hU.region_sub).congr hfeq
  have hcfD : ContinuousOn (fun p : ℝ × ℝ => B.fD p.1 p.2)
      {p : ℝ × ℝ | p.1 ∈ Icc τ₁ τ' ∧ p.2 ∈ Ioo yG0 (B.Ymax p.1)} := by
    have h1 : ContinuousOn (fun p : ℝ × ℝ => p.2 * pθ (pθ H) p) W :=
      continuous_snd.continuousOn.mul hppH.continuousOn
    refine (h1.mono fun p hp => hU.region_sub ⟨hp.1, hp.2.1.le, hp.2.2.le⟩).congr fun p hp => ?_
    exact fD_eq_of_U1dV hfeq hp.1 hp.2
  have hK1 : ∀ τ ∈ Icc τ₁ τ', ∀ y ∈ Icc (28 : ℝ) 60, (τ, y) ∈ regionV τ₁ τ' yG0 B.Ymax := fun τ hτ y hy =>
    ⟨hτ, by norm_num [yG0]; linarith [hy.1], by linarith [hy.2, hY τ hτ]⟩
  have hK2 : ∀ τ ∈ Icc τ₁ τ', ∀ y ∈ Icc (28 : ℝ) 60, y ∈ Ioo yG0 (B.Ymax τ) := fun τ hτ y hy =>
    ⟨by norm_num [yG0]; linarith [hy.1], by linarith [hy.2, hY τ hτ]⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- `sup (|v_A| + |d|)` over `[28, 60]²`
    have hvA : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => B.vA q.1 q.2.1)
        (Icc τ₁ τ' ×ˢ (Icc (28 : ℝ) 60 ×ˢ Icc (28 : ℝ) 60)) := by
      have e1 : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => B.f q.1 q.2.1)
          (Icc τ₁ τ' ×ˢ (Icc (28 : ℝ) 60 ×ˢ Icc (28 : ℝ) 60)) :=
        hcf.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn
          fun q hq => hK1 q.1 hq.1 q.2.1 hq.2.1
      have e2 : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => Uprof (B.alpha q.1) q.2.1)
          (Icc τ₁ τ' ×ˢ (Icc (28 : ℝ) 60 ×ˢ Icc (28 : ℝ) 60)) :=
        continuous_Uprof.comp_continuousOn ((hαc.comp continuousOn_fst fun q hq => hq.1).prodMk
          (continuous_fst.comp continuous_snd).continuousOn)
      exact e1.sub e2
    have hd : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => dProf Ds (B.alpha q.1) q.2.2)
        (Icc τ₁ τ' ×ˢ (Icc (28 : ℝ) 60 ×ˢ Icc (28 : ℝ) 60)) :=
      (continuous_dProf Ds).comp_continuousOn ((hαc.comp continuousOn_fst fun q hq => hq.1).prodMk
        (continuous_snd.comp continuous_snd).continuousOn)
    exact supR_compact_continuousOn (F := fun q : ℝ × (ℝ × ℝ) =>
      (|B.vA q.1 q.2.1| + |dProf Ds (B.alpha q.1) q.2.2|) / 0.0153)
      (isCompact_Icc.prod isCompact_Icc) ((hvA.abs.add hd.abs).div_const _)
  · exact supR_Icc_continuousOn (F := fun p : ℝ × ℝ => |B.f p.1 p.2| / 0.11)
      ((hcf.mono fun p hp => hK1 p.1 hp.1 p.2 hp.2).abs.div_const _)
  · exact supR_Icc_continuousOn (F := fun p : ℝ × ℝ => |B.fD p.1 p.2| / 0.52)
      ((hcfD.mono fun p hp => ⟨hp.1, hK2 p.1 hp.1 p.2 hp.2⟩).abs.div_const _)
  · -- the energies
    intro j
    by_cases hle : τ₁ ≤ τ'
    swap
    · rw [Icc_eq_empty hle]; exact continuousOn_empty _
    set G : ℝ × ℝ → ℝ := fun q => pθ H (q.1, Real.exp q.2) with hGdef
    set W' : Set (ℝ × ℝ) := {q | (q.1, Real.exp q.2) ∈ W} with hW'def
    have hce : Continuous fun q : ℝ × ℝ => ((q.1, Real.exp q.2) : ℝ × ℝ) :=
      continuous_fst.prodMk (Real.continuous_exp.comp continuous_snd)
    have hW'o : IsOpen W' := hU.W_open.preimage hce
    have hG : ContDiffOn ℝ ∞ G W' :=
      hpH.comp (contDiff_fst.prodMk (Real.contDiff_exp.comp contDiff_snd)).contDiffOn fun q hq => hq
    have hl14 : Real.log 14 ≤ Real.log 700 := Real.log_le_log (by norm_num) (by norm_num)
    have hmemW : ∀ τ ∈ Icc τ₁ τ', ∀ s ∈ Icc (Real.log 14) (Real.log 700), (τ, s) ∈ W' := by
      intro τ hτ s hs
      refine hU.region_sub ⟨hτ, ?_, ?_⟩
      · have := Real.exp_le_exp.2 hs.1; rw [Real.exp_log (by norm_num)] at this
        show yG0 ≤ Real.exp s; unfold yG0; exact this
      · have := Real.exp_le_exp.2 hs.2; rw [Real.exp_log (by norm_num)] at this
        exact this.trans (hY τ hτ)
    -- the `s`-derivatives of `v_A ∘ exp` in the open interval
    have hsD : ∀ τ ∈ Icc τ₁ τ', ∀ s ∈ Ioo (Real.log 14) (Real.log 700),
        sDer j (B.vA τ) s = pxk j G (τ, s) - cU * B.alpha τ * (pExp ^ j * Real.exp (pExp * s)) := by
      intro τ hτ s hs
      have hev : (fun s' => B.vA τ (Real.exp s')) =ᶠ[𝓝 s]
          fun s' => G (τ, s') - cU * B.alpha τ * Real.exp (pExp * s') := by
        refine Filter.eventuallyEq_of_mem (Ioo_mem_nhds hs.1 hs.2) fun s' hs' => ?_
        have hy : Real.exp s' ∈ Icc yG0 (B.Ymax τ) := by
          refine ⟨?_, ?_⟩
          · have := Real.exp_lt_exp.2 hs'.1; rw [Real.exp_log (by norm_num)] at this
            unfold yG0; exact this.le
          · have := Real.exp_lt_exp.2 hs'.2; rw [Real.exp_log (by norm_num)] at this
            exact this.le.trans (hY τ hτ)
        show B.f τ (Real.exp s') - cU * B.alpha τ * Real.exp s' ^ pExp =
          pθ H (τ, Real.exp s') - cU * B.alpha τ * Real.exp (pExp * s')
        rw [hfeq (τ, Real.exp s') ⟨hτ, hy⟩, Real.rpow_def_of_pos (Real.exp_pos s'), Real.log_exp,
          mul_comm s' pExp]
      have hq : (τ, s) ∈ W' := hmemW τ hτ s (Ioo_subset_Icc_self hs)
      have hc1 : ContDiffAt ℝ j (fun s' => G (τ, s')) s :=
        (contDiffAt_slice hW'o hG hq).of_le (by exact_mod_cast le_top)
      have hc2 : ContDiffAt ℝ j (fun s' => cU * B.alpha τ * Real.exp (pExp * s')) s :=
        (contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))).contDiffAt
      unfold sDer
      rw [hev.iteratedDeriv_eq j, iteratedDeriv_fun_sub hc1 hc2, iteratedDeriv_slice hW'o hG j τ s hq,
        iteratedDeriv_const_mul_field, iteratedDeriv_exp_const_mul]
    set Fc : ℝ × ℝ → ℝ := fun q => 28 / Real.exp q.2 * etaA (Real.exp q.2) ^ 2 *
      (pxk j G q - cU * B.alpha q.1 * (pExp ^ j * Real.exp (pExp * q.2))) ^ 2 with hFc
    have hFcc : ContinuousOn Fc (Icc τ₁ τ' ×ˢ Icc (Real.log 14) (Real.log 700)) := by
      have hpx : ContinuousOn (pxk j G) (Icc τ₁ τ' ×ˢ Icc (Real.log 14) (Real.log 700)) :=
        (continuousOn_pxk hW'o hG j).mono fun q hq => hmemW q.1 hq.1 q.2 hq.2
      have hα' : ContinuousOn (fun q : ℝ × ℝ => B.alpha q.1)
          (Icc τ₁ τ' ×ˢ Icc (Real.log 14) (Real.log 700)) := hαc.comp continuousOn_fst fun q hq => hq.1
      have h28 : Continuous fun q : ℝ × ℝ => 28 / Real.exp q.2 * etaA (Real.exp q.2) ^ 2 :=
        ((continuous_const.div (Real.continuous_exp.comp continuous_snd) fun q => (Real.exp_pos _).ne').mul
          ((continuous_etaA_exp.comp continuous_snd).pow 2))
      have hex : Continuous fun q : ℝ × ℝ => pExp ^ j * Real.exp (pExp * q.2) :=
        continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_snd))
      exact h28.continuousOn.mul ((hpx.sub ((continuousOn_const.mul hα').mul hex.continuousOn)).pow 2)
    refine (contOn_param hle hl14 hFcc).congr fun τ hτ => ?_
    show energyA (B.vA τ) j = ∫ s in Real.log 14..Real.log 700, Fc (τ, s)
    unfold energyA
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le hl14] at hs
    simp only [hFc]
    rcases hs.1.eq_or_lt with h14 | h14
    · rw [← h14, Real.exp_log (by norm_num), etaA_14]; ring
    rcases hs.2.eq_or_lt with h7 | h7
    · rw [h7, Real.exp_log (by norm_num), etaA_700]; ring
    rw [hsD τ hτ s ⟨h14, h7⟩]
  · -- `qB3bc`: moving end `Yb = r_χ λ₁ / λ`
    set Yb : ℝ → ℝ := fun τ => rChi * B.lam1 / B.lam τ with hYb
    have hYbY : ∀ τ ∈ Icc τ₁ τ', Yb τ = 253 / 700 * B.Ymax τ := fun τ _ => by
      simp only [hYb, BSData.Ymax, rChi]; ring
    have hYb56 : ∀ τ ∈ Icc τ₁ τ', (56 : ℝ) < Yb τ := fun τ hτ => by
      rw [hYbY τ hτ]; linarith [hY τ hτ]
    have hYbc : ContinuousOn Yb (Icc τ₁ τ') :=
      continuousOn_const.div hlc fun τ hτ => (hlp τ hτ).ne'
    have hsub : ∀ p : ℝ × ℝ, p.1 ∈ Icc τ₁ τ' ∧ p.2 ∈ Icc 56 (Yb p.1) →
        p.1 ∈ Icc τ₁ τ' ∧ p.2 ∈ Ioo yG0 (B.Ymax p.1) := fun p hp => by
      refine ⟨hp.1, by unfold yG0; linarith [hp.2.1], ?_⟩
      have := hp.2.2; rw [hYbY p.1 hp.1] at this; linarith [hY p.1 hp.1]
    have hv : ContinuousOn (fun p : ℝ × ℝ => B.v p.1 p.2) {p | p.1 ∈ Icc τ₁ τ' ∧ p.2 ∈ Icc 56 (Yb p.1)} := by
      have e1 : ContinuousOn (fun p : ℝ × ℝ => B.f p.1 p.2) {p | p.1 ∈ Icc τ₁ τ' ∧ p.2 ∈ Icc 56 (Yb p.1)} :=
        hcf.mono fun p hp => (fun h => ⟨h.1, h.2.1.le, h.2.2.le⟩) (hsub p hp)
      have e2 : ContinuousOn (fun p : ℝ × ℝ => U1At (B.alpha B.τ₁) B.lam1 (B.lam p.1) p.2)
          {p | p.1 ∈ Icc τ₁ τ' ∧ p.2 ∈ Icc 56 (Yb p.1)} :=
        (continuous_U1At _ _).comp_continuousOn ((hlc.comp continuousOn_fst fun p hp => hp.1).prodMk
          continuous_snd.continuousOn)
      exact e1.sub e2
    have hg : ContinuousOn (fun p : ℝ × ℝ =>
        max (|B.f p.1 p.2| / 0.15) (max (|B.fD p.1 p.2| / 0.52) (|B.v p.1 p.2| / 0.16)))
        {p | p.1 ∈ Icc τ₁ τ' ∧ p.2 ∈ Icc 56 (Yb p.1)} :=
      contOn_max ((hcf.mono fun p hp => (fun h => ⟨h.1, h.2.1.le, h.2.2.le⟩) (hsub p hp)).abs.div_const _)
        (contOn_max ((hcfD.mono fun p hp => hsub p hp).abs.div_const _) (hv.abs.div_const _))
    refine (supR_moving_continuousOn hYbc hYb56 hg).congr fun τ hτ => ?_
    show supR {y : ℝ | 56 ≤ y ∧ B.lam τ * y < rChi * B.lam1} _ = supR {y : ℝ | 56 ≤ y ∧ y < Yb τ} _
    have e : {y : ℝ | 56 ≤ y ∧ B.lam τ * y < rChi * B.lam1} = {y : ℝ | 56 ≤ y ∧ y < Yb τ} := by
      ext y
      simp only [mem_ofPred_eq, hYb, lt_div_iff₀ (hlp τ hτ), mul_comm y]
    rw [e]

end ray

/-! ### Along the modulation path (`B = bsOfMod …`) -/

/-- `a = 𝒜₀(P)` is continuous on the window (`AMod_smooth` + path continuity from `hsol`). -/
theorem a_continuousOn_bsOfMod (S : Shrinker) (D : SlowData6) (I : Set ℝ) (γ : ℝ × ℝ → ℂ) (θtip : ℝ)
    (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip) (htip : SigmaTipBox S) (τ₁ σ : ℝ) (P : ℝ → P4)
    {u θ hy ϑ : ℝ × ℝ → ℝ} {ϑ₁ : ℝ → ℝ} {θend : ℝ}
    (hsol : ∀ τ ∈ Icc τ₁ σ, P τ ∈ OMod S D.toSlowData I γ θtip ∧
      HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Ici τ₁) τ) :
    ContinuousOn (bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend).a (Icc τ₁ σ) := by
  have hP : ContinuousOn P (Icc τ₁ σ) := path_continuousOn_of_sol fun τ hτ => (hsol τ hτ).2
  have hA : ContinuousOn (fun τ => AMod S D.toSlowData γ θtip (P τ) 0) (Icc τ₁ σ) :=
    (AMod_smooth S D.toSlowData hγ hsym htip D.f3_cont 0).continuousOn.comp hP fun τ hτ => (hsol τ hτ).1
  refine hA.congr fun τ hτ => ?_
  show AMod S D.toSlowData γ θtip (extPath τ₁ (modField S D.toSlowData γ θtip) P τ) 0 = _
  rw [extPath_of_le hτ.1]

/-- **B4 on the closed window: continuity of the full `bsQ .b2core`, of every `bsQ (.b2E j)` and of `bsQ .b3bc`**
for bootstrap data on the modulation path (any chart parameters, so also `bsOfHandOff`, `bsCanon`). Premises are
exactly those of `Glue.smooth_input_bsOfMod` / `Far.slopeEq_input_bsOfMod` (see the module docstring); `ha`
(`a ≤ ¼` on `[τ₁, σ]`) is what forces `Ymax ≥ 700`. The `wD2` part of `.b2core` comes from
`Glue.contOn_tip_bsOfMod`. -/
theorem contOn_ray_bsOfMod (S : Shrinker) (hN : Hairclip.Num.TipS S) (D : SlowData6) (I : Set ℝ)
    (γ : ℝ × ℝ → ℂ) (θtip : ℝ) (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip) (htip : SigmaTipBox S)
    (τ₁ σ : ℝ) (P : ℝ → P4) {u θ hy ϑ : ℝ × ℝ → ℝ} {ϑ₁ : ℝ → ℝ} {θend : ℝ}
    (hsol : ∀ τ ∈ Icc τ₁ σ, P τ ∈ OMod S D.toSlowData I γ θtip ∧
      HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Ici τ₁) τ)
    (ha : ∀ τ ∈ Icc τ₁ σ, (bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend).a τ ≤ 1 / 4)
    (hreg : ∀ τ ∈ Icc τ₁ σ, MemReg S γ θtip (bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend) τ) :
    ContinuousOn (bsQ S D.toSlowData (bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend) .b2core)
      (Icc τ₁ σ) ∧
    (∀ j : Fin 3, ContinuousOn
      (bsQ S D.toSlowData (bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend) (.b2E j)) (Icc τ₁ σ)) ∧
    ContinuousOn (bsQ S D.toSlowData (bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend) .b3bc)
      (Icc τ₁ σ) := by
  obtain ⟨-, -, hwD2⟩ := contOn_tip_bsOfMod S D I γ θtip hγ hsym htip τ₁ σ P (u := u) (θ := θ) (hy := hy)
    (ϑ := ϑ) (ϑ₁ := ϑ₁) (θend := θend) hsol fun τ hτ => (hreg τ hτ).1
  set B := bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend with hB
  rcases le_or_gt σ τ₁ with hle | hlt
  · have hs : (Icc τ₁ σ).Subsingleton := fun a ha b hb =>
      le_antisymm (ha.2.trans (hle.trans hb.1)) (hb.2.trans (hle.trans ha.1))
    exact ⟨hs.continuousOn _, fun _ => hs.continuousOn _, hs.continuousOn _⟩
  have hP : ∀ τ ∈ Icc τ₁ σ, B.P τ = ⟨(P τ).1, (P τ).2.1, (P τ).2.2.1, (P τ).2.2.2⟩ := fun τ hτ => by
    show toFP (extPath τ₁ _ P τ) = _; rw [extPath_of_le hτ.1]; rfl
  have hf3 := D.f3_cont
  have hpath : ∀ τ ∈ Icc τ₁ σ, K5.framePt4 (fun τ => (P τ).1) (fun τ => (P τ).2.1) (fun τ => (P τ).2.2.1)
      (fun τ => (P τ).2.2.2) τ ∈ OMod S D.toSlowData I γ θtip ∧ (P τ).1 ∈ I ∧ 0 < (P τ).2.1 ∧
      HasDerivWithinAt (fun τ => (P τ).1) ((P τ).2.1 ^ 4) (Icc τ₁ σ) τ ∧
      HasDerivWithinAt (fun τ => (P τ).2.1)
        (-(1 / 4 - AMod S D.toSlowData γ θtip (P τ) 0) * (P τ).2.1) (Icc τ₁ σ) τ ∧
      HasDerivWithinAt (fun τ => (P τ).2.2.1) (-((P τ).2.1 * AMod S D.toSlowData γ θtip (P τ) 1))
        (Icc τ₁ σ) τ ∧
      HasDerivWithinAt (fun τ => (P τ).2.2.2)
        (D.toSlowData.lamt * (P τ).2.2.2 + AMod S D.toSlowData γ θtip (P τ) 2) (Icc τ₁ σ) τ := by
    intro τ hτ
    obtain ⟨hO, hd⟩ := hsol τ hτ
    have hd' : HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Icc τ₁ σ) τ :=
      hd.mono fun z hz => hz.1
    have e1 := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt τ hd'
    have hd2 := (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt τ hd'
    have e2 := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt τ hd2
    have hd3 := (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt τ hd2
    have e3 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt τ hd3
    have e4 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt τ hd3
    exact ⟨hO, hO.1.1, hO.1.2.1, e1, e2, e3, e4⟩
  have hτ1 : τ₁ ∈ Icc τ₁ σ := ⟨le_rfl, hlt.le⟩
  have hBlam : ∀ τ ∈ Icc τ₁ σ, B.lam τ = (P τ).2.1 := fun τ hτ => by
    show (B.P τ).lam = _; rw [hP τ hτ]
  have hBα : ∀ τ ∈ Icc τ₁ σ, B.alpha τ = (P τ).2.2.2 := fun τ hτ => by
    show (B.P τ).alpha = _; rw [hP τ hτ]
  have ha' : ∀ τ ∈ Icc τ₁ σ, AMod S D.toSlowData γ θtip (P τ) 0 ≤ 1 / 4 := fun τ hτ => by
    have := ha τ hτ
    simp only [hB, bsOfMod] at this
    rwa [extPath_of_le hτ.1] at this
  have hY : ∀ τ ∈ Icc τ₁ σ, 700 ≤ B.Ymax τ := by
    intro τ hτ
    have hl := lam_le_of_path (fun τ hτ => (hpath τ hτ).2.2.2.2.1) (fun τ hτ => (hpath τ hτ).2.2.1) ha' τ hτ
    refine ymax_ge_of_lam_le ?_ ?_
    · rw [hBlam τ hτ]; exact (hpath τ hτ).2.2.1
    · show B.lam τ ≤ B.lam τ₁
      rw [hBlam τ hτ, hBlam τ₁ hτ1]; exact hl
  have hlc0 : ContinuousOn (fun τ => (P τ).2.1) (Icc τ₁ σ) :=
    fun τ hτ => ((hpath τ hτ).2.2.2.2.1).continuousWithinAt
  have hYc : ContinuousOn B.Ymax (Icc τ₁ σ) :=
    ymax_continuousOn hlc0 (fun τ hτ => (hpath τ hτ).2.2.1) hBlam
  have hG : ∀ τ ∈ Icc τ₁ σ, ∃ u θ h ϑ : ℝ → ℝ,
      GRayAt S (FramePt.curve ⟨(P τ).1, (P τ).2.1, (P τ).2.2.1, (P τ).2.2.2⟩ γ) θtip (B.Ymax τ) u θ h ϑ := by
    intro τ hτ
    have hg : GRayAt S ((B.P τ).curve γ) θtip (B.Ymax τ) (B.uAt τ) (fun x => B.θ (τ, x)) (fun y => B.h (τ, y))
        (fun y => B.ϑ (τ, y)) :=
      ⟨(hreg τ hτ).2.1, fun x hx => ((hreg τ hτ).1.2.2.1 x hx).trans_lt (by norm_num),
        fun x hx => ((hreg τ hτ).1.2.2.2 x hx).trans_lt (by norm_num)⟩
    rw [hP τ hτ] at hg
    exact ⟨_, _, _, _, hg⟩
  obtain ⟨W, Θr, H, hU⟩ := U1dV_of_tipS S hN D.toSlowData I γ θtip hγ (OMod S D.toSlowData I γ θtip) _ _ _
    (OMod_open S D.toSlowData hγ hsym htip hf3) (AMod_smooth S D.toSlowData hγ hsym htip hf3 0)
    (AMod_smooth S D.toSlowData hγ hsym htip hf3 1) (AMod_smooth S D.toSlowData hγ hsym htip hf3 2)
    (fun τ => (P τ).1) (fun τ => (P τ).2.1) (fun τ => (P τ).2.2.1) (fun τ => (P τ).2.2.2) τ₁ σ B.Ymax hlt hYc
    (fun τ hτ => lt_of_lt_of_le (by norm_num) (hY τ hτ)) hpath hG
  have hlc : ContinuousOn B.lam (Icc τ₁ σ) := hlc0.congr hBlam
  have hαc0 : ContinuousOn (fun τ => (P τ).2.2.2) (Icc τ₁ σ) :=
    fun τ hτ => ((hpath τ hτ).2.2.2.2.2.2).continuousWithinAt
  have hαc : ContinuousOn B.alpha (Icc τ₁ σ) := hαc0.congr hBα
  have hlp : ∀ τ ∈ Icc τ₁ σ, 0 < B.lam τ := fun τ hτ => by rw [hBlam τ hτ]; exact (hpath τ hτ).2.2.1
  obtain ⟨c1, c2, c3, c4, c5⟩ := contOn_ray_of_U1dV D.toSlowData hU hP (fun τ hτ => hreg τ hτ) hY hlc hlp hαc
  refine ⟨?_, fun j => c4 j, c5⟩
  show ContinuousOn (qB2core D.toSlowData B) (Icc τ₁ σ)
  unfold qB2core
  exact contOn_max c1 (contOn_max hwD2 (contOn_max c2 c3))

/-- **The left-sided form used by `cont_left`** (closing point `σ > τ₁`): continuity at `σ` within `[τ₁, σ)` of
`bsQ .b2core`, every `bsQ (.b2E j)` and `bsQ .b3bc`. `a ≤ ¼` is assumed **only on `[τ₁, σ)`** (where the members
`Step3.Mem` hold: `a_le_quarter_of_F2`); at `σ` it follows from continuity of `a` (`a_continuousOn_bsOfMod`). The
`Reg` premise `hreg` is exactly that of `cont_left_statement`; `hsol` is the modulation solution clause on
`[τ₁, σ]` (available for `σ < τm`). -/
theorem contLeft_ray_bsOfMod (S : Shrinker) (hN : Hairclip.Num.TipS S) (D : SlowData6) (I : Set ℝ)
    (γ : ℝ × ℝ → ℂ) (θtip : ℝ) (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip) (htip : SigmaTipBox S)
    (τ₁ σ : ℝ) (P : ℝ → P4) {u θ hy ϑ : ℝ × ℝ → ℝ} {ϑ₁ : ℝ → ℝ} {θend : ℝ} (hlt : τ₁ < σ)
    (hsol : ∀ τ ∈ Icc τ₁ σ, P τ ∈ OMod S D.toSlowData I γ θtip ∧
      HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Ici τ₁) τ)
    (ha : ∀ τ ∈ Ico τ₁ σ, (bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend).a τ ≤ 1 / 4)
    (hreg : ∀ τ ∈ Icc τ₁ σ, MemReg S γ θtip (bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend) τ) :
    ContinuousWithinAt (bsQ S D.toSlowData (bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend) .b2core)
      (Ico τ₁ σ) σ ∧
    (∀ j : Fin 3, ContinuousWithinAt
      (bsQ S D.toSlowData (bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend) (.b2E j)) (Ico τ₁ σ) σ) ∧
    ContinuousWithinAt (bsQ S D.toSlowData (bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend) .b3bc)
      (Ico τ₁ σ) σ := by
  have hσ : σ ∈ Icc τ₁ σ := ⟨hlt.le, le_rfl⟩
  have hac := a_continuousOn_bsOfMod S D I γ θtip hγ hsym htip τ₁ σ P (u := u) (θ := θ) (hy := hy) (ϑ := ϑ)
    (ϑ₁ := ϑ₁) (θend := θend) hsol
  have haσ : (bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend).a σ ≤ 1 / 4 :=
    ContinuousWithinAt.closure_le (by rw [closure_Ico hlt.ne]; exact hσ)
      ((hac σ hσ).mono Ico_subset_Icc_self) continuousWithinAt_const ha
  have ha' : ∀ τ ∈ Icc τ₁ σ, (bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend).a τ ≤ 1 / 4 := by
    intro τ hτ
    rcases hτ.2.lt_or_eq with h | h
    · exact ha τ ⟨hτ.1, h⟩
    · rw [h]; exact haσ
  obtain ⟨c1, c2, c3⟩ := contOn_ray_bsOfMod S hN D I γ θtip hγ hsym htip τ₁ σ P hsol ha' hreg
  exact ⟨(c1 σ hσ).mono Ico_subset_Icc_self, fun j => (c2 j σ hσ).mono Ico_subset_Icc_self,
    (c3 σ hσ).mono Ico_subset_Icc_self⟩

/-- **The right-sided form used by `cont_right`** (`τ₁ ≤ σ < ρ`): continuity at `σ` within `[σ, ∞)` of
`bsQ .b2core`, every `bsQ (.b2E j)` and `bsQ .b3bc`. `a < ¼` is assumed **only on `[τ₁, σ]`** (from (F2) in
`BS σ`: `a_lt_quarter_of_F2`); nothing is assumed to the right of `σ`: continuity of `a` gives `a < ¼` on a right
neighbourhood `[σ, ρ′]`, `ρ′ ≤ ρ`, and `contOn_ray_bsOfMod` is applied on `[τ₁, ρ′]`. `hreg` is exactly the `Reg`
premise of `cont_right_statement`; `hsol` is the modulation solution clause on `[τ₁, ρ]` (available for
`ρ < τm`). -/
theorem contRight_ray_bsOfMod (S : Shrinker) (hN : Hairclip.Num.TipS S) (D : SlowData6) (I : Set ℝ)
    (γ : ℝ × ℝ → ℂ) (θtip : ℝ) (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip) (htip : SigmaTipBox S)
    (τ₁ σ ρ : ℝ) (P : ℝ → P4) {u θ hy ϑ : ℝ × ℝ → ℝ} {ϑ₁ : ℝ → ℝ} {θend : ℝ} (h0 : τ₁ ≤ σ) (h1 : σ < ρ)
    (hsol : ∀ τ ∈ Icc τ₁ ρ, P τ ∈ OMod S D.toSlowData I γ θtip ∧
      HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Ici τ₁) τ)
    (ha : ∀ τ ∈ Icc τ₁ σ, (bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend).a τ < 1 / 4)
    (hreg : ∀ τ ∈ Icc τ₁ ρ, MemReg S γ θtip (bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend) τ) :
    ContinuousWithinAt (bsQ S D.toSlowData (bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend) .b2core)
      (Ici σ) σ ∧
    (∀ j : Fin 3, ContinuousWithinAt
      (bsQ S D.toSlowData (bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend) (.b2E j)) (Ici σ) σ) ∧
    ContinuousWithinAt (bsQ S D.toSlowData (bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend) .b3bc)
      (Ici σ) σ := by
  have hac := a_continuousOn_bsOfMod S D I γ θtip hγ hsym htip τ₁ ρ P (u := u) (θ := θ) (hy := hy) (ϑ := ϑ)
    (ϑ₁ := ϑ₁) (θend := θend) hsol
  set B := bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend with hB
  have hσ : σ ∈ Icc τ₁ ρ := ⟨h0, h1.le⟩
  have hev : B.a ⁻¹' Iio (1 / 4) ∈ 𝓝[Icc τ₁ ρ] σ := hac σ hσ (Iio_mem_nhds (ha σ ⟨h0, le_rfl⟩))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 hev
  set ρ' := min ρ (σ + ε / 2) with hρ'
  have hσρ' : σ < ρ' := lt_min h1 (by linarith)
  have hρ'ρ : ρ' ≤ ρ := min_le_left _ _
  have hρ'ε : ρ' ≤ σ + ε / 2 := min_le_right _ _
  have ha' : ∀ τ ∈ Icc τ₁ ρ', B.a τ ≤ 1 / 4 := by
    intro τ hτ
    rcases le_or_gt τ σ with h | h
    · exact (ha τ ⟨hτ.1, h⟩).le
    · have hm : τ ∈ Metric.ball σ ε ∩ Icc τ₁ ρ := by
        refine ⟨?_, hτ.1, hτ.2.trans hρ'ρ⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [hτ.2]
      exact (show B.a τ < 1 / 4 from hball hm).le
  obtain ⟨c1, c2, c3⟩ := contOn_ray_bsOfMod S hN D I γ θtip hγ hsym htip τ₁ ρ' P
    (fun τ hτ => hsol τ ⟨hτ.1, hτ.2.trans hρ'ρ⟩) ha' (fun τ hτ => hreg τ ⟨hτ.1, hτ.2.trans hρ'ρ⟩)
  have hn : Icc τ₁ ρ' ∈ 𝓝[≥] σ := mem_of_superset (Icc_mem_nhdsGE hσρ') (Icc_subset_Icc_left h0)
  have hσ' : σ ∈ Icc τ₁ ρ' := ⟨h0, hσρ'.le⟩
  exact ⟨(c1 σ hσ').mono_of_mem_nhdsWithin hn, fun j => (c2 j σ hσ').mono_of_mem_nhdsWithin hn,
    (c3 σ hσ').mono_of_mem_nhdsWithin hn⟩

/-! ### Axiom checks -/

/-- info: 'CWFlow.Hairclip.Glue.supR_compact_continuousOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms supR_compact_continuousOn

/-- info: 'CWFlow.Hairclip.Glue.contOn_ray_of_U1dV' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms contOn_ray_of_U1dV

/-- info: 'CWFlow.Hairclip.Glue.a_continuousOn_bsOfMod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms a_continuousOn_bsOfMod

/-- info: 'CWFlow.Hairclip.Glue.contOn_ray_bsOfMod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms contOn_ray_bsOfMod

/-- info: 'CWFlow.Hairclip.Glue.contLeft_ray_bsOfMod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms contLeft_ray_bsOfMod

/-- info: 'CWFlow.Hairclip.Glue.contRight_ray_bsOfMod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms contRight_ray_bsOfMod

end CWFlow.Hairclip.Glue
