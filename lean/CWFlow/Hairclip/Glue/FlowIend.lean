import CWFlow.Hairclip.Glue.EndConv
import CWFlow.Hairclip.MaxCDF
import CWFlow.Hairclip.U1.Defs

/-!
# G6a (light): `IsCDF` / `SymAbout` on the flow interval `Iend t₀ ↑Tmax`

`GAPS.md`, gap G6 (item G6a). `MaxCDF` (and C-1's `exists_maximal_from_gamma0`) export `IsCDF` and `SymAbout` only
on the intervals `Ioo 0 T`, `ofReal T < Tmax`; `U1P.modulation_bc` and its consumers (`Glue.FrameOfMod`,
`Glue.HandOffInst`, `Glue.ChartReg`) need them on `I = U1P.Iend t₀ Tend` with `Tend = ↑Tmax`.

`IsCDF` is local in time: `isOpen` + `ContDiffOn` on `I ×ˢ univ` (local by `contDiffOn_of_locally_contDiffOn`),
pointwise `reg`/`vel`, and a periodicity field quantified over *all* `t` (so it transfers from any one instance).
Hence:

* `IsCDF.mono`, `IsCDF.of_local` (restriction to an open subset; gluing from a local cover);
* `SymAbout.mono`, `SymAbout.of_local`;
* `isOpen_Iend`, `mem_Iend_of`;
* `isCDF_Iend_of_forall`, `symAbout_Iend_of_forall` (from the `Ioo 0 T` family, for `0 ≤ t₀`; one proof for finite
  `Tmax` and `Tmax = ⊤`, via the `ℝ≥0∞ → EReal` coercion);
* `flowIend_of_maxCDF`: the packaged flow-side premises of the modulation/hand-off/regularity glue.

Pure bookkeeping, no hypothesis on the trajectory.
-/

open Set Function
open scoped ContDiff ENNReal

noncomputable section

namespace CWFlow.Hairclip.Glue

open CWFlow.Curve CWFlow.Hairclip

/-! ### Locality of `IsCDF` and `SymAbout` -/

/-- **Restriction**: a curve diffusion flow on `I` is one on every open `J ⊆ I`. -/
theorem IsCDF.mono {I J : Set ℝ} {γ : ℝ × ℝ → ℂ} (h : IsCDF I γ) (hJ : IsOpen J) (hJI : J ⊆ I) :
    IsCDF J γ where
  isOpen := hJ
  smooth := h.smooth.mono (prod_mono hJI subset_rfl)
  periodic := h.periodic
  reg t ht := h.reg t (hJI ht)
  vel t ht := h.vel t (hJI ht)

/-- **Gluing**: if every point of the open set `J` lies in some `I` on which `γ` is a curve diffusion flow (and `γ` is
`2π`-periodic in `θ`), then `γ` is a curve diffusion flow on `J`. -/
theorem IsCDF.of_local {J : Set ℝ} {γ : ℝ × ℝ → ℂ} (hJ : IsOpen J)
    (hper : ∀ t θ, γ (t, θ + 2 * Real.pi) = γ (t, θ))
    (hloc : ∀ t ∈ J, ∃ I : Set ℝ, IsCDF I γ ∧ t ∈ I) : IsCDF J γ where
  isOpen := hJ
  smooth := by
    refine contDiffOn_of_locally_contDiffOn fun q hq => ?_
    obtain ⟨I, hI, hqI⟩ := hloc q.1 hq.1
    exact ⟨I ×ˢ univ, hI.isOpen.prod isOpen_univ, ⟨hqI, mem_univ _⟩,
      hI.smooth.mono inter_subset_right⟩
  periodic := hper
  reg t ht := by
    obtain ⟨I, hI, htI⟩ := hloc t ht
    exact hI.reg t htI
  vel t ht := by
    obtain ⟨I, hI, htI⟩ := hloc t ht
    exact hI.vel t htI

theorem SymAbout.mono {I J : Set ℝ} {γ : ℝ × ℝ → ℂ} {θtip : ℝ} (h : U1.SymAbout I γ θtip) (hJI : J ⊆ I) :
    U1.SymAbout J γ θtip :=
  fun s hs θ => h s (hJI hs) θ

theorem SymAbout.of_local {J : Set ℝ} {γ : ℝ × ℝ → ℂ} {θtip : ℝ}
    (hloc : ∀ t ∈ J, ∃ I : Set ℝ, U1.SymAbout I γ θtip ∧ t ∈ I) : U1.SymAbout J γ θtip := by
  intro s hs θ
  obtain ⟨I, hI, hsI⟩ := hloc s hs
  exact hI s hsI θ

/-! ### The flow interval `Iend t₀ ↑Tmax` -/

theorem isOpen_Iend (t₀ : ℝ) (Tend : EReal) : IsOpen (U1P.Iend t₀ Tend) := by
  show IsOpen ({t : ℝ | t₀ < t} ∩ {t : ℝ | (t : EReal) < Tend})
  exact (isOpen_lt continuous_const continuous_id).inter (isOpen_lt continuous_coe_real_ereal continuous_const)

/-- `t₁ ∈ Iend t₀ ↑Tmax` from `t₀ < t₁ < Tmax`, `0 ≤ t₀`. -/
theorem mem_Iend_of {t₀ t₁ : ℝ} {Tmax : ℝ≥0∞} (ht₀ : 0 ≤ t₀) (h01 : t₀ < t₁) (h1 : ENNReal.ofReal t₁ < Tmax) :
    t₁ ∈ U1P.Iend t₀ (Tmax : EReal) :=
  (mem_Iend_coe_ennreal_iff ht₀).2 ⟨h01, h1⟩

/-- Every point of `Iend t₀ ↑Tmax` (`0 ≤ t₀`) lies in some `Ioo 0 T` with `0 < T`, `ofReal T < Tmax`. -/
theorem exists_Ioo_of_mem_Iend {t₀ t : ℝ} {Tmax : ℝ≥0∞} (ht₀ : 0 ≤ t₀) (ht : t ∈ U1P.Iend t₀ (Tmax : EReal)) :
    ∃ T : ℝ, 0 < T ∧ ENNReal.ofReal T < Tmax ∧ t ∈ Ioo 0 T := by
  obtain ⟨h0t, htT⟩ := (mem_Iend_coe_ennreal_iff ht₀).1 ht
  obtain ⟨r, htr, hr⟩ := exists_real_btwn_ofReal htT
  have h0 : 0 < t := ht₀.trans_lt h0t
  exact ⟨r, h0.trans htr, hr, h0, htr⟩

/-- **`IsCDF` on `Iend t₀ ↑Tmax`** from the `Ioo 0 T` family (`0 < Tmax` only supplies periodicity). Covers finite
`Tmax` and `Tmax = ⊤`. -/
theorem isCDF_Iend_of_forall {γ : ℝ × ℝ → ℂ} {Tmax : ℝ≥0∞} (hpos : 0 < Tmax)
    (hcdf : ∀ T : ℝ, 0 < T → ENNReal.ofReal T < Tmax → IsCDF (Ioo 0 T) γ) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    IsCDF (U1P.Iend t₀ (Tmax : EReal)) γ := by
  obtain ⟨T, hT, hTT⟩ := exists_real_btwn_ofReal (t := 0) (by rwa [ENNReal.ofReal_zero])
  refine IsCDF.of_local (isOpen_Iend _ _) (hcdf T hT hTT).periodic fun t ht => ?_
  obtain ⟨r, hr, hrT, htr⟩ := exists_Ioo_of_mem_Iend ht₀ ht
  exact ⟨_, hcdf r hr hrT, htr⟩

/-- **`SymAbout` on `Iend t₀ ↑Tmax`** from the `Ioo 0 T` family. -/
theorem symAbout_Iend_of_forall {γ : ℝ × ℝ → ℂ} {Tmax : ℝ≥0∞} {θtip : ℝ}
    (hsym : ∀ T : ℝ, 0 < T → ENNReal.ofReal T < Tmax → U1.SymAbout (Ioo 0 T) γ θtip) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    U1.SymAbout (U1P.Iend t₀ (Tmax : EReal)) γ θtip := by
  refine SymAbout.of_local fun t ht => ?_
  obtain ⟨r, hr, hrT, htr⟩ := exists_Ioo_of_mem_Iend ht₀ ht
  exact ⟨_, hsym r hr hrT, htr⟩

/-- **Flow-side premises, packaged.** For a `MaxCDF` flow with `0 < Tmax` that is symmetric about `θtip` on every
`Ioo 0 T`, and `Tend = ↑Tmax`, `0 ≤ t₀`: `IsCDF I γ`, `SymAbout I γ θtip` for `I = Iend t₀ Tend`, and
`t₁ ∈ I` whenever `t₀ < t₁`, `ofReal t₁ < Tmax`. These are exactly the `hγ`, `hsym`, `ht`/`t₁ ∈ I`, `hT`
premises of `exists_bsOfMod`, `p2cEnd_bsOfMod`, `exists_bsOfHandOff`, `mem_OMod_of_handOff`, `smooth_input_bsOfMod`
and the `*_flow` lemmas of `ChartReg`. -/
theorem flowIend_of_maxCDF {γ : ℝ × ℝ → ℂ} {Tmax : ℝ≥0∞} {θtip : ℝ} (hγ : MaxCDF Tmax γ) (hpos : 0 < Tmax)
    (hsym : ∀ T : ℝ, 0 < T → ENNReal.ofReal T < Tmax → U1.SymAbout (Ioo 0 T) γ θtip)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) {Tend : EReal} (hT : Tend = (Tmax : EReal)) :
    IsCDF (U1P.Iend t₀ Tend) γ ∧ U1.SymAbout (U1P.Iend t₀ Tend) γ θtip ∧
      (∀ t₁ : ℝ, t₀ < t₁ → ENNReal.ofReal t₁ < Tmax → t₁ ∈ U1P.Iend t₀ Tend) := by
  subst hT
  exact ⟨isCDF_Iend_of_forall hpos (fun T hT hTT => hγ.isCDF_of_lt hT hTT) ht₀,
    symAbout_Iend_of_forall hsym ht₀, fun t₁ h01 h1 => mem_Iend_of ht₀ h01 h1⟩

/-! ## Axiom audit -/

/-- info: 'CWFlow.Hairclip.Glue.IsCDF.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IsCDF.mono

/-- info: 'CWFlow.Hairclip.Glue.IsCDF.of_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IsCDF.of_local

/-- info: 'CWFlow.Hairclip.Glue.isCDF_Iend_of_forall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms isCDF_Iend_of_forall

/-- info: 'CWFlow.Hairclip.Glue.symAbout_Iend_of_forall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms symAbout_Iend_of_forall

/-- info: 'CWFlow.Hairclip.Glue.flowIend_of_maxCDF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms flowIend_of_maxCDF

end CWFlow.Hairclip.Glue
