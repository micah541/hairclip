import CWFlow.Hairclip.Glue.A3Seg
import CWFlow.Hairclip.Glue.ModHypRep
import CWFlow.Hairclip.HJW.Bridge

/-!
# A4: `hjw` wired into `improve` by a nested first touch; the assembled `improve_statement` for `bsCanon`

Track A4 of `TAKEOVER` (review `R_A/REVIEW_A.md`, findings F-1, F-6). Records `writeup/lean_wp/TAKEOVER/A4/`.

## F-1: the nested first touch inside the `.b2*` proof
`improve_b2_bsCanon` (`Glue/A3Improve.lean`) asks for the gap fields `hjw_int`, `hjw` of `SAHypT` at every `σ` with
`BS(σ)`. Their producer `HJW.hjw_bsCanon` needs the BeBox row `Be0` (`|w′| ≤ 0.0153` on `[34.25, 60]`) on the window,
which `BS(σ)` does not give (B1c gives `0.0153 + 1.1·10⁻⁵`). Under `BS(σ)` (constants `bsConsts A15 τ₁ K₀`) let
`q := beQ` on `[τ₁, σ]`:
1. *Improvement.* If `q ≤ 1` on `[τ₁, t]`: `MemOthers` (from `BS`), `Jet810` (from B1(b) and the barrier peak,
   `jet810_bsCanon`) and `Be0` hold on `[τ₁, t]`, so `TrajObligationJB` + `HJWCert` give `hjw_int`, `hjw` at `t`
   (`HJW.hjw_bsCanon`, with `interp` at `m = 1` from `A3.interp_bsCanon` and B1(a,b) from `BS`); with the other gap
   fields at `t` (premises, from `BS(t)` only) this is `SAHypT` at `t`; Theorem A gives `.b2core ≤ 0.6` on `[τ₁, t]`
   (`b2_of_SAHypT_bsCanon`), and the crude transfer `Traj.be0_window_bsOfMod` gives `q ≤ 0.6 + 10⁻³` there.
2. *Base.* At `t = τ₁` the two H-J-W fields are trivial (`HJW.hjw_int_degenerate`, `HJW.hjw_degenerate`), so step 1's
   tail gives `q(τ₁) ≤ 0.601`.
3. `Traj.first_touch_real` with the continuity `Traj.contOn_beQ_bsOfMod` gives `q ≤ 1` on `[τ₁, σ]`, hence `SAHypT`
   at `σ` (**`saHypT_bsCanon_wired`**).
Not circular: `improve` here uses `TrajObligationJB` (whose antecedent contains `Be0`), never `TrajObligation`,
`TrajObligationJ` or `improve`; `Traj.trajObligationJ_of_be` derives `TrajObligationJ` from `TrajObligationJB` and
`improve`.

## F-6: `_A15` wrappers and the assembled theorem
* `improve_b2_bsCanon_A15`, `improve_b3bc_bsCanon_A15`: production constants `K = bsConsts A15 τ₁ K₀`, with the
  numeric premises on `K₀` (`Eh = Ê^disp`, `C0`, `C1`, `B̂`).
* **`improve_bsCanon_hair`**: `improve_statement` at `bsCanon`, `K = bsConsts A15 τ₁ hairK`, `τ_mod = toWithTop τm`
  (the form `Glue.endgame_handOff'''` consumes), by cases on the index. The remaining premises, named plainly:
  - `hUc : LemmaU.uCrude_statement NumU …` and `hNum : NumU` (Prop. U, track U; `NumU` is a free `Prop`);
  - `hZ3 : zoneIIIBox_input`, `hRN : rampNorms_input` at every `σ ≥ τ₁` with `BS(σ)` (D5a);
  - `hD5 : SAGapsD5a` at every `σ ≥ τ₁` with `BS(σ)`: the zone-III part of `SAHypT.box_seg` and `SAHypT.box_out`
    (D5a);
  - `hO : OuterAt … N2supR2` at every `σ ≥ τ₁` with `BS(σ)`: `SAHypT.outer` (Lemma N);
  - `hJB : TrajObligationJB … A15 totS` (open via `FluxObligation`, `Traj.trajObligationJB_bsCanon`);
  - certificates: `HJWCert`, `NumD1`, `NumD1L2`, `DProfFacts D`, `DProfFactsC (−σ_tip) D` (record
    `dProfFactsC_lits` below), and those already on the endgame list (`Num.TipS`, `ArmRampS`, `ArmCoreS`, `TipEncl`,
    `NumEIW`, `ChartNum`, `E02Num`, `NumSpectral`, `ModHairNum2`);
  - flow/hand-off data: `hγ`, `hsym`, `hτm`, `hsol`, `hP`, `H`.
  The former open fields `hjw_int`, `hjw` are gone (produced).

No sorry/admit/axiom/native_decide; no new fixed-number fact (the arithmetic `0.6·0.0153 + 1.1·10⁻⁵ ≤ 0.601·0.0153` is
checked by `linarith`).
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.Glue.A4

open CWFlow.Curve CWFlow.Hairclip Step3 U1 U1P M1 EIS E02S Glue Traj Glue.A3

/-! ### The gap fields that stay open -/

/-- **The D5a part of the `SAHypT` gap fields**: the zone-III part of `box_seg` (verbatim `SAGapsZ3.seg3`) and
`box_out` (verbatim). -/
structure SAGapsD5a (B : BSData) (τ' : ℝ) : Prop where
  seg3 : ∀ τ ∈ Icc B.τ₁ τ', ∀ y ∈ Icc (60 : ℝ) 350, rChi * B.lam1 ≤ B.lam τ * y →
    SA.BoxAt B (3 / 20) (13 / 25) (161 / 1000) (61 / 100) τ y
  box_out : ∀ τ ∈ Icc B.τ₁ τ', ∀ y ∈ Icc (350 : ℝ) 700, SA.BoxAt B (1 / 2) 1 (331 / 500) (1166 / 1000) τ y

/-- **The Lemma N part of the `SAHypT` gap fields** (verbatim `SAHypT.outer`). -/
def OuterAt (B : BSData) (τ' : ℝ) (N2 : Fin 3 → ℝ) : Prop :=
  ∀ τ ∈ Icc B.τ₁ τ', ∀ k : Fin 3, SA.outerL2 (B.vA τ) k ≤ N2 k

/-- `SAGapsZ3` from the D5a part, the Lemma N part and the two H-J-W fields. -/
theorem sAGapsZ3_of {Ds : SlowData} {B : BSData} {τ' : ℝ} {N2 : Fin 3 → ℝ} (h : SAGapsD5a B τ')
    (ho : OuterAt B τ' N2)
    (hI : ∀ m ∈ ({0, 1, 2, 4} : Finset ℕ), IntervalIntegrable (fun τ => VSq (B.w Ds τ) m) volume B.τ₁ τ')
    (hj : ∀ m ∈ ({0, 1, 2, 4} : Finset ℕ), ∀ τa T : ℝ, SA.Window B.τ₁ τ' τa T →
      ∫ τ in τa..τa + T, VSq (B.w Ds τ) m ≤ SA.Jm m * (1 + SA.kappaJ) + SA.sm m * T) :
    SAGapsZ3 Ds B τ' N2 :=
  ⟨h.seg3, h.box_out, ho, hI, hj⟩

/-- The members other than B1(a,b) at `τ` from all members. -/
theorem memOthers_of_mem {S : Shrinker} {D : SlowData} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ} {B : BSData} {K : BSConsts}
    {τ : ℝ} (h : Step3.Mem S D γ θ₀ B K τ) : Cells.MemOthers S D γ θ₀ B K τ :=
  ⟨h.1, h.2.1, h.2.2.1⟩

/-! ### Record: the literals of the premise `DProfFactsC (−σ_tip) D` -/

/-- **The literals of `DProfFactsC (−σ_tip) D`** (`SAD1/ChartTrue.lean`; review R_A check (2), F-6). The certificate
`step4/p2/v33/b0_dprof.py` evaluates `d = α(ψ̂₃′(x) − 1.3056 y^p) + α²ĥ₂′(x)` at `x = y − σ_tip` (the true reading
`c = −σ_tip`) with the weight `W(y + X0)`, `X0 = 2.2490776515 ∪ (−σ_tip)` (both readings); the ramp end slivers
`[14 − 2⁻¹⁹, 14] ∪ [28, 28 + 2⁻¹⁹]` come from `n1_chart.py` `dsliver` (`X = S − σ_tip`, same weight union), checked A4.
@cert file=s1spec/step4/p2/out_v33/b0_dprof.json key=at_alpha_1.sup_14_28.0 raw=9.071541685952166e-06 lit=9.071541685952167e-6 dir=up kind=c ; file=s1spec/writeup/lemmaU/bulk/fix13_v37chain/n1/out/n1_chart_fin13v4c.json key=dB0_slivers.sup.0 raw=9.070984694672496e-06 lit=9.071541685952167e-6 dir=up kind=c ; file=s1spec/step4/p2/out_v33/b0_dprof.json key=at_alpha_1.sup_14_28.1 raw=1.8209322911342113e-05 lit=1.820932291134212e-5 dir=up kind=c ; file=s1spec/writeup/lemmaU/bulk/fix13_v37chain/n1/out/n1_chart_fin13v4c.json key=dB0_slivers.sup.1 raw=1.8208730589873913e-05 lit=1.820932291134212e-5 dir=up kind=c ; file=s1spec/step4/p2/out_v33/b0_dprof.json key=at_alpha_1.sup_14_28.2 raw=3.685604142518327e-05 lit=3.685604142518328e-5 dir=up kind=c ; file=s1spec/writeup/lemmaU/bulk/fix13_v37chain/n1/out/n1_chart_fin13v4c.json key=dB0_slivers.sup.2 raw=3.6855333396751936e-05 lit=3.685604142518328e-5 dir=up kind=c ; file=s1spec/step4/p2/out_v33/b0_dprof.json key=at_alpha_1.sup_14_28.3 raw=7.495861030065215e-05 lit=7.495861030065215e-5 dir=up kind=c ; file=s1spec/writeup/lemmaU/bulk/fix13_v37chain/n1/out/n1_chart_fin13v4c.json key=dB0_slivers.sup.3 raw=7.495688878187949e-05 lit=7.495861030065215e-5 dir=up kind=c ; file=s1spec/step4/p2/out_v33/b0_dprof.json key=at_alpha_1.sup_28_60.0 raw=4.222461018298487e-05 lit=4.222461018298487e-5 dir=up kind=c ; file=s1spec/step4/p2/out_v33/b0_dprof.json key=at_alpha_1.sup_28_60.1 raw=8.557312384026056e-05 lit=8.557312384026056e-5 dir=up kind=c ; file=s1spec/step4/p2/out_v33/b0_dprof.json key=at_alpha_1.sup_28_60.2 raw=0.00017420989036519714 lit=0.0001742098903651972 dir=up kind=c ; file=s1spec/step4/p2/out_v33/b0_dprof.json key=at_alpha_1.sup_28_60.3 raw=0.0003556408340485946 lit=0.0003556408340485947 dir=up kind=c ; file=s1spec/step4/p2/out_v33/b0_dprof.json key=at_alpha_1.W_ramp_14_28.0 raw=1.2335110260275994e-15 lit=1.2335110260276e-15 dir=up kind=c ; file=s1spec/step4/p2/out_v33/b0_dprof.json key=at_alpha_1.W_ramp_14_28.1 raw=1.2093817560408895e-17 lit=1.20938175604089e-17 dir=up kind=c ; file=s1spec/step4/p2/out_v33/b0_dprof.json key=at_alpha_1.W_ramp_14_28.2 raw=3.16995008999477e-19 lit=3.16995008999477e-19 dir=up kind=c ; file=s1spec/step4/p2/out_v33/b0_dprof.json key=at_alpha_1.W_ramp_14_28.3 raw=1.688425549333659e-20 lit=1.68842554933366e-20 dir=up kind=c ; file=s1spec/writeup/lemmaU/bulk/fix13_v37chain/n1/out/n1_chart_fin13v4c.json key=dB0_slivers.W.0 raw=3.2821366389934516e-22 lit=3.282136638993452e-22 dir=up kind=c ; file=s1spec/writeup/lemmaU/bulk/fix13_v37chain/n1/out/n1_chart_fin13v4c.json key=dB0_slivers.W.1 raw=3.759771677011874e-24 lit=3.759771677011875e-24 dir=up kind=c ; file=s1spec/writeup/lemmaU/bulk/fix13_v37chain/n1/out/n1_chart_fin13v4c.json key=dB0_slivers.W.2 raw=1.6050000447307436e-26 lit=1.605000044730744e-26 dir=up kind=c ; file=s1spec/writeup/lemmaU/bulk/fix13_v37chain/n1/out/n1_chart_fin13v4c.json key=dB0_slivers.W.3 raw=9.723853581648512e-31 lit=9.723853581648512e-31 dir=up kind=c -/
theorem dProfFactsC_lits :
    SA.dRamp = ![9.071541685952167e-6, 1.820932291134212e-5, 3.685604142518328e-5, 7.495861030065215e-5] ∧
    SA.dCore = ![4.222461018298487e-5, 8.557312384026056e-5, 0.0001742098903651972, 0.0003556408340485947] ∧
    SA.dWram = ![1.2335110260276e-15 + 3.282136638993452e-22, 1.20938175604089e-17 + 3.759771677011875e-24,
      3.16995008999477e-19 + 1.605000044730744e-26, 1.68842554933366e-20 + 9.723853581648512e-31] :=
  ⟨rfl, rfl, rfl⟩

/-! ### `bsCanon`: one-time pieces under `BS` -/

section canon

variable {S : Shrinker} {D : SlowData6} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θtip τ₁ : ℝ} {τm : EReal}
  {P : ℝ → P4} {u θ h ϑ : ℝ → ℝ} {θend : ℝ}

variable (hτm : (τ₁ : EReal) < τm)
  (hsol : ∀ τ : ℝ, τ₁ ≤ τ → (τ : EReal) < τm →
    P τ ∈ OMod S D.toSlowData I γ θtip ∧
      HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Ici τ₁) τ)

include hτm hsol in
/-- **`Jet810` on `[τ₁, σ]` under `BS(σ)`**: B1(b) and the barrier peak give `Λ ≤ peak²`, and
`B1cPeak.jet810_of_peak` at the regular representative (`Traj.hrep_bsCanon`). -/
theorem jet810_bsCanon (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip) (htip : SigmaTipBox S)
    (hNE : NumEIW S eiC) {K : BSConsts} (hLP : LbarPeakK K τ₁) {σ : ℝ} (hσ : (σ : WithTop ℝ) < toWithTop τm)
    (hBS : Step3.BS S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) K σ) :
    ∀ τ ∈ Icc τ₁ σ, Jet810 ((bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).w D.toSlowData τ) := by
  intro τ hτ
  obtain ⟨Bk, wb, hr, hT, hEq⟩ := hrep_bsCanon (D := D) (u := u) (θ := θ) (h := h) (ϑ := ϑ) (θend := θend)
    hγ hsym hτ.1 (hsol_window (D := D) hτm hsol hσ τ hτ).1 (hBS τ hτ).1.1
  exact B1cPeak.jet810_of_peak hNE htip hr hT hEq
    ((ModSharp.lam_rep htip hEq).trans_le (lamPeak_bsCanon hLP hBS τ hτ))

include hτm hsol in
/-- **The `.b2E`, `.b2core` rows on `[τ₁, t]` from `SAHypT` at `t`** (`bsCanon`, `BS(t)`; the body of
`A3.improve_b2_bsCanon` with `SAHypT` given). -/
theorem b2_of_SAHypT_bsCanon (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip)
    (hN : Hairclip.Num.TipS S) (hR : ArmRampS S) (hTE : SA.D1.TR.TipEncl S) (hW : NumEIW S eiC)
    (hCN : TipRay.ChartNum S D.toSlowData)
    (hDP : SA.DProfFacts D.toSlowData) (hND1 : SA.D1.NumD1.NumD1) (hND2 : SA.D1.NumD1L2.NumD1L2)
    {P₁ : FramePt} (hP : toFP (P τ₁) = P₁) (H : HandOffWith S D.toSlowData γ θtip P₁ u θ h ϑ θend)
    {K : BSConsts} (hLP : LbarPeakK K τ₁) (hAB : ∀ τ : ℝ, τ₁ ≤ τ → K.alphaBar τ ≤ alpha1)
    (hKE : ∀ j : Fin 3, K.Eh j = SA.EhdispR j)
    {t : ℝ} (ht : (t : WithTop ℝ) < toWithTop τm)
    (hBS : Step3.BS S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) K t)
    (hH : SA.D1.SAHypT S D.toSlowData (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) t SA.N2supR2) :
    ∀ τ ∈ Icc (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).τ₁ t,
      (∀ j : Fin 3, bsQ S D.toSlowData (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) (.b2E j) τ ≤
        bsC' K (.b2E j)) ∧
      bsQ S D.toSlowData (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) .b2core τ ≤ bsC' K .b2core := by
  obtain ⟨h14, h60⟩ := h2_h2f_bsCanon (S := S) (D := D) (γ := γ) (θtip := θtip) (τ₁ := τ₁) (P := P) (u := u)
    (θ := θ) (h := h) (ϑ := ϑ) (θend := θend) hP H
  exact improve_b2_of_SAHypT (SA.D1.SA_theorem_holdsT hND1 hND2) hH SA.N2supR2_nonneg (fun _ => le_rfl) h14 h60 hDP
    (fun j => (hKE j).ge) (fun τ' hτ' => ymax_win hτm hsol ht hBS hτ')
    (coreChartT_bsCanon_all hτm hsol hγ hsym hN hR hTE hW hCN hLP hAB ht hBS)

include hτm hsol in
/-- **`beQ ≤ 0.601` on `[τ₁, t]` from `SAHypT` at `t`**: `.b2core ≤ 0.6` (row `s0` at level `0.6`) and the crude
level-0 transfer `Traj.be0_window_bsOfMod` (`|w′| ≤ 0.6·0.0153 + 1.1·10⁻⁵ ≤ 0.601·0.0153`). -/
theorem beQ_le_of_SAHypT_bsCanon (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip)
    (hN : Hairclip.Num.TipS S) (hR : ArmRampS S) (hCo : ArmCoreS S) (hTE : SA.D1.TR.TipEncl S) (hW : NumEIW S eiC)
    (hCN : TipRay.ChartNum S D.toSlowData)
    (hDP : SA.DProfFacts D.toSlowData) (hND1 : SA.D1.NumD1.NumD1) (hND2 : SA.D1.NumD1L2.NumD1L2)
    {P₁ : FramePt} (hP : toFP (P τ₁) = P₁) (H : HandOffWith S D.toSlowData γ θtip P₁ u θ h ϑ θend)
    {K : BSConsts} (hLP : LbarPeakK K τ₁) (hAB : ∀ τ : ℝ, τ₁ ≤ τ → K.alphaBar τ ≤ alpha1)
    (hKE : ∀ j : Fin 3, K.Eh j = SA.EhdispR j)
    {t : ℝ} (ht : (t : WithTop ℝ) < toWithTop τm)
    (hBS : Step3.BS S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) K t)
    (hH : SA.D1.SAHypT S D.toSlowData (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) t SA.N2supR2) :
    ∀ τ ∈ Icc τ₁ t,
      beQ D.toSlowData (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) τ ≤ 0.601 := by
  set B := bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend with hBdef
  have hrows := b2_of_SAHypT_bsCanon hτm hsol hγ hsym hN hR hTE hW hCN hDP hND1 hND2 hP H hLP hAB hKE ht hBS hH
  intro τ hτ
  have hq : qB2core D.toSlowData B τ ≤ 0.6 := (hrows τ hτ).2
  unfold qB2core at hq
  have h1 := (le_max_left _ _).trans hq
  rw [supR_le_iff (by norm_num) (by norm_num)] at h1
  have hs0 : ∀ y ∈ Icc (28 : ℝ) 60, ∀ y' ∈ Icc (28 : ℝ) 60,
      |B.vA τ y| + |dProf D.toSlowData (B.alpha τ) y'| ≤ 0.6 * 0.0153 := by
    intro y hy y' hy'
    have := h1 (y, y') ⟨hy, hy'⟩
    rwa [div_le_iff₀ (by norm_num)] at this
  have hτt : (τ : WithTop ℝ) < toWithTop τm := lt_of_le_of_lt (WithTop.coe_le_coe.2 hτ.2) ht
  have hb := be0_window_bsOfMod S hN hR hCo hγ hτ.1 (hsol_window (D := D) hτm hsol hτt)
    (fun τ' hτ' => memOthers_of_mem (hBS τ' ⟨hτ'.1, hτ'.2.trans hτ.2⟩)) hs0
  have hb' : ∀ x ∈ Icc (34.25 : ℝ) 60, |wD1 (B.w D.toSlowData τ) x| ≤ 0.6 * 0.0153 + 1.1e-5 := hb
  exact beQw_le_of (by norm_num) (by norm_num) fun x hx => by linarith [hb' x hx]

include hτm hsol in
/-- **F-1: `SAHypT` for `bsCanon` under `BS(σ)` with the H-J-W fields produced** (nested first touch on `beQ`;
module docstring). Constants `K = bsConsts A15 τ₁ K₀` with `K₀.Eh = Ê^disp`. Gap premises left: the D5a part
`hD5` and the Lemma N part `hO`, each at every `σ ≥ τ₁` with `BS(σ)`; certificates `HJWCert`, `NumD1`, `NumD1L2`,
`DProfFacts`, `DProfFactsC (−σ_tip)`; the trajectory obligation `TrajObligationJB`. -/
theorem saHypT_bsCanon_wired (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip)
    (hN : Hairclip.Num.TipS S) (hR : ArmRampS S) (hCo : ArmCoreS S) (hTE : SA.D1.TR.TipEncl S) (hW : NumEIW S eiC)
    (hCN : TipRay.ChartNum S D.toSlowData) (hDPC : SA.D1.TR.DProfFactsC (-S.sigmaTip) D.toSlowData)
    (hDP : SA.DProfFacts D.toSlowData) (hND1 : SA.D1.NumD1.NumD1) (hND2 : SA.D1.NumD1L2.NumD1L2)
    (hE02 : E02Num S D.toSlowData e02C) (hSpec : NumSpectral S D.toSlowData e02C)
    {Bf : Finset ℝ} (hMH : ModM.ModHairNum2 S D.toSlowData (BU1 S) Bf)
    {P₁ : FramePt} (hP : toFP (P τ₁) = P₁) (H : HandOffWith S D.toSlowData γ θtip P₁ u θ h ϑ θend)
    (hC : HJW.HJWCert) {K₀ : BSConsts} (hKE : ∀ j : Fin 3, K₀.Eh j = SA.EhdispR j)
    (hJB : TrajObligationJB S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) K₀
      (toWithTop τm) Cells.A15.table Cells.totS)
    (hD5 : ∀ σ : ℝ, (σ : WithTop ℝ) < toWithTop τm → τ₁ ≤ σ →
      Step3.BS S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend)
        (Cells.bsConsts Cells.A15.table τ₁ K₀) σ →
      SAGapsD5a (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) σ)
    (hO : ∀ σ : ℝ, (σ : WithTop ℝ) < toWithTop τm → τ₁ ≤ σ →
      Step3.BS S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend)
        (Cells.bsConsts Cells.A15.table τ₁ K₀) σ →
      OuterAt (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) σ SA.N2supR2) :
    ∀ σ : ℝ, (σ : WithTop ℝ) < toWithTop τm → τ₁ ≤ σ →
      Step3.BS S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend)
        (Cells.bsConsts Cells.A15.table τ₁ K₀) σ →
      SA.D1.SAHypT S D.toSlowData (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) σ SA.N2supR2 := by
  intro σ hσ hle hBS
  set B := bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend with hBdef
  set K := Cells.bsConsts Cells.A15.table τ₁ K₀ with hKdef
  have htip : SigmaTipBox S := SA.D1.TR.tipEncl_bounds hTE
  have hLP : LbarPeakK K τ₁ := lbarPeakK_bsConsts lbarPeak_A15 τ₁ K₀
  have hAB : ∀ τ : ℝ, τ₁ ≤ τ → K.alphaBar τ ≤ alpha1 := fun τ hτ => abar_A15_le_alpha1 τ₁ τ hτ
  have hKE' : ∀ j : Fin 3, K.Eh j = SA.EhdispR j := hKE
  have hlt : ∀ t, t ≤ σ → (t : WithTop ℝ) < toWithTop τm := fun t ht =>
    lt_of_le_of_lt (WithTop.coe_le_coe.2 ht) hσ
  have hBSt : ∀ t ∈ Icc τ₁ σ, Step3.BS S D.toSlowData γ θtip B K t := fun t ht τ hτ =>
    hBS τ ⟨hτ.1, hτ.2.trans ht.2⟩
  -- `SAHypT` at `t` from the two H-J-W fields at `t`
  have hHt : ∀ t ∈ Icc τ₁ σ,
      (∀ m ∈ ({0, 1, 2, 4} : Finset ℕ), IntervalIntegrable (fun τ => VSq (B.w D.toSlowData τ) m) volume B.τ₁ t) →
      (∀ m ∈ ({0, 1, 2, 4} : Finset ℕ), ∀ τa T : ℝ, SA.Window B.τ₁ t τa T →
        ∫ τ in τa..τa + T, VSq (B.w D.toSlowData τ) m ≤ SA.Jm m * (1 + SA.kappaJ) + SA.sm m * T) →
      SA.D1.SAHypT S D.toSlowData B t SA.N2supR2 := by
    intro t ht hI hj
    have hG : SAGapsZ3 D.toSlowData B t SA.N2supR2 :=
      sAGapsZ3_of (hD5 t (hlt t ht.2) ht.1 (hBSt t ht)) (hO t (hlt t ht.2) ht.1 (hBSt t ht)) hI hj
    exact saHypT_bsCanon_gaps hτm hsol hγ hsym hN hR hTE hW hCN hDPC hE02 hSpec hMH hP H hLP hAB hKE' ht.1
      (hlt t ht.2) (hBSt t ht)
      (sAGaps_of_Z3 hτm hsol hγ hsym hN htip hW hE02 hSpec hMH hP H hLP hAB ht.1 (hlt t ht.2) (hBSt t ht) hG)
  -- improvement step: `SAHypT` at `t` ⇒ `beQ ≤ 0.601` on `[τ₁, t]`
  have hbe : ∀ t ∈ Icc τ₁ σ, SA.D1.SAHypT S D.toSlowData B t SA.N2supR2 →
      ∀ τ ∈ Icc τ₁ t, beQ D.toSlowData B τ ≤ 0.601 := fun t ht hH =>
    beQ_le_of_SAHypT_bsCanon hτm hsol hγ hsym hN hR hCo hTE hW hCN hDP hND1 hND2 hP H hLP hAB hKE'
      (hlt t ht.2) (hBSt t ht) hH
  -- `beQ ≤ 1` on `[τ₁, t]` ⇒ the H-J-W fields at `t` ⇒ `SAHypT` at `t`
  have hjwT : ∀ t ∈ Icc τ₁ σ, (∀ τ ∈ Icc τ₁ t, beQ D.toSlowData B τ ≤ 1) →
      SA.D1.SAHypT S D.toSlowData B t SA.N2supR2 := by
    intro t ht hq
    have hJ := jet810_bsCanon hτm hsol hγ hsym htip hW hLP (hlt t ht.2) (hBSt t ht)
    obtain ⟨hI, hj⟩ := HJW.hjw_bsCanon hC hγ hsym htip hτm hsol hJB ht.1 (hlt t ht.2)
      (fun τ hτ => ⟨memOthers_of_mem (hBSt t ht τ hτ), hJ τ hτ, beQw_le_one_iff.1 (hq τ hτ)⟩)
      (fun τ hτ => (hBSt t ht τ hτ).2.2.2)
      (fun τ hτ => interp_bsCanon hτm hsol hγ hsym htip hW (hlt t ht.2) (hBSt t ht) τ hτ 1 (by simp))
    exact hHt t ht hI hj
  -- base: `t = τ₁`, both H-J-W fields trivial
  have h1mem : τ₁ ∈ Icc τ₁ σ := ⟨le_rfl, hle⟩
  have hH1 : SA.D1.SAHypT S D.toSlowData B τ₁ SA.N2supR2 :=
    hHt τ₁ h1mem (HJW.hjw_int_degenerate (D := D.toSlowData) (B := B)) (HJW.hjw_degenerate (D := D.toSlowData) (B := B))
  have h0 : beQ D.toSlowData B τ₁ ≤ 0.601 := hbe τ₁ h1mem hH1 τ₁ ⟨le_rfl, le_rfl⟩
  have hcont : ContinuousOn (beQ D.toSlowData B) (Icc τ₁ σ) :=
    contOn_beQ_bsOfMod S D I γ θtip hγ hsym htip τ₁ σ P (hsol_window (D := D) hτm hsol hσ)
      fun τ hτ => (hBS τ hτ).1.1
  have hall := first_touch_real (by norm_num : (0.601 : ℝ) < 1) hcont (lt_of_le_of_lt h0 (by norm_num))
    fun t ht hq => hbe t ht (hjwT t ht hq)
  exact hjwT σ ⟨hle, le_rfl⟩ hall

/-! ### F-6: the `_A15` wrappers -/

include hτm hsol in
/-- **Improve's `.b2E`, `.b2core` at the production constants** `K = bsConsts A15 τ₁ K₀` (`K₀.Eh = Ê^disp`), every
`σ < τ_mod` (incl. `σ = τ₁`), with `hjw_int`, `hjw` produced (`saHypT_bsCanon_wired`). -/
theorem improve_b2_bsCanon_A15 (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip)
    (hN : Hairclip.Num.TipS S) (hR : ArmRampS S) (hCo : ArmCoreS S) (hTE : SA.D1.TR.TipEncl S) (hW : NumEIW S eiC)
    (hCN : TipRay.ChartNum S D.toSlowData) (hDPC : SA.D1.TR.DProfFactsC (-S.sigmaTip) D.toSlowData)
    (hDP : SA.DProfFacts D.toSlowData) (hND1 : SA.D1.NumD1.NumD1) (hND2 : SA.D1.NumD1L2.NumD1L2)
    (hE02 : E02Num S D.toSlowData e02C) (hSpec : NumSpectral S D.toSlowData e02C)
    {Bf : Finset ℝ} (hMH : ModM.ModHairNum2 S D.toSlowData (BU1 S) Bf)
    {P₁ : FramePt} (hP : toFP (P τ₁) = P₁) (H : HandOffWith S D.toSlowData γ θtip P₁ u θ h ϑ θend)
    (hC : HJW.HJWCert) {K₀ : BSConsts} (hKE : ∀ j : Fin 3, K₀.Eh j = SA.EhdispR j)
    (hJB : TrajObligationJB S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) K₀
      (toWithTop τm) Cells.A15.table Cells.totS)
    (hD5 : ∀ σ : ℝ, (σ : WithTop ℝ) < toWithTop τm → τ₁ ≤ σ →
      Step3.BS S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend)
        (Cells.bsConsts Cells.A15.table τ₁ K₀) σ →
      SAGapsD5a (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) σ)
    (hO : ∀ σ : ℝ, (σ : WithTop ℝ) < toWithTop τm → τ₁ ≤ σ →
      Step3.BS S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend)
        (Cells.bsConsts Cells.A15.table τ₁ K₀) σ →
      OuterAt (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) σ SA.N2supR2) :
    ∀ σ : ℝ, (σ : WithTop ℝ) < toWithTop τm →
      Step3.BS S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend)
        (Cells.bsConsts Cells.A15.table τ₁ K₀) σ →
      ∀ τ ∈ Icc (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).τ₁ σ,
        (∀ j : Fin 3, bsQ S D.toSlowData (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) (.b2E j) τ ≤
          bsC' (Cells.bsConsts Cells.A15.table τ₁ K₀) (.b2E j)) ∧
        bsQ S D.toSlowData (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) .b2core τ ≤
          bsC' (Cells.bsConsts Cells.A15.table τ₁ K₀) .b2core := by
  intro σ hσ hBS τ hτ
  have hle : τ₁ ≤ σ := hτ.1.trans hτ.2
  have hH := saHypT_bsCanon_wired hτm hsol hγ hsym hN hR hCo hTE hW hCN hDPC hDP hND1 hND2 hE02 hSpec hMH hP H
    hC hKE hJB hD5 hO σ hσ hle hBS
  exact b2_of_SAHypT_bsCanon hτm hsol hγ hsym hN hR hTE hW hCN hDP hND1 hND2 hP H
    (lbarPeakK_bsConsts lbarPeak_A15 τ₁ K₀) (fun τ' hτ' => abar_A15_le_alpha1 τ₁ τ' hτ') hKE hσ hBS hH τ hτ

include hτm hsol in
/-- **Improve's `.b3bc` at the production constants** `K = bsConsts A15 τ₁ K₀`, every `σ < τ_mod` (incl. `σ = τ₁`):
`A3.improve_b3bc_bsCanon` with the U-crude bound from `uCrude_statement` + `NumU` and the Lemma U inputs from
`A3.uInputs_bsCanon`, whose `SAHypT` is `saHypT_bsCanon_wired`. Premises on `K₀`: `Eh = Ê^disp`, `C0`, `C1`, `B̂`. -/
theorem improve_b3bc_bsCanon_A15 (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip)
    (hN : Hairclip.Num.TipS S) (hR : ArmRampS S) (hCo : ArmCoreS S) (hTE : SA.D1.TR.TipEncl S) (hW : NumEIW S eiC)
    (hCN : TipRay.ChartNum S D.toSlowData) (hDPC : SA.D1.TR.DProfFactsC (-S.sigmaTip) D.toSlowData)
    (hDP : SA.DProfFacts D.toSlowData) (hND1 : SA.D1.NumD1.NumD1) (hND2 : SA.D1.NumD1L2.NumD1L2)
    (hE02 : E02Num S D.toSlowData e02C) (hSpec : NumSpectral S D.toSlowData e02C)
    {Bf : Finset ℝ} (hMH : ModM.ModHairNum2 S D.toSlowData (BU1 S) Bf)
    {P₁ : FramePt} (hP : toFP (P τ₁) = P₁) (H : HandOffWith S D.toSlowData γ θtip P₁ u θ h ϑ θend)
    (hC : HJW.HJWCert) {K₀ : BSConsts} (hKE : ∀ j : Fin 3, K₀.Eh j = SA.EhdispR j)
    (hK0 : 1.1328e-6 ≤ K₀.C0 0 ∧ 1.6626e-4 ≤ K₀.C0 1 ∧ 1.5226e-9 ≤ K₀.C1 0 ∧ 5.52694e-8 ≤ K₀.C1 1)
    (hBh : K₀.Bh 0 ≤ 4.92217e-6 ∧ K₀.Bh 1 ≤ 5.64998e-4 ∧ K₀.Bh 2 ≤ 0.370787)
    (hJB : TrajObligationJB S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) K₀
      (toWithTop τm) Cells.A15.table Cells.totS)
    (hD5 : ∀ σ : ℝ, (σ : WithTop ℝ) < toWithTop τm → τ₁ ≤ σ →
      Step3.BS S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend)
        (Cells.bsConsts Cells.A15.table τ₁ K₀) σ →
      SAGapsD5a (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) σ)
    (hO : ∀ σ : ℝ, (σ : WithTop ℝ) < toWithTop τm → τ₁ ≤ σ →
      Step3.BS S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend)
        (Cells.bsConsts Cells.A15.table τ₁ K₀) σ →
      OuterAt (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) σ SA.N2supR2)
    {NumU : Prop}
    (hUc : LemmaU.uCrude_statement NumU S D.toSlowData γ θtip
      (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) (Cells.bsConsts Cells.A15.table τ₁ K₀)) (hNum : NumU)
    (hZ3 : ∀ σ : ℝ, (σ : WithTop ℝ) < toWithTop τm → τ₁ ≤ σ →
      Step3.BS S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend)
        (Cells.bsConsts Cells.A15.table τ₁ K₀) σ →
      LemmaU.zoneIIIBox_input (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) σ)
    (hRN : ∀ σ : ℝ, (σ : WithTop ℝ) < toWithTop τm → τ₁ ≤ σ →
      Step3.BS S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend)
        (Cells.bsConsts Cells.A15.table τ₁ K₀) σ →
      LemmaU.rampNorms_input (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) σ) :
    ∀ σ : ℝ, (σ : WithTop ℝ) < toWithTop τm →
      Step3.BS S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend)
        (Cells.bsConsts Cells.A15.table τ₁ K₀) σ →
      ∀ τ ∈ Icc (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).τ₁ σ,
        bsQ S D.toSlowData (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) .b3bc τ ≤
          bsC' (Cells.bsConsts Cells.A15.table τ₁ K₀) .b3bc := by
  have htip : SigmaTipBox S := SA.D1.TR.tipEncl_bounds hTE
  have hLP : LbarPeakK (Cells.bsConsts Cells.A15.table τ₁ K₀) τ₁ := lbarPeakK_bsConsts lbarPeak_A15 τ₁ K₀
  have hAB : ∀ τ : ℝ, τ₁ ≤ τ → (Cells.bsConsts Cells.A15.table τ₁ K₀).alphaBar τ ≤ alpha1 :=
    fun τ hτ => abar_A15_le_alpha1 τ₁ τ hτ
  refine improve_b3bc_bsCanon hτm hsol hγ hsym hN htip hAB hBh ?_
  intro σ hσ hBS τ hτ
  have hle : τ₁ ≤ σ := hτ.1.trans hτ.2
  have hH := saHypT_bsCanon_wired hτm hsol hγ hsym hN hR hCo hTE hW hCN hDPC hDP hND1 hND2 hE02 hSpec hMH hP H
    hC hKE hJB hD5 hO σ hσ hle hBS
  have hIn := uInputs_bsCanon hτm hsol hγ hsym hN htip hW hE02 hSpec hMH hP H hND1 hND2 hLP hAB
    (fun j => (hKE j).ge) hK0 hle hσ hBS hH (hZ3 σ hσ hle hBS) (hRN σ hσ hle hBS)
  exact hUc hNum σ hBS hIn τ hτ

/-! ### F-6: the assembled `improve_statement` at `bsConsts A15 τ₁ hairK` -/

include hτm hsol in
/-- **`improve_statement` for `bsCanon` at the production constants `bsConsts A15 τ₁ hairK`**, `τ_mod = toWithTop τm`
(the antecedent of `Glue.endgame_handOff'''`). By cases on the index: `.b1c` (`B1cPeak.improve_b1c_bsCanon_A15`),
`.f2` (`B1cPeak.improve_f2_bsCanon_A15`), `.b2E j`, `.b2core` (`improve_b2_bsCanon_A15`), `.b3bc`
(`improve_b3bc_bsCanon_A15`). Numeric premises on `hairK` are discharged (`hairK_Eh_eq`, `hairK_Bh`, the `C0`/`C1`
literals). Remaining premises (module docstring): `hUc` + `hNum` (Prop. U), `hZ3`, `hRN`, `hD5` (D5a), `hO`
(Lemma N), `hJB` (`TrajObligationJB`), and certificates. -/
theorem improve_bsCanon_hair (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip)
    (hN : Hairclip.Num.TipS S) (hR : ArmRampS S) (hCo : ArmCoreS S) (hTE : SA.D1.TR.TipEncl S) (hW : NumEIW S eiC)
    (hCN : TipRay.ChartNum S D.toSlowData) (hDPC : SA.D1.TR.DProfFactsC (-S.sigmaTip) D.toSlowData)
    (hDP : SA.DProfFacts D.toSlowData) (hND1 : SA.D1.NumD1.NumD1) (hND2 : SA.D1.NumD1L2.NumD1L2)
    (hE02 : E02Num S D.toSlowData e02C) (hSpec : NumSpectral S D.toSlowData e02C)
    {Bf : Finset ℝ} (hMH : ModM.ModHairNum2 S D.toSlowData (BU1 S) Bf)
    {P₁ : FramePt} (hP : toFP (P τ₁) = P₁) (H : HandOffWith S D.toSlowData γ θtip P₁ u θ h ϑ θend)
    (hC : HJW.HJWCert)
    (hJB : TrajObligationJB S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) hairK
      (toWithTop τm) Cells.A15.table Cells.totS)
    (hD5 : ∀ σ : ℝ, (σ : WithTop ℝ) < toWithTop τm → τ₁ ≤ σ →
      Step3.BS S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend)
        (Cells.bsConsts Cells.A15.table τ₁ hairK) σ →
      SAGapsD5a (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) σ)
    (hO : ∀ σ : ℝ, (σ : WithTop ℝ) < toWithTop τm → τ₁ ≤ σ →
      Step3.BS S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend)
        (Cells.bsConsts Cells.A15.table τ₁ hairK) σ →
      OuterAt (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) σ SA.N2supR2)
    {NumU : Prop}
    (hUc : LemmaU.uCrude_statement NumU S D.toSlowData γ θtip
      (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) (Cells.bsConsts Cells.A15.table τ₁ hairK)) (hNum : NumU)
    (hZ3 : ∀ σ : ℝ, (σ : WithTop ℝ) < toWithTop τm → τ₁ ≤ σ →
      Step3.BS S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend)
        (Cells.bsConsts Cells.A15.table τ₁ hairK) σ →
      LemmaU.zoneIIIBox_input (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) σ)
    (hRN : ∀ σ : ℝ, (σ : WithTop ℝ) < toWithTop τm → τ₁ ≤ σ →
      Step3.BS S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend)
        (Cells.bsConsts Cells.A15.table τ₁ hairK) σ →
      LemmaU.rampNorms_input (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) σ) :
    improve_statement S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend)
      (Cells.bsConsts Cells.A15.table τ₁ hairK) (toWithTop τm) := by
  have htip : SigmaTipBox S := SA.D1.TR.tipEncl_bounds hTE
  have hK0 : 1.1328e-6 ≤ hairK.C0 0 ∧ 1.6626e-4 ≤ hairK.C0 1 ∧ 1.5226e-9 ≤ hairK.C1 0 ∧
      5.52694e-8 ≤ hairK.C1 1 := ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩
  intro σ hσ hBS i τ hτ
  cases i with
  | b1c =>
    exact B1cPeak.improve_b1c_bsCanon_A15 hγ hsym htip hW hN hR hCo hτm hsol hairK σ hσ hBS τ hτ
  | f2 =>
    exact B1cPeak.improve_f2_bsCanon_A15 hγ hsym htip hτm hsol hW hE02 hSpec hMH hP H hairK σ hσ hBS τ hτ
  | b2core =>
    exact (improve_b2_bsCanon_A15 hτm hsol hγ hsym hN hR hCo hTE hW hCN hDPC hDP hND1 hND2 hE02 hSpec hMH hP H hC
      hairK_Eh_eq hJB hD5 hO σ hσ hBS τ hτ).2
  | b2E j =>
    exact (improve_b2_bsCanon_A15 hτm hsol hγ hsym hN hR hCo hTE hW hCN hDPC hDP hND1 hND2 hE02 hSpec hMH hP H hC
      hairK_Eh_eq hJB hD5 hO σ hσ hBS τ hτ).1 j
  | b3bc =>
    exact improve_b3bc_bsCanon_A15 hτm hsol hγ hsym hN hR hCo hTE hW hCN hDPC hDP hND1 hND2 hE02 hSpec hMH hP H hC
      hairK_Eh_eq hK0 hairK_Bh hJB hD5 hO hUc hNum hZ3 hRN σ hσ hBS τ hτ

end canon

/-! ### Axiom checks -/

/-- info: 'CWFlow.Hairclip.Glue.A4.sAGapsZ3_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sAGapsZ3_of

/-- info: 'CWFlow.Hairclip.Glue.A4.jet810_bsCanon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms jet810_bsCanon

/-- info: 'CWFlow.Hairclip.Glue.A4.b2_of_SAHypT_bsCanon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms b2_of_SAHypT_bsCanon

/-- info: 'CWFlow.Hairclip.Glue.A4.beQ_le_of_SAHypT_bsCanon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms beQ_le_of_SAHypT_bsCanon

/-- info: 'CWFlow.Hairclip.Glue.A4.saHypT_bsCanon_wired' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms saHypT_bsCanon_wired

/-- info: 'CWFlow.Hairclip.Glue.A4.improve_b2_bsCanon_A15' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms improve_b2_bsCanon_A15

/-- info: 'CWFlow.Hairclip.Glue.A4.improve_b3bc_bsCanon_A15' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms improve_b3bc_bsCanon_A15

/-- info: 'CWFlow.Hairclip.Glue.A4.improve_bsCanon_hair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms improve_bsCanon_hair

end CWFlow.Hairclip.Glue.A4
