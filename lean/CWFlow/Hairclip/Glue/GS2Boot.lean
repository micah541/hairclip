import CWFlow.Hairclip.Glue.TipBoxFar
import CWFlow.Hairclip.Cells.BSBridge

/-!
# M9 + M10 of `SCOPE_TIP_BOX.md`: GS-2 at every bootstrap time (`RegOpenGS2` for `bsCanon`)

**STATUS: COMPILED (2026-12-07, `PROGRESS_LOG.md` §48):** `lake build CWFlow.Hairclip.Glue.GS2Boot` succeeds; all
`#print axioms` guards pass with `[propext, Classical.choice, Quot.sound]`. One repair: `abs_add` → `abs_add_le`.

`PROGRESS_LOG.md` §47. Proves the layer premise `RegOpenGS2` of `regOpen_bsCanon_gs2` (`Glue/RegOpenField.lean`):
at every bootstrap time `σ ≥ τ₁`, `Γ_{P(σ)}` has a (GS) chart with `sup|k u| ≤ 5.40·10⁻⁴`, `sup|u′| ≤ 0.0410` on
`|x| ≤ 60` (GS-2, `GS_lemma_v44.tex:81–105`). Hence `reg_open_statement` for `bsCanon` with no layer premise
(`regOpen_bsCanon_noLayer`).

## Route (boxes ⇒ cellwise `u`, as `GS_boot_v4c.py`; members at the same `σ` only)

The witness is the member chart `u = B.uAt σ` (member GS). With `w = u − αψ̂₃ − α²ĥ₂`:
`|ku| ≤ |k|(|w| + |α||ψ̂₃| + α²|ĥ₂|)`, `u′ = w′ + αψ̂₃′ + α²ĥ₂′` (`gs2_of_boxes`). Inputs:

* B1(c) at `σ` (`MemB1c`): `|α| ≤ 2.5e-4`; `|w|, |w′| ≤ 1e-4` on `[0, 8]`; `|w|, |w′| ≤ 1e-3` on `[10.25, 16.25]`;
  `|w′| ≤ 0.02` on `[16.25, 60]`; `|w| ≤ 0.02` on `[0, 34.25]`; `|w| ≤ ½` on `[34.25, 60]`;
* `[8, 10.25]` (no `w′` box): B1(b) at `σ` (`Λ ≤ K.Lbar σ + K.twoC`) + the barrier peak `LbarPeakK`
  (`Λ ≤ (5.3085e-8)²`) + regularity of a representative `w̄ = w` on `[−60, 60]` (M2 `exists_regular_wAt`, at
  `tlx P(σ) ∈ 𝒪_GS` from the `modulation_bc` clause) + the M4 Sobolev route (`tipBox_of_Lam`, `JetBox16`) applied to
  `0.94·w̄` (`Λ(0.94 w̄) = 0.8836 Λ ≤ 2.49e-15`): `|w′| ≤ 1e-3/0.94 ≤ 1.07e-3` (`jet16_of_peak`);
* `x < 0`: the member chart is even (`tipChart_even`: `reflect_tipChart` + `tipChart_unique`, flow `SymAbout`,
  `t(σ) ∈ I`), `k` is even (`Shrinker.k_neg`), so `u′` is odd (`derivWithin_neg_of_even`);
* the fixed-number facts `GS2Cells` (cellwise product on `[0, 8]`) and `GS2Sups` (region sups), below.

Margins (exact arithmetic with the constants as stated): `|ku|`: `[0, 8]` is `GS2Cells` itself (certified
5.3902e-4 ≤ 5.40e-4); `[8, 16.25]`: `5e-3·(0.02 + 2.5e-4·140 + 6.25e-8·430) = 2.7513e-4`; `[16.25, 60]`:
`1e-4·(0.5 + 2.5e-4·2400 + 6.25e-8·32100) = 1.1020e-4`. `|u′| ≤ W₁ + 2.5e-4·83.4 + 6.25e-8·1700 = W₁ + 0.02095625`
with `W₁ ≤ 0.02` everywhere (binding: `[16.25, 60]`, total 0.04095625 ≤ 0.0410).
-/

open Set Filter Topology

noncomputable section

namespace CWFlow.Hairclip.Glue

open CWFlow.Curve CWFlow.Hairclip Step3 U1 U1P EIS E02S

/-! ### M9: the new fixed-number predicates (OPEN certificate items, GAPS.md) -/

/-- **GS-2 cell fact on `[0, 8]`** (fixed numbers about `S₁` and the slow profiles only; OPEN certificate item).
For every `x ∈ [0, 8]`: `|k_{S₁}(x)|·(10⁻⁴ + 2.5·10⁻⁴|ψ̂₃(x)| + (2.5·10⁻⁴)²|ĥ₂(x)|) ≤ 5.40·10⁻⁴`
(`10⁻⁴` = the B1(c) `tip` box `ETA_TIP_E2`, `2.5·10⁻⁴` = `AMAX_E0`).
What a certificate must verify: on each cell of width `1/64` of `[0, 8]` (512 cells), with arb enclosures of `k` from
the rigorous `S₁` chart (`s1chart2.chart_ball`, tip-position ball included) and of `ψ̂₃, ĥ₂` from the `C⁴` profiles
(`c4fun.PSI/H2.jets_any`), the product of the cell sup of `|k|` and the cell sup of the bracket is `≤ 5.40·10⁻⁴`.
This is exactly the `[0, 8]` part of `GS_boot_v4c.py` (`fix15_review/c/`), whose output `GS_boot_v4c.json`
records `regions."0-8".ku = 5.3902e-4` (binding; margin 0.18 %). A region-sup version FAILS (`sup|k| ≈ 1.54`,
`2.5e-4·sup|ψ̂₃| ≈ 5.6e-3` at different `x`), so the cellwise product is needed here.
@cert file=s1spec/step3nl_v4c_premises/out/s1_arms.json key=fields/GS2Cells/raw raw=0.0005389705108424394 lit=5.40e-4 dir=up kind=c -/
def GS2Cells (S : Shrinker) (D : SlowData) : Prop :=
  ∀ x ∈ Icc (0 : ℝ) 8, |S.k x| * (1e-4 + 2.5e-4 * |D.psi3 x| + (2.5e-4) ^ 2 * |D.h2 x|) ≤ 5.40e-4

/-- **GS-2 region sups** (fixed numbers about `S₁` and the slow profiles only; OPEN certificate item):
* on `[8, 16.25]`: `|k| ≤ 5·10⁻³`, `|ψ̂₃| ≤ 140`, `|ĥ₂| ≤ 430`;
* on `[16.25, 60]`: `|k| ≤ 10⁻⁴`, `|ψ̂₃| ≤ 2400`, `|ĥ₂| ≤ 32100`;
* on `[0, 60]`: `|ψ̂₃′| ≤ 83.4`, `|ĥ₂′| ≤ 1700`.
Expected values (cell enclosures on 1/64 cells, `c4fun.py` of `step3nl_v4c/agent_int/v3`, computed for this entry):
`sup|ψ̂₃|` = 43.45 / 134.90 / 719.21 / 2376.6 on `[8,10.25]/[10.25,16.25]/[16.25,34.25]/[34.25,60]`; `sup|ĥ₂|` =
77.29 / 425.45 / 5290.9 / 32014; `sup|ψ̂₃′|` = 7.84 / 11.00 / 19.51 / 45.50 / 83.32 and `sup|ĥ₂′|` = 14.75 / 29.40 /
92.66 / 504.15 / 1690.33 on `[0,8]/…/[34.25,60]`; `sup|k|` ≤ 3.2e-3 on `[8,10.25]` and ≤ 1e-7 on `[16.25,60]`
(from `GS_boot_v4c.json` `ku`/`sup_u` per region; also `ArmCoreS` gives `|k| ≤ 1e-6` on `[28,60]`).
What a certificate must verify: the same arb cell enclosures as `GS2Cells` (`k`: `s1chart2` for `x ≤ x13`, the step-1
tail envelope `hstail.profile_bounds` beyond), maximised per region. The binding row is `|ψ̂₃′| ≤ 83.4` (true
83.32): `0.02 + 2.5e-4·83.4 + 6.25e-8·1700 = 0.04095625 ≤ 0.0410`.
@cert file=s1spec/step3nl_v4c_premises/out/s1_arms.json key=fields/GS2Sups.A.k/raw raw=0.002453002336084665 lit=5e-3 dir=up kind=c
@cert file=s1spec/step3nl_v4c_premises/out/s1_arms.json key=fields/GS2Sups.A.psi3/raw raw=134.89776634259735 lit=140 dir=up kind=c
@cert file=s1spec/step3nl_v4c_premises/out/s1_arms.json key=fields/GS2Sups.A.h2/raw raw=425.4446437833502 lit=430 dir=up kind=c
@cert file=s1spec/step3nl_v4c_premises/out/s1_arms.json key=fields/GS2Sups.B.k/raw raw=3.162716307977655e-08 lit=1e-4 dir=up kind=c
@cert file=s1spec/step3nl_v4c_premises/out/s1_arms.json key=fields/GS2Sups.B.psi3/raw raw=2376.603403763049 lit=2400 dir=up kind=c
@cert file=s1spec/step3nl_v4c_premises/out/s1_arms.json key=fields/GS2Sups.B.h2/raw raw=32013.996348988614 lit=32100 dir=up kind=c
@cert file=s1spec/step3nl_v4c_premises/out/s1_arms.json key=fields/GS2Sups.C.dpsi3/raw raw=83.31818201727103 lit=83.4 dir=up kind=c
@cert file=s1spec/step3nl_v4c_premises/out/s1_arms.json key=fields/GS2Sups.C.dh2/raw raw=1690.3262368316855 lit=1700 dir=up kind=c -/
def GS2Sups (S : Shrinker) (D : SlowData) : Prop :=
  (∀ x ∈ Icc (8 : ℝ) 16.25, |S.k x| ≤ 5e-3 ∧ |D.psi3 x| ≤ 140 ∧ |D.h2 x| ≤ 430) ∧
  (∀ x ∈ Icc (16.25 : ℝ) 60, |S.k x| ≤ 1e-4 ∧ |D.psi3 x| ≤ 2400 ∧ |D.h2 x| ≤ 32100) ∧
  (∀ x ∈ Icc (0 : ℝ) 60, |deriv D.psi3 x| ≤ 83.4 ∧ |deriv D.h2 x| ≤ 1700)

/-- **Barrier peak for general constants** `K` (numeric premise on the constants only): `L̄(τ) + 2C′ ≤ (5.3085·10⁻⁸)²`
for `τ ≥ τ₁`. For `K = Cells.bsConsts T τ₁ K₀` it is `LbarPeak T` (`lbarPeakK_bsConsts`). -/
def LbarPeakK (K : BSConsts) (τ₁ : ℝ) : Prop := ∀ τ : ℝ, τ₁ ≤ τ → K.Lbar τ + K.twoC ≤ (5.3085e-8 : ℝ) ^ 2

/-- **Barrier peak of the cell table** (fixed table `T` only; OPEN certificate item): for all `τ ≥ τ₁`,
`T.Lbar τ₁ τ + 2C′ ≤ (5.3085·10⁻⁸)² = 2.81801722…·10⁻¹⁵`. Expected: the verifier peak `sqrtL_max = 5.30849861e-8`
(`rate_table_fin13v4c_a0.00015.json`, `GS_boot_v4c.json`). For the Lean production table `Cells.A15.table` it follows
from `tableCheck` (`max(L₀, L₀ē^x) + 2C′ < cell.hi` on every step, the tail barrier is `≤ N`) and the table values:
largest step `cell.hi = 2.8180157518940013e-15` (step 9), tail `N = 2.8075531294006589e-15`, both `≤ 2.8180172e-15`;
not yet derived in Lean (would need `exp ≤ expUpQ` transfer, `Cells/Transfer.lean`). -/
def LbarPeak (T : Cells.Table) : Prop :=
  ∀ τ₁ τ : ℝ, τ₁ ≤ τ → T.Lbar τ₁ τ + (T.twoC : ℝ) ≤ (5.3085e-8 : ℝ) ^ 2

theorem lbarPeakK_bsConsts {T : Cells.Table} (h : LbarPeak T) (τ₁ : ℝ) (K₀ : BSConsts) :
    LbarPeakK (Cells.bsConsts T τ₁ K₀) τ₁ := fun τ hτ => h τ₁ τ hτ

/-! ### Scaling `w ↦ c·w` (Λ is quadratic, the regularity class is linear) -/

theorem iteratedDeriv_cmul (c : ℝ) (f : ℝ → ℝ) (n : ℕ) :
    iteratedDeriv n (fun x => c * f x) = fun x => c * iteratedDeriv n f x := by
  induction n with
  | zero => simp
  | succ n ih => rw [iteratedDeriv_succ, ih, iteratedDeriv_succ]; exact deriv_const_mul_field' c

theorem wTilde_cmul (S : Shrinker) (c : ℝ) (w : ℝ → ℝ) :
    wTilde S (fun x => c * w x) = fun x => c * wTilde S w x := by
  funext x; simp only [wTilde]; ring

theorem shapeRhoSq_cmul (S : Shrinker) (c : ℝ) (w : ℝ → ℝ) (j : ℕ) :
    shapeRhoSq S (fun x => c * w x) j = c ^ 2 * shapeRhoSq S w j := by
  unfold shapeRhoSq normRhoSq
  simp only [wTilde_cmul, iteratedDeriv_cmul]
  rw [← intervalIntegral.integral_const_mul]
  congr 1; funext x; ring

theorem vOf_cmul (c : ℝ) (w : ℝ → ℝ) : vOf (fun x => c * w x) = fun x => c * vOf w x := by
  funext x; simp only [vOf, deriv_const_mul_field']; ring

theorem VSq_cmul (c : ℝ) (w : ℝ → ℝ) (j : ℕ) : VSq (fun x => c * w x) j = c ^ 2 * VSq w j := by
  unfold VSq
  simp only [vOf_cmul, iteratedDeriv_cmul]
  rw [← intervalIntegral.integral_const_mul]
  congr 1; funext x; ring

theorem Lam_cmul (S : Shrinker) (c : ℝ) (w : ℝ → ℝ) : Lam S (fun x => c * w x) = c ^ 2 * Lam S w := by
  unfold Lam energyE energyEI
  rw [shapeRhoSq_cmul, shapeRhoSq_cmul, VSq_cmul, VSq_cmul]; ring

theorem eiReg_cmul {D : SlowData} {B : Finset ℝ} {w : ℝ → ℝ} (hr : EIReg D B w) (c : ℝ) :
    EIReg D B (fun x => c * w x) where
  w4 := contDiffOn_const.mul hr.w4
  w5 := fun x hx hB => contDiffAt_const.mul (hr.w5 x hx hB)
  w5b := by
    obtain ⟨M, hM⟩ := hr.w5b
    refine ⟨|c| * M, fun x hx hB => ?_⟩
    simp only [iteratedDeriv_cmul, abs_mul]
    exact mul_le_mul_of_nonneg_left (hM x hx hB) (abs_nonneg c)
  s5 := hr.s5
  s5b := hr.s5b
  zB := hr.zB
  even := by
    simp only [deriv_const_mul_field', iteratedDeriv_cmul, hr.even.1, hr.even.2, mul_zero, and_self]

theorem e02Tip_cmul {w : ℝ → ℝ} (h : E02Tip w) (c : ℝ) : E02Tip (fun x => c * w x) :=
  fun x hx => by simp only [h x hx]

/-- **The `[0, 16.25]` jet bound at the bootstrap barrier peak**: `Λ(w) ≤ (5.3085·10⁻⁸)²` ⇒ `|w′| ≤ 1.07·10⁻³` on
`[0, 16.25]` (M4 `tipBox_of_Lam` applied to `0.94·w`, whose `Λ` is `≤ 0.8836·2.8180e-15 ≤ 2.5e-15`). Premises: the
existing fixed-number predicates `NumEIW S eiC`, `SigmaTipBox S`; regularity of `w`. -/
theorem jet16_of_peak {S : Shrinker} {D : SlowData} {B : Finset ℝ} {w : ℝ → ℝ}
    (hN : NumEIW S eiC) (htip : SigmaTipBox S) (hr : EIReg D B w) (ht : E02Tip w)
    (hL : Lam S w ≤ (5.3085e-8 : ℝ) ^ 2) : ∀ x ∈ Icc (0 : ℝ) 16.25, |deriv w x| ≤ 1.07e-3 := by
  have hL' : Lam S (fun x => (0.94 : ℝ) * w x) ≤ 2.5e-15 := by
    rw [Lam_cmul]
    calc (0.94 : ℝ) ^ 2 * Lam S w ≤ (0.94 : ℝ) ^ 2 * (5.3085e-8 : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left hL (by positivity)
      _ ≤ 2.5e-15 := by norm_num
  obtain ⟨-, hC, -⟩ := tipBox_of_Lam (α := 0) hN htip (eiReg_cmul hr _) (e02Tip_cmul ht _) hL' (by norm_num)
  intro x hx
  have h1 := (hC.jet16 x hx).2
  simp only [deriv_const_mul_field', abs_mul] at h1
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 0.94)] at h1
  linarith [abs_nonneg (deriv w x)]

/-! ### Evenness of the member chart -/

/-- A (GS)-type chart at a frame of a flow symmetric about `θtip` is even on `[−60, 60]` (`reflect_tipChart` +
`tipChart_unique`; needs only `sup|ku| < 1`). -/
theorem tipChart_even {S : Shrinker} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θtip : ℝ} (hsym : SymAbout I γ θtip)
    {Q : FramePt} (hQ : Q.t ∈ I) {u θ : ℝ → ℝ} {c₁ c₂ : ℝ} (hc₁ : c₁ < 1)
    (hGS : GSOf S (Q.curve γ) θtip c₁ c₂ u θ) : ∀ x ∈ Icc (-XS) XS, u (-x) = u x := by
  have hr := reflect_tipChart hsym hQ (by norm_num [XS] : (0 : ℝ) < XS) hGS.1
  have h0 : θ 0 = (fun x => 2 * θtip - θ (-x)) 0 := by
    simp only [neg_zero, hGS.2.1]; ring
  intro x hx
  exact ((tipChart_unique S _ XS u θ _ _ hGS.1 hr h0 fun y hy => (hGS.2.2.1 y hy).trans_lt hc₁) x hx).2.symm

/-- The one-sided derivative on `[−X, X]` of a function even on `[−X, X]` is odd. -/
theorem derivWithin_neg_of_even {u : ℝ → ℝ} {X : ℝ} (hX : 0 < X) (hu : DifferentiableOn ℝ u (Icc (-X) X))
    (hev : ∀ x ∈ Icc (-X) X, u (-x) = u x) {x : ℝ} (hx : x ∈ Icc (-X) X) :
    derivWithin u (Icc (-X) X) (-x) = -derivWithin u (Icc (-X) X) x := by
  have hmap : MapsTo (fun x : ℝ => -x) (Icc (-X) X) (Icc (-X) X) := fun x hx =>
    ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have h1 : HasDerivWithinAt u (derivWithin u (Icc (-X) X) (-x)) (Icc (-X) X) (-x) :=
    (hu (-x) (hmap hx)).hasDerivWithinAt
  have h2 : HasDerivWithinAt (fun y : ℝ => -y) (-1) (Icc (-X) X) x := (hasDerivAt_neg x).hasDerivWithinAt
  have h3 : HasDerivWithinAt (fun y => u (-y)) (derivWithin u (Icc (-X) X) (-x) * -1) (Icc (-X) X) x :=
    h1.comp x h2 hmap
  have h4 : HasDerivWithinAt u (derivWithin u (Icc (-X) X) (-x) * -1) (Icc (-X) X) x :=
    h3.congr_of_mem (fun y hy => (hev y hy).symm) hx
  rw [h4.derivWithin (uniqueDiffOn_Icc (by linarith) x hx)]; ring

/-! ### M10: GS-2 from the boxes (one curve) -/

/-- **GS-2 for one chart from the B1(c) boxes** (boxes ⇒ cellwise `u`, `GS_boot_v4c.py`). Premises: a (GS) chart
`u` (`sup|ku| ≤ ½`, `sup|u′| ≤ 1`), even on `[−60, 60]`; the B1(c) box of its remainder `w = u − αψ̂₃ − α²ĥ₂`; the
`w′` bound `1.07·10⁻³` on `[8, 10.25]`; the fixed-number facts `GS2Cells`, `GS2Sups`. -/
theorem gs2_of_boxes {S : Shrinker} {D : SlowData} {c : ℝ → ℂ} {θtip : ℝ} {u θ : ℝ → ℝ} {α : ℝ}
    (hGS : GSOf S c θtip (1 / 2) 1 u θ) (hev : ∀ x ∈ Icc (-XS) XS, u (-x) = u x)
    (hb : B1cBox S α (wOf D α u))
    (h810 : ∀ x ∈ Icc (8 : ℝ) 10.25, |wD1 (wOf D α u) x| ≤ 1.07e-3)
    (hC : GS2Cells S D) (hS : GS2Sups S D) :
    GSWith S c θtip XS 5.40e-4 0.0410 := by
  obtain ⟨hS1, hS2, hS3⟩ := hS
  have hud : DifferentiableOn ℝ u (Icc (-XS) XS) := hGS.1.u_contDiffOn.differentiableOn one_ne_zero
  have hA : |α| ≤ 2.5e-4 := hb.alpha
  have hA0 : 0 ≤ |α| := abs_nonneg α
  have hA2 : α ^ 2 ≤ (2.5e-4 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith
  -- `|u| ≤ |w| + A|ψ̂₃| + A²|ĥ₂|`
  have hval : ∀ x, |u x| ≤ |wOf D α u x| + 2.5e-4 * |D.psi3 x| + (2.5e-4) ^ 2 * |D.h2 x| := by
    intro x
    have e : u x = wOf D α u x + α * D.psi3 x + α ^ 2 * D.h2 x := by simp only [wOf]; ring
    rw [e]
    have h1 := abs_add_three (wOf D α u x) (α * D.psi3 x) (α ^ 2 * D.h2 x)
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg α)] at h1
    have h2 : |α| * |D.psi3 x| ≤ 2.5e-4 * |D.psi3 x| := mul_le_mul_of_nonneg_right hA (abs_nonneg _)
    have h3 : α ^ 2 * |D.h2 x| ≤ (2.5e-4) ^ 2 * |D.h2 x| := mul_le_mul_of_nonneg_right hA2 (abs_nonneg _)
    linarith
  -- `u′ = w′ + αψ̂₃′ + α²ĥ₂′` on the closed chart interval
  have hder : ∀ x ∈ Icc (-XS) XS, derivWithin u (Icc (-XS) XS) x =
      wD1 (wOf D α u) x + (α * deriv D.psi3 x + α ^ 2 * deriv D.h2 x) := by
    intro x hx
    have hψ : HasDerivAt D.psi3 (deriv D.psi3 x) x :=
      ((D.psi3_contDiff.differentiable (by norm_num)) x).hasDerivAt
    have hh : HasDerivAt D.h2 (deriv D.h2 x) x :=
      ((D.h2_contDiff.differentiable (by norm_num)) x).hasDerivAt
    have hu : HasDerivWithinAt u (derivWithin u (Icc (-XS) XS) x) (Icc (-XS) XS) x :=
      (hud x hx).hasDerivWithinAt
    have hw : HasDerivWithinAt (wOf D α u)
        (derivWithin u (Icc (-XS) XS) x - α * deriv D.psi3 x - α ^ 2 * deriv D.h2 x) (Icc (-XS) XS) x :=
      (hu.sub (hψ.const_mul α).hasDerivWithinAt).sub (hh.const_mul (α ^ 2)).hasDerivWithinAt
    have e : wD1 (wOf D α u) x =
        derivWithin u (Icc (-XS) XS) x - α * deriv D.psi3 x - α ^ 2 * deriv D.h2 x :=
      hw.derivWithin (uniqueDiffOn_Icc (by norm_num [XS]) x hx)
    rw [e]; ring
  -- the estimate on `[0, 60]`
  have key : ∀ x ∈ Icc (0 : ℝ) 60,
      |S.k x * u x| ≤ 5.40e-4 ∧ |derivWithin u (Icc (-XS) XS) x| ≤ 0.0410 := by
    intro x hx
    have hxs : x ∈ Icc (-XS) XS := ⟨by unfold XS; linarith [hx.1], by unfold XS; linarith [hx.2]⟩
    have hv := hval x
    constructor
    · rw [abs_mul]
      rcases le_or_gt x 8 with h8 | h8
      · have hw0 : |wOf D α u x| ≤ 1e-4 := (hb.tip x ⟨hx.1, h8⟩).1
        calc |S.k x| * |u x| ≤ |S.k x| * (1e-4 + 2.5e-4 * |D.psi3 x| + (2.5e-4) ^ 2 * |D.h2 x|) :=
              mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
          _ ≤ 5.40e-4 := hC x ⟨hx.1, h8⟩
      rcases le_or_gt x 16.25 with h16 | h16
      · obtain ⟨hk, hp, hh⟩ := hS1 x ⟨h8.le, h16⟩
        have hw0 : |wOf D α u x| ≤ 0.02 := hb.w34 x ⟨hx.1, by linarith⟩
        have hu' : |u x| ≤ 0.02 + 2.5e-4 * 140 + (2.5e-4) ^ 2 * 430 := by nlinarith
        calc |S.k x| * |u x| ≤ 5e-3 * (0.02 + 2.5e-4 * 140 + (2.5e-4) ^ 2 * 430) :=
              mul_le_mul hk hu' (abs_nonneg _) (by norm_num)
          _ ≤ 5.40e-4 := by norm_num
      · obtain ⟨hk, hp, hh⟩ := hS2 x ⟨h16.le, hx.2⟩
        have hw0 : |wOf D α u x| ≤ 1 / 2 := by
          rcases le_or_gt x 34.25 with h34 | h34
          · exact (hb.w34 x ⟨hx.1, h34⟩).trans (by norm_num)
          · exact hb.w60 x ⟨h34.le, hx.2⟩
        have hu' : |u x| ≤ 1 / 2 + 2.5e-4 * 2400 + (2.5e-4) ^ 2 * 32100 := by nlinarith
        calc |S.k x| * |u x| ≤ 1e-4 * (1 / 2 + 2.5e-4 * 2400 + (2.5e-4) ^ 2 * 32100) :=
              mul_le_mul hk hu' (abs_nonneg _) (by norm_num)
          _ ≤ 5.40e-4 := by norm_num
    · obtain ⟨hp1, hh1⟩ := hS3 x hx
      have hw1 : |wD1 (wOf D α u) x| ≤ 0.02 := by
        rcases le_or_gt x 8 with h8 | h8
        · exact (hb.tip x ⟨hx.1, h8⟩).2.trans (by norm_num)
        rcases le_or_gt x 10.25 with h10 | h10
        · exact (h810 x ⟨h8.le, h10⟩).trans (by norm_num)
        rcases le_or_gt x 16.25 with h16 | h16
        · exact (hb.ir x ⟨h10.le, h16⟩).2.trans (by norm_num)
        · exact hb.d1 x ⟨h16.le, hx.2⟩
      rw [hder x hxs]
      have h1 := abs_add_le (wD1 (wOf D α u) x) (α * deriv D.psi3 x + α ^ 2 * deriv D.h2 x)
      have h2 := abs_add_le (α * deriv D.psi3 x) (α ^ 2 * deriv D.h2 x)
      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg α)] at h2
      have h3 : |α| * |deriv D.psi3 x| ≤ 2.5e-4 * 83.4 := mul_le_mul hA hp1 (abs_nonneg _) (by norm_num)
      have h4 : α ^ 2 * |deriv D.h2 x| ≤ (2.5e-4) ^ 2 * 1700 :=
        mul_le_mul hA2 hh1 (abs_nonneg _) (by norm_num)
      have h5 : (0.02 : ℝ) + 2.5e-4 * 83.4 + (2.5e-4) ^ 2 * 1700 ≤ 0.0410 := by norm_num
      linarith
  refine ⟨u, θ, hGS.1, hGS.2.1, fun x hx => ?_, fun x hx => ?_⟩
  · rcases le_or_gt 0 x with h0 | h0
    · exact (key x ⟨h0, hx.2⟩).1
    · have hy : -x ∈ Icc (0 : ℝ) 60 := ⟨by linarith, by have := hx.1; unfold XS at this; linarith⟩
      have := (key (-x) hy).1
      rwa [S.k_neg, hev x hx] at this
  · rcases le_or_gt 0 x with h0 | h0
    · exact (key x ⟨h0, hx.2⟩).2
    · have hy : -x ∈ Icc (0 : ℝ) 60 := ⟨by linarith, by have := hx.1; unfold XS at this; linarith⟩
      have := (key (-x) hy).2
      rwa [derivWithin_neg_of_even (by norm_num [XS]) hud hev hx, abs_neg] at this

/-! ### M10: `RegOpenGS2` for `bsCanon` -/

/-- **Layer A5 (GS-2) PROVED for `bsCanon`: `RegOpenGS2`.** At every bootstrap time `σ`, GS-2 holds for the member
chart. Premises: fixed numbers `NumEIW S eiC`, `SigmaTipBox S` (existing), `GS2Cells`, `GS2Sups`, `LbarPeakK K τ₁`
(new, OPEN certificate items); flow `IsCDF`, `SymAbout`; the `modulation_bc` solution clause `hτm`, `hsol`. Members
used (from `BS σ`, the premise of `RegOpenGS2`): GS, B1(c), B1(b) at `σ`, (F2) on `[τ₁, σ]` (only for `t(σ) ∈ I`).
`D : SlowData6` (for M2's regular representative, `D.toSlowData5`). -/
theorem regOpenGS2_bsCanon (S : Shrinker) (hNE : NumEIW S eiC) (htip : SigmaTipBox S) (D : SlowData6)
    (hGC : GS2Cells S D.toSlowData) (hGP : GS2Sups S D.toSlowData)
    (I : Set ℝ) (γ : ℝ × ℝ → ℂ) (θtip : ℝ) (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip)
    (τ₁ : ℝ) (τm : EReal) (P : ℝ → P4) (u θ h ϑ : ℝ → ℝ) (θend : ℝ) (K : BSConsts)
    (hK : LbarPeakK K τ₁) (hτm : (τ₁ : EReal) < τm)
    (hsol : ∀ τ : ℝ, τ₁ ≤ τ → (τ : EReal) < τm →
      P τ ∈ OMod S D.toSlowData I γ θtip ∧
        HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Ici τ₁) τ) :
    RegOpenGS2 S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) K (toWithTop τm) := by
  intro σ hσ hστ hBS
  set B := bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend with hB
  have hYt : 700 ≤ B.Ymax σ ∧ (B.P σ).t ∈ I :=
    ymax_t_bsOfMod S D I γ θtip τ₁ τm P _ _ _ _ ϑ θend K hτm hsol σ hσ hστ hBS
  have hM := hBS σ ⟨hσ, le_rfl⟩
  have hGS : GSOf S ((B.P σ).curve γ) θtip (1 / 2) 1 (B.uAt σ) (fun x => B.θ (σ, x)) := hM.1.1
  have hb : B1cBox S (B.alpha σ) (wOf D.toSlowData (B.alpha σ) (B.uAt σ)) := hM.2.1.1
  have hLam : Lam S (wOf D.toSlowData (B.alpha σ) (B.uAt σ)) ≤ K.Lbar σ + K.twoC := hM.2.2.2.2
  have hev := tipChart_even hsym hYt.2 (by norm_num) hGS
  -- the regular representative at `P(σ)`
  have hw := hsol_window hτm hsol hστ
  have hQ : tlx (P σ) ∈ OGS S I γ θtip := (hw σ ⟨hσ, le_rfl⟩).1.1
  have hBP : B.P σ = toFP (P σ) := bsOfMod_P_of_le hσ
  obtain ⟨wb, hr, hT, hEq⟩ := exists_regular_wAt S D.toSlowData5 hγ hsym hQ
  have hGSo : GSoAt S γ θtip (B.P σ) :=
    ⟨_, _, hGS.1, hGS.2.1, fun x hx => (hGS.2.2.1 x hx).trans_lt (by norm_num),
      fun x hx => (hGS.2.2.2 x hx).trans_lt (by norm_num)⟩
  have hU := eq_gsU hGSo hGS.1 hGS.2.1
  have ha : B.alpha σ = (P σ).2.2.2 := by
    show (B.P σ).alpha = _; rw [hBP]; rfl
  have hEq' : EqOn wb (wOf D.toSlowData (B.alpha σ) (B.uAt σ)) (Icc (-XS) XS) := by
    intro x hx
    rw [hEq hx]
    show wOf D.toSlowData (P σ).2.2.2 (gsU S γ θtip (toFP (P σ))) x =
      wOf D.toSlowData (B.alpha σ) (B.uAt σ) x
    rw [ha]
    simp only [wOf]
    rw [hU x hx, hBP]
  have hL : Lam S wb ≤ (5.3085e-8 : ℝ) ^ 2 := by
    rw [Lam_congr_XS htip.1 htip.2 hEq']; exact hLam.trans (hK σ hσ)
  have hj := jet16_of_peak hNE htip hr hT hL
  have h810 : ∀ x ∈ Icc (8 : ℝ) 10.25, |wD1 (wOf D.toSlowData (B.alpha σ) (B.uAt σ)) x| ≤ 1.07e-3 := by
    intro x hx
    have hxs : x ∈ Icc (-XS) XS := ⟨by unfold XS; linarith [hx.1], by unfold XS; linarith [hx.2]⟩
    rw [← ModM.wD1_congr_XS hEq' hxs, E02S.wD1_eq_deriv ⟨by linarith [hx.1], by linarith [hx.2]⟩]
    exact hj x ⟨by linarith [hx.1], by linarith [hx.2]⟩
  exact gs2_of_boxes hGS hev hb h810 hGC hGP

/-- `RegOpenGS2` for the bootstrap constants `K = Cells.bsConsts T τ₁ K₀` from the table fact `LbarPeak T`. -/
theorem regOpenGS2_bsCanon_table (S : Shrinker) (hNE : NumEIW S eiC) (htip : SigmaTipBox S) (D : SlowData6)
    (hGC : GS2Cells S D.toSlowData) (hGP : GS2Sups S D.toSlowData)
    (I : Set ℝ) (γ : ℝ × ℝ → ℂ) (θtip : ℝ) (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip)
    (τ₁ : ℝ) (τm : EReal) (P : ℝ → P4) (u θ h ϑ : ℝ → ℝ) (θend : ℝ) (K₀ : BSConsts) (T : Cells.Table)
    (hLP : LbarPeak T) (hτm : (τ₁ : EReal) < τm)
    (hsol : ∀ τ : ℝ, τ₁ ≤ τ → (τ : EReal) < τm →
      P τ ∈ OMod S D.toSlowData I γ θtip ∧
        HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Ici τ₁) τ) :
    RegOpenGS2 S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend)
      (Cells.bsConsts T τ₁ K₀) (toWithTop τm) :=
  regOpenGS2_bsCanon S hNE htip D hGC hGP I γ θtip hγ hsym τ₁ τm P u θ h ϑ θend _
    (lbarPeakK_bsConsts hLP τ₁ K₀) hτm hsol

/-- **`reg_open` for `bsCanon` with NO layer premise.** `regOpen_bsCanon_gs2` with `RegOpenGS2` discharged by
`regOpenGS2_bsCanon`. Premises: standard global ones (`Num.TipS`, `SigmaTipBox`, `IsCDF`, `SymAbout`, `hτm`, `hsol`,
`hP`, `H`) and fixed-number predicates only (`ArmEndS`, `ArmRampS`, `NumEIW`, `GS2Cells`, `GS2Sups`, `LbarPeakK`). -/
theorem regOpen_bsCanon_noLayer (S : Shrinker) (hN : Hairclip.Num.TipS S) (hA : ArmEndS S) (hR : ArmRampS S)
    (hNE : NumEIW S eiC) (D : SlowData6) (hGC : GS2Cells S D.toSlowData) (hGP : GS2Sups S D.toSlowData)
    (I : Set ℝ) (γ : ℝ × ℝ → ℂ) (θtip : ℝ) (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip)
    (htip : SigmaTipBox S) (τ₁ : ℝ) (τm : EReal) (P : ℝ → P4) (u θ h ϑ : ℝ → ℝ) (θend : ℝ) (K : BSConsts)
    (hK : LbarPeakK K τ₁) (hτm : (τ₁ : EReal) < τm)
    (hsol : ∀ τ : ℝ, τ₁ ≤ τ → (τ : EReal) < τm →
      P τ ∈ OMod S D.toSlowData I γ θtip ∧
        HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Ici τ₁) τ)
    {P₁ : FramePt} (hP : toFP (P τ₁) = P₁) (H : HandOffWith S D.toSlowData γ θtip P₁ u θ h ϑ θend) :
    reg_open_statement S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) K
      (toWithTop τm) :=
  regOpen_bsCanon_gs2 S hN hA hR D I γ θtip hγ hsym htip τ₁ τm P u θ h ϑ θend K hτm hsol hP H
    (regOpenGS2_bsCanon S hNE htip D hGC hGP I γ θtip hγ hsym τ₁ τm P u θ h ϑ θend K hK hτm hsol)

/-! ### Axiom checks -/

/-- info: 'CWFlow.Hairclip.Glue.jet16_of_peak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms jet16_of_peak

/-- info: 'CWFlow.Hairclip.Glue.tipChart_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tipChart_even

/-- info: 'CWFlow.Hairclip.Glue.gs2_of_boxes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms gs2_of_boxes

/-- info: 'CWFlow.Hairclip.Glue.regOpenGS2_bsCanon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms regOpenGS2_bsCanon

/-- info: 'CWFlow.Hairclip.Glue.regOpenGS2_bsCanon_table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms regOpenGS2_bsCanon_table

/-- info: 'CWFlow.Hairclip.Glue.regOpen_bsCanon_noLayer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms regOpen_bsCanon_noLayer

end CWFlow.Hairclip.Glue
