import CWFlow.Hairclip.LemmaU.NumUHair

/-!
# Lemma U, unit U1/U2: the true launch quantities `c₂`, `c₃` and their link to `NumUHair`

`LU:n` = `s1spec/writeup/lemmaU/bulk/fix27_texts_v44/lemmaU_v44.tex`, line `n`.

Lemma launch (a) (`LU:143–148`): for a present centre `ρ = y_c λ₁`, `y_c ∈ [56, 253]`,
`𝔈^ρ_j(τ₁) ≤ c₂(y_c) H_{2,j} + c₃(y_c) H_{3,j}` with
`c₂ = sup_{28≤y≤60} W(ln(y/y_c)) D φ y/28` and
`c₃ = Σ_{k=0}^{4} sup_{[y_k,1.5y_k]} W(ln(y/y_c)) (1.5y_k/28) D(y_k) φ(y_k)`, `y_k = 50·1.5^k`.
The certificate (`u_export.json`, rows `U08e/U08f` of the frozen gate) bounds these per `y_c`-cell `[a, b]`:
* `c2True a b` = the sup of the `c₂` profile over `y_c ∈ [a, b]`, `y ∈ [28, 60]` (the export evaluates it at
  `y_c = a`, `y = 60` after an arb monotonicity check, or by 1D B&B);
* `c3True a b` = the sum over the five windows of (the sup of `W(ln(y/y_c))` over `y_c ∈ [a, b]`,
  `y ∈ [y_k, 1.5y_k]`) × `(1.5y_k/28) D(ln y_k) φ(ln y_k)` (the export: `W` log-concave with peak at `ℓ₁/2`).

These are statements about fixed numbers only (GAPS rule 1). `LaunchLink Q` says that the fields `Q.c2_*`, `Q.c3_*`
of a `UHairTrue` record are at least the true quantities; for the canonical record (fields defined as the true
quantities) it holds by `le_refl`.
-/

open Set Real

noncomputable section

namespace CWFlow.Hairclip.Step3.LemmaU.NumUHair

open CWFlow.Hairclip CWFlow.Hairclip.Step3

/-- The `c₂` profile `W(ln(y/y_c)) D(ln y) φ(ln y) y/28` (`LU:145`). -/
def c2Fun (yc y : ℝ) : ℝ := WU (Real.log (y / yc)) * DU (Real.log y) * phiU (Real.log y) * y / 28

/-- `c₂` on the `y_c`-cell `[a, b]`: `sup {c2Fun y_c y | y_c ∈ [a, b], y ∈ [28, 60]}`. -/
def c2True (a b : ℝ) : ℝ := sSup ((fun p : ℝ × ℝ => c2Fun p.1 p.2) '' (Icc a b ×ˢ Icc 28 60))

/-- The window left ends `y_k = 50·1.5^k` of (H3) (`LU:145`). -/
def yWk (k : ℕ) : ℝ := 50 * (3 / 2) ^ k

/-- `sup {W(ln(y/y_c)) | y_c ∈ [a, b], y ∈ [y₀, y₁]}`. -/
def wSup (a b y0 y1 : ℝ) : ℝ := sSup ((fun p : ℝ × ℝ => WU (Real.log (p.2 / p.1))) '' (Icc a b ×ˢ Icc y0 y1))

/-- The window-`k` term of `c₃` on the cell `[a, b]`. -/
def c3Term (a b : ℝ) (k : ℕ) : ℝ :=
  wSup a b (yWk k) (3 / 2 * yWk k) * (3 / 2 * yWk k / 28) * DU (Real.log (yWk k)) * phiU (Real.log (yWk k))

/-- `c₃` on the `y_c`-cell `[a, b]` (five windows). -/
def c3True (a b : ℝ) : ℝ := ∑ k ∈ Finset.range 5, c3Term a b k

/-! ### Elementary facts -/

theorem continuous_WU : Continuous WU := by
  unfold WU
  exact Continuous.inv₀ (by fun_prop) fun s => by positivity

theorem continuous_DU : Continuous DU := by unfold DU; fun_prop

theorem continuous_phiU : Continuous phiU := by unfold phiU; fun_prop

theorem DU_pos (s : ℝ) : 0 < DU s := by unfold DU gU; positivity

theorem phiU_pos (s : ℝ) : 0 < phiU s := by unfold phiU; positivity

/-- `D` is nonincreasing. -/
theorem DU_anti {s t : ℝ} (h : s ≤ t) : DU t ≤ DU s := by
  unfold DU gU
  have := Real.exp_le_exp.2 (show -(4 * t) ≤ -(4 * s) by linarith)
  nlinarith

/-- `φ` is nonincreasing. -/
theorem phiU_anti {s t : ℝ} (h : s ≤ t) : phiU t ≤ phiU s := by
  unfold phiU Kb
  apply Real.exp_le_exp.2
  have := Real.exp_le_exp.2 (show -t ≤ -s by linarith)
  nlinarith

theorem c2Fun_nonneg {yc y : ℝ} (hy : 0 ≤ y) : 0 ≤ c2Fun yc y := by
  unfold c2Fun
  have := (WU_pos (Real.log (y / yc))).le
  have := DU_pos (Real.log y)
  have := phiU_pos (Real.log y)
  positivity

theorem continuousOn_log_div {a b y0 y1 : ℝ} (ha : 0 < a) (hy0 : 0 < y0) :
    ContinuousOn (fun p : ℝ × ℝ => Real.log (p.2 / p.1)) (Icc a b ×ˢ Icc y0 y1) :=
  (continuousOn_snd.div continuousOn_fst fun _ hp => (ha.trans_le hp.1.1).ne').log fun _ hp =>
    (div_pos (hy0.trans_le hp.2.1) (ha.trans_le hp.1.1)).ne'

theorem continuousOn_c2Fun {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (fun p : ℝ × ℝ => c2Fun p.1 p.2) (Icc a b ×ˢ Icc 28 60) := by
  have hl : ContinuousOn (fun p : ℝ × ℝ => Real.log p.2) (Icc a b ×ˢ Icc 28 60) :=
    continuousOn_snd.log fun p hp => (show (0 : ℝ) < p.2 by linarith [hp.2.1]).ne'
  unfold c2Fun
  exact ((((continuous_WU.comp_continuousOn (continuousOn_log_div ha (by norm_num))).mul
    (continuous_DU.comp_continuousOn hl)).mul (continuous_phiU.comp_continuousOn hl)).mul
    continuousOn_snd).div_const _

theorem bdd_c2 {a b : ℝ} (ha : 0 < a) :
    BddAbove ((fun p : ℝ × ℝ => c2Fun p.1 p.2) '' (Icc a b ×ˢ Icc 28 60)) :=
  (isCompact_Icc.prod isCompact_Icc).bddAbove_image (continuousOn_c2Fun ha)

theorem bdd_wSup {a b y0 y1 : ℝ} (ha : 0 < a) (hy0 : 0 < y0) :
    BddAbove ((fun p : ℝ × ℝ => WU (Real.log (p.2 / p.1))) '' (Icc a b ×ˢ Icc y0 y1)) :=
  (isCompact_Icc.prod isCompact_Icc).bddAbove_image
    (continuous_WU.comp_continuousOn (continuousOn_log_div ha hy0))

/-- Every value of the `c₂` profile on the cell is `≤ c2True`. -/
theorem le_c2True {a b yc y : ℝ} (ha : 0 < a) (hyc : yc ∈ Icc a b) (hy : y ∈ Icc (28 : ℝ) 60) :
    c2Fun yc y ≤ c2True a b :=
  le_csSup (bdd_c2 ha) ⟨(yc, y), ⟨hyc, hy⟩, rfl⟩

theorem le_wSup {a b y0 y1 yc y : ℝ} (ha : 0 < a) (hy0 : 0 < y0) (hyc : yc ∈ Icc a b) (hy : y ∈ Icc y0 y1) :
    WU (Real.log (y / yc)) ≤ wSup a b y0 y1 :=
  le_csSup (bdd_wSup ha hy0) ⟨(yc, y), ⟨hyc, hy⟩, rfl⟩

theorem c2True_nonneg {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : 0 ≤ c2True a b :=
  (c2Fun_nonneg (by norm_num)).trans (le_c2True ha ⟨le_rfl, hab⟩ ⟨le_rfl, (by norm_num : (28 : ℝ) ≤ 60)⟩)

theorem wSup_nonneg {a b y0 y1 : ℝ} (ha : 0 < a) (hab : a ≤ b) (hy0 : 0 < y0) (h01 : y0 ≤ y1) :
    0 ≤ wSup a b y0 y1 :=
  (WU_pos _).le.trans (le_wSup ha hy0 ⟨le_rfl, hab⟩ ⟨le_rfl, h01⟩)

theorem yWk_pos (k : ℕ) : 0 < yWk k := by unfold yWk; positivity

theorem c3Term_nonneg {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (k : ℕ) : 0 ≤ c3Term a b k := by
  unfold c3Term
  have h0 := yWk_pos k
  have := wSup_nonneg ha hab h0 (show yWk k ≤ 3 / 2 * yWk k by linarith)
  have := DU_pos (Real.log (yWk k))
  have := phiU_pos (Real.log (yWk k))
  positivity

theorem c3True_nonneg {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : 0 ≤ c3True a b :=
  Finset.sum_nonneg fun k _ => c3Term_nonneg ha hab k

/-! ### The link -/

/-- **Link of the 36 launch fields** (`c₂`, `c₃` per `y_c`-cell): the field of `Q` is at least the true quantity.
GENERATED by `U12/tools/gen_launch.py` from `u_export.json` (sha256 `0859f48fbda84bfd021f583b81e6c87384b51f66eeb9e2be6e89c12ac660743d`). -/
def LaunchLink (Q : UHairTrue) : Prop :=
  c2True (56 : ℝ) (60 : ℝ) ≤ Q.c2_c56_60 ∧ c3True (56 : ℝ) (60 : ℝ) ≤ Q.c3_c56_60 ∧
  c2True (60 : ℝ) (64 : ℝ) ≤ Q.c2_c60_64 ∧ c3True (60 : ℝ) (64 : ℝ) ≤ Q.c3_c60_64 ∧
  c2True (64 : ℝ) (70 : ℝ) ≤ Q.c2_c64_70 ∧ c3True (64 : ℝ) (70 : ℝ) ≤ Q.c3_c64_70 ∧
  c2True (70 : ℝ) (76 : ℝ) ≤ Q.c2_c70_76 ∧ c3True (70 : ℝ) (76 : ℝ) ≤ Q.c3_c70_76 ∧
  c2True (76 : ℝ) (84 : ℝ) ≤ Q.c2_c76_84 ∧ c3True (76 : ℝ) (84 : ℝ) ≤ Q.c3_c76_84 ∧
  c2True (84 : ℝ) (92 : ℝ) ≤ Q.c2_c84_92 ∧ c3True (84 : ℝ) (92 : ℝ) ≤ Q.c3_c84_92 ∧
  c2True (92 : ℝ) (100 : ℝ) ≤ Q.c2_c92_100 ∧ c3True (92 : ℝ) (100 : ℝ) ≤ Q.c3_c92_100 ∧
  c2True (100 : ℝ) (110 : ℝ) ≤ Q.c2_c100_110 ∧ c3True (100 : ℝ) (110 : ℝ) ≤ Q.c3_c100_110 ∧
  c2True (110 : ℝ) (120 : ℝ) ≤ Q.c2_c110_120 ∧ c3True (110 : ℝ) (120 : ℝ) ≤ Q.c3_c110_120 ∧
  c2True (120 : ℝ) (130 : ℝ) ≤ Q.c2_c120_130 ∧ c3True (120 : ℝ) (130 : ℝ) ≤ Q.c3_c120_130 ∧
  c2True (130 : ℝ) (140 : ℝ) ≤ Q.c2_c130_140 ∧ c3True (130 : ℝ) (140 : ℝ) ≤ Q.c3_c130_140 ∧
  c2True (140 : ℝ) (150 : ℝ) ≤ Q.c2_c140_150 ∧ c3True (140 : ℝ) (150 : ℝ) ≤ Q.c3_c140_150 ∧
  c2True (150 : ℝ) (159 : ℝ) ≤ Q.c2_c150_159 ∧ c3True (150 : ℝ) (159 : ℝ) ≤ Q.c3_c150_159 ∧
  c2True (159 : ℝ) (16867 / 100 : ℝ) ≤ Q.c2_c159_16867o100 ∧ c3True (159 : ℝ) (16867 / 100 : ℝ) ≤ Q.c3_c159_16867o100 ∧
  c2True (16867 / 100 : ℝ) (185 : ℝ) ≤ Q.c2_c16867o100_185 ∧ c3True (16867 / 100 : ℝ) (185 : ℝ) ≤ Q.c3_c16867o100_185 ∧
  c2True (185 : ℝ) (200 : ℝ) ≤ Q.c2_c185_200 ∧ c3True (185 : ℝ) (200 : ℝ) ≤ Q.c3_c185_200 ∧
  c2True (200 : ℝ) (220 : ℝ) ≤ Q.c2_c200_220 ∧ c3True (200 : ℝ) (220 : ℝ) ≤ Q.c3_c200_220 ∧
  c2True (220 : ℝ) (253 : ℝ) ≤ Q.c2_c220_253 ∧ c3True (220 : ℝ) (253 : ℝ) ≤ Q.c3_c220_253

end CWFlow.Hairclip.Step3.LemmaU.NumUHair
