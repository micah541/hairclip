import CWFlow.Hairclip.Zone3V2.Lit

/-!
# Zone III v2, N4: the covering arithmetic

`GZ_H6/gz_h6.py` (`Model.region`, `slope_int`, `low_end`, `cone_target`, `far_target_R1/R2`, `side_cover`), with the
Lean-shaped transcendental bounds of the gate (`cos a ≥ 1 − A²/2`, `sin a ≤ A` for `tan a = A`;
`tan(arctan a + arctan b) ≤ (a + b)/(1 − b²/2 − ab)`; `√(1 + s²) ≤ 1 + s²/2`) written out as rational formulas.
All quantities are in hand-off ray units (`λ₁`). **Only the arithmetic is proved here**; that these formulas bound the
geometric quantities (regions, heights, piece lengths, low-end `ξ_C`) is the analysis of units (A2)/(A3) (Z5a, Z4).

Deviation from the gate (safe side, recorded): every per-cell axis angle `A(y_b)` of the gate is replaced by the
literal envelope — `AXcone` on cone cells `[300, 380]`, `AX640` on far cells `[490, 640]`, `AX700` on `[640, 700]` —
so that the consumers need only the five axis-angle literals of `Z4a`. Margins: low-end `1.86` (gate `2.388`),
far-490 side piece `117.51 ≤ 120`, cone far-490 piece `110.95 ≤ 115`.
-/

noncomputable section

namespace CWFlow.Hairclip.Zone3V2

/-! ### Lean-shaped trigonometric bounds and the slope segments -/

/-- Lower bound of `cos a`, `tan a = A`. -/
def cosLo (A : ℝ) : ℝ := 1 - A ^ 2 / 2
/-- Upper bound of `tan(arctan a + arctan b)` (`H6.tanAdd_bounds` with `arctan b ≤ b`). -/
def tsumUp (a b : ℝ) : ℝ := (a + b) / (1 - b ^ 2 / 2 - a * b)
/-- Upper bound of `√(1 + s²)`. -/
def sqUp (s : ℝ) : ℝ := 1 + s ^ 2 / 2
/-- Half-length (ray units) of the region certainly covered by the present arc points `|x_m| ≤ 1` of a member with unit
`L`, `t₁` axis angle `≤ A`, `C⁰` deviation `d₀`: `L (cos a − (s₀ + d₀) sin a)`, `s₀ = 0.08`. -/
def regHalf (L A d0 : ℝ) : ℝ := L * (cosLo A - (0.08 + d0) * A)

/-- Cone `C⁰` deviation `0.00227`, far `0.00093` (`H6.cone_C0_dev`, `H6.far_C0_dev`). -/
def d0c : ℝ := 0.00227
/-- See `d0c`. -/
def d0f : ℝ := 0.00093

/-- Region half-lengths of members 300, 380 (cone) and 490 (far). -/
def h300 : ℝ := regHalf 50 AX300 d0c
/-- See `h300`. -/
def h380 : ℝ := regHalf 50 AXcone d0c
/-- See `h300`. -/
def h490 : ℝ := regHalf 113 AX490 d0f
/-- Upper end of the far-490 region. -/
def Y490hi : ℝ := 490 + h490

/-- Present ray slopes inside the conclusion regions of members 300, 380, 490:
`tan(arctan(s₀ + d₁) + arctan A)`. -/
def sl300 : ℝ := tsumUp (0.08 + 0.007481) AX300
/-- See `sl300`. -/
def sl380 : ℝ := tsumUp (0.08 + 0.007481) AXcone
/-- See `sl300`. -/
def sl490 : ℝ := tsumUp (0.08 + 0.0043727) AX490

/-- Overlap length of `[a, b]` and `[lo, hi]`. -/
def ovl (a b lo hi : ℝ) : ℝ := max 0 (min hi b - max lo a)

/-- Upper bound of `∫_a^b |slope| dY` over the slope segments: strip `[R_lo + 10⁻⁵, 253 − 10⁻⁵]` (slope `F₀`),
`[253 − 10⁻⁵, 340]` (member 300), `[340, 420]` (member 380), `[420, Y490hi]` (member 490). -/
def sint (a b : ℝ) : ℝ :=
  ovl a b (Rlo + 1e-5) (253 - 1e-5) * F0s + ovl a b (253 - 1e-5) 340 * sl300 + ovl a b 340 420 * sl380
    + ovl a b 420 Y490hi * sl490

/-- `sint` plus one extra segment `[lo, hi]` of slope `s` (the own region of a far member). -/
def sintX (a b lo hi s : ℝ) : ℝ := sint a b + ovl a b lo hi * s

/-! ### Regions and cut points -/

/-- Cut points `252 / 340 / 420` inside the conclusion regions (and the cone-300 region starts below the strip
end `253 − 10⁻⁵`). -/
theorem regions_cuts :
    300 - h300 ≤ 252 ∧ 300 - h300 ≤ 253 - 1e-5 ∧ 340 ≤ 300 + h300 ∧ 380 - h380 ≤ 340 ∧ 420 ≤ 380 + h380 ∧
      490 - h490 ≤ 420 := by
  norm_num [h300, h380, h490, regHalf, cosLo, AX300, AXcone, AX490, d0c, d0f]

/-- Cone base upper end (`y_c ≤ 380`, `x = +3`, arc height `(d₀ + ¾)·50`) inside the far-490 region. -/
theorem cone_base_hi : 380 + 150 + (d0c + 0.75) * 50 * AXcone ≤ Y490hi := by
  norm_num [Y490hi, h490, regHalf, cosLo, AXcone, AX490, d0c, d0f]

/-! ### Low-end lemma (A3) numbers -/

/-- Bound on `ξ_C` of the present ray-chart point at hand-off ray coordinate `R_lo + 1 = 146`, for a cone member with
centre in `[ya, yb]`. -/
def lowEndXi (ya yb : ℝ) : ℝ :=
  -(ya - (Rlo + 1)) * cosLo AXcone + (sint (Rlo + 1) yb + 50 * d0c * sqUp sl380) * AXcone

/-- **Low-end numbers**: for every cell `[300 + 5k, 305 + 5k]`, `k < 16`, `ξ_C ≤ −151.86 < −150`. -/
theorem lowEnd_cells : ∀ k : ℕ, k < 16 → lowEndXi (300 + 5 * k) (305 + 5 * k) ≤ -151.86 := by
  intro k hk
  interval_cases k <;>
    norm_num [lowEndXi, sint, ovl, max_def, min_def, Rlo, F0s, sl300, sl380, sl490, tsumUp, Y490hi, h490,
      regHalf, cosLo, sqUp, AX300, AXcone, AX490, d0c, d0f]

/-! ### Cone piece lengths -/

/-- Cone pieces of members 300 and 380 (`x_c`-length). -/
theorem cone_pieces_300_380 : 88 + sint 252 340 * AXcone ≤ lenC300 ∧ 80 + sint 340 420 * AXcone ≤ lenC380 := by
  norm_num [sint, ovl, max_def, min_def, Rlo, F0s, sl300, sl380, sl490, tsumUp, Y490hi, h490, regHalf, cosLo,
    AX300, AXcone, AX490, d0f, lenC300, lenC380]

/-- Cone piece of far member 490, cell `[ya, yb]`. -/
def coneP490 (ya yb : ℝ) : ℝ :=
  150 - ((420 - yb) * cosLo AXcone - (sint ya 420 + 50 * d0c * sqUp sl380) * AXcone)

theorem cone_piece_490 : ∀ k : ℕ, k < 16 → coneP490 (300 + 5 * k) (305 + 5 * k) ≤ lenC490 := by
  intro k hk
  interval_cases k <;>
    norm_num [coneP490, sint, ovl, max_def, min_def, Rlo, F0s, sl300, sl380, sl490, tsumUp, Y490hi, h490,
      regHalf, cosLo, sqUp, AX300, AXcone, AX490, d0c, d0f, lenC490]

/-! ### Far bases, regime R1 (centres `[490, 640]`) -/

/-- Own-region half-length and slope of a far member with centre in `[490, 640]`. -/
def hF : ℝ := regHalf 113 AX640 d0f
/-- See `hF`. -/
def sF : ℝ := tsumUp (0.08 + 0.0043727) AX640
/-- Centre height term `113 d₀ √(1 + s_F²)`. -/
def cenF : ℝ := 113 * d0f * sqUp sF

/-- Far piece of cone member 300, cell `[ya, yb]`. -/
def farP300 (ya yb : ℝ) : ℝ := 226 + ((340 - ya) * cosLo AX640 + (sintX 340 yb (yb - hF) yb sF + cenF) * AX640)
/-- Far piece of far member 490 as the lower side, cell `[ya, yb]`. -/
def farP490 (yb : ℝ) : ℝ := (yb - 420) - 113 + (sintX 420 yb (yb - hF) yb sF + cenF) * AX640

/-- **Far regime R1 numbers**, cells `[490 + 5k, 495 + 5k]`, `k < 30`: cell width `≤ hF`; own region meets the far-490
region; base lower end `> 252` (far bases never meet the strip); own region lower end inside the far-490 region;
pieces `≤ 100` (cone 300), `≤ 120` (far 490). -/
theorem far_R1_cells : ∀ k : ℕ, k < 30 →
    (5 : ℝ) ≤ hF ∧ (495 + 5 * k) - hF ≤ Y490hi ∧
    (252 : ℝ) < (490 + 5 * k) - 226 - (d0f + 0.5) * 113 * AX640 ∧
    (495 + 5 * k) - 113 * cosLo AX640 + (0.08 + d0f) * 113 * AX640 ≤ Y490hi ∧
    farP300 (490 + 5 * k) (495 + 5 * k) ≤ lenF300 ∧ farP490 (495 + 5 * k) ≤ lenFside := by
  intro k hk
  interval_cases k <;>
    norm_num [farP300, farP490, sintX, sint, ovl, max_def, min_def, hF, sF, cenF, Rlo, F0s, sl300, sl380, sl490,
      tsumUp, Y490hi, h490, regHalf, cosLo, sqUp, AX300, AXcone, AX490, AX640, d0c, d0f, lenF300, lenFside]

/-- Far piece of cone member 380 (`≤ 85`). -/
theorem far_piece_380 : 80 + sint 340 420 * AX640 ≤ lenF380 := by
  norm_num [sint, ovl, max_def, min_def, Rlo, F0s, sl300, sl380, sl490, tsumUp, Y490hi, h490, regHalf, cosLo,
    AX300, AXcone, AX490, AX640, d0f, lenF380]

/-! ### Far bases, regime R2 and the side members -/

/-- Regime R2 (centres `≥ 640`, up to ray `700`): the lower side member at `ξ_F = −145` has `t₁` ray coordinate
`≥ y_F − 145 − s₀·145·A ≥ 492.97 ≥ 490`, so it is a far member. -/
theorem far_R2_side : ∀ ya : ℝ, 640 ≤ ya → (490 : ℝ) ≤ ya - sideOff - 0.08 * sideOff * AX700 := by
  intro ya h
  have : (0 : ℝ) ≤ ya - 640 := by linarith
  norm_num [sideOff, AX700]; linarith

/-- The side member at `ξ_F = ±145` covers `[113, 226]` in `ξ_F` (its region half-length is
`113(cos a − (s₀ + d₀) sin a)` with `tan a ≤ s₀`). -/
theorem side_cover : sideOff - regHalf 113 0.08 d0f ≤ 113 ∧ 226 ≤ sideOff + regHalf 113 0.08 d0f := by
  norm_num [sideOff, regHalf, cosLo, d0f]

/-! ## Axiom audit -/

/-- info: 'CWFlow.Hairclip.Zone3V2.regions_cuts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms regions_cuts
/-- info: 'CWFlow.Hairclip.Zone3V2.lowEnd_cells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lowEnd_cells
/-- info: 'CWFlow.Hairclip.Zone3V2.cone_piece_490' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cone_piece_490
/-- info: 'CWFlow.Hairclip.Zone3V2.far_R1_cells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms far_R1_cells

end CWFlow.Hairclip.Zone3V2
