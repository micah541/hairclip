import CWFlow.Hairclip.BSMembers
import CWFlow.Hairclip.U1.Defs
import CWFlow.Hairclip.Zone3V2.Numbers

/-!
# Zone III v2: typed statements (analysis lemmas as `Prop` definitions, not axioms)

The restatement of `Z0/Z0_REVIEW.md` §2–§3 with the final choices of gate GZ-H6 (`GZ_H6/GZ_H6_REPORT.md`; literals
`Zone3V2/Lit.lean`). Replaces, for new code, `Zone3/Assemble.lean`'s `Zone3GeomHyp`, `OverlapWitness`,
`OverlapCompat` (Z0 §1.2: they add nothing and are not provable by the paper's argument), `H6.H6Geom(Drift)` and
`LemmaU.LemmaWStep2Hyp` (do-not-use). Nothing existing is edited.

Statements (each a `Prop`; proofs are later units, after the Fable statement review):

* `axisAngle_statement` (unit **Z4a**): the `t₁` axis angles `|f(t₁, y)| ≤ AX_*` from `HandOffWith` ((H1) `α₁`,
  (H3), (H2f)).
* `frameChange_statement` (unit **Z0**, (A1)): two-cylinder frame change for one piece: slope composition,
  curvature identity, the `L²` piece bound `H6.piece`.
* `mirror_statement` (unit **Z5b**, (A4)): transport of (H5), B4 and the member deviations under a reflection
  symmetry `γ(s, 2c − φ) = conj γ(s, φ)` (`c = θ₀`, and `c = θend` by periodicity).
* `ufineStrip2_statement` (unit **Z4**, §3): U-fine ⇒ `H6.UFineStrip` on the strip `[146, 252)` with
  `(0.163, 0.051, 0.0589)`, route B.
* `h6GeomCone_v2_statement`, `h6GeomFar_v2_statement` (unit **Z5**, §2; split in v2b): the restated covering/transfer,
  with explicit premises (flow, symmetry, path bundle, (H5), B4, axis angles, U-fine strip; the far part also the
  far-order premise `hfar`), concluding `OBounds` with the v2 closure formulas. No `Horizon` premise (v2b, G-2).
* `b4Open_v2_statement` (unit **Z6**): the B4 component of `late_open`.

The consumer `memB4_closure_v2` (proved, `Zone3V2/Assemble.lean`) combines `ufineStrip2_statement`,
the two Z5 statements and N1 (`h6_numbers_v2`) into `OBounds` with the literals and `MemB4`.
-/

open Set Real Filter Topology
open scoped ComplexConjugate

noncomputable section

namespace CWFlow.Hairclip.Zone3V2

open CWFlow.Curve Step3 H6
open Gauge (Cyl GraphArc graphFn)
open LemmaO (dx)

/-! ### The strip and the axis angles -/

/-- **The v2 strip**: hand-off ray coordinate in `[R_lo + 1, 252) = [146, 252)` (frame `(ξ₁, λ₁)`). With the frame drift
`|ξ(τ) − ξ₁| ≤ 10⁻⁵λ₁` it lies inside the present-radius U-fine coverage `[145, 253]λ₁` (Z0 D4). -/
def stripSet2 (rayY : ℂ → ℝ) (xi1 lam1 : ℝ) : Set ℂ :=
  {z | Rlo + 1 ≤ rayY ((z - (xi1 : ℂ)) / (lam1 : ℂ)) ∧ rayY ((z - (xi1 : ℂ)) / (lam1 : ℂ)) < 252}

/-- **The `t₁` axis angles** of the members, as bounds on the hand-off ray slope `f`: on `[50, 300]` by `AX300`,
cone centres `[300, 380]` by `AXcone`, `[380, 490]` by `AX490`, far centres `[490, 640]` by `AX640`, `[640, 700]` by
`AX700` (GZ-H6 literal table; `|f(t₁, y)| ≤ U(α₁, y) + sup|v|`, monotone in `y`). -/
def AxisAngles (f : ℝ → ℝ) : Prop :=
  (∀ y ∈ Icc (50 : ℝ) 300, |f y| ≤ AX300) ∧ (∀ y ∈ Icc (300 : ℝ) 380, |f y| ≤ AXcone) ∧
    (∀ y ∈ Icc (380 : ℝ) 490, |f y| ≤ AX490) ∧ (∀ y ∈ Icc (490 : ℝ) 640, |f y| ≤ AX640) ∧
    (∀ y ∈ Icc (640 : ℝ) 700, |f y| ≤ AX700)

/-- **Z4a: the axis-angle lemma** from the hand-off (`HandOffWith.h1_alpha`, `.h3` on the windows `[y_w, 1.5y_w]`,
`y_w ∈ [50, 253.125]`, `.h2f` on `[60, 700]`): `|f| ≤ |U(α₁, y)| + |v|`, with `|v|` from the window Sobolev bound of
(H3) up to `379.6875` and from (H2f) (direct, or the Cauchy–Schwarz increment from `379.6875`) beyond.
Replaces Z0's estimate `0.0928` (evaluated at `379.6875`, not at the centre `380`). -/
def axisAngle_statement : Prop :=
  ∀ (S : Shrinker) (D : SlowData) (I : Set ℝ) (γ : ℝ × ℝ → ℂ) (θ₀ : ℝ) (P₁ : FramePt) (u θ h ϑ : ℝ → ℝ)
    (θend : ℝ),
    IsCDF I γ → P₁.t ∈ I → HandOffWith S D γ θ₀ P₁ u θ h ϑ θend → AxisAngles (slopeOf 700 h)

/-! ### (A1) Frame change -/

/-- The point of the plane over `(x, y)` in the cylinder units of `C` (= `H6.cylPt`). -/
abbrev cpt (C : Cyl) (x y : ℝ) : ℂ := cylPt C x y

/-- **Z0 / (A1): frame change for one piece.** A curve piece is the graph `x ↦ g_c(x)`, `x ∈ [p, q]`, over the
cylinder `C` and, through an increasing reparametrisation `x_m`, the graph `g_m` over the cylinder `M` with
`x_m([p, q]) ⊆ [−1, 1]`. The axes make the angle `β` (`cos β ≤ Re(e_c ē_m)`, `|Im(e_c ē_m)| ≤ sin β`), the `M`-slope is
`≤ s_m` and `arctan s_m + β < π/2`. Then on `[p, q]`:

* slope: `|g_c′| ≤ tan(arctan s_m + β)`;
* curvature (`L k` is frame-invariant up to the unit): `g_c″/(1 + g_c′²)^{3/2} = (L_c/L_m) g_m″(x_m)/(1 + g_m′(x_m)²)^{3/2}`;
* the `L²` piece bound of step 6: if moreover `|g_c′| ≤ s_c`, `|g_c″|/(1 + g_c′²)^{3/2} ≤ k_c`, `|g_m′| ≤ s_m` and
  `∫_{−1}^{1} g_m‴² ≤ n²`, then `(∫_p^q g_c‴²)^{1/2} ≤ piece(L_c, s_c, k_c, L_m, n, 0, s_m, L_c (q − p))`.

Derivatives of `g_c` are taken **within `[p, q]`** (`derivWithin`, `iteratedDerivWithin`; v2b, review R_ZS F-A2: a
slice of `graphFn` at `x = ±X` is only one-sided `C³`, matching `LemmaO.dx`), with `g_c` `C³` on `[p, q]`
(`ContDiffOn`); `g_m` is evaluated at interior points of its base and keeps two-sided derivatives. `0 ≤ n`
(v2b, F-A1: the statement is false for `n < 0`). `StrictMonoOn xm` is kept although it is implied by the angle
hypotheses (F-A3). -/
def frameChange_statement : Prop :=
  ∀ (C M : Cyl) (gc gm xm : ℝ → ℝ) (p q β sm sc kc n : ℝ),
    p < q → ContDiffOn ℝ 3 gc (Icc p q) → (∀ x ∈ Icc p q, ContDiffAt ℝ 3 gm (xm x)) →
    ContinuousOn xm (Icc p q) → StrictMonoOn xm (Icc p q) → MapsTo xm (Icc p q) (Icc (-1) 1) →
    (∀ x ∈ Icc p q, cpt C x (gc x) = cpt M (xm x) (gm (xm x))) →
    0 ≤ β → 0 ≤ sm → 0 ≤ n → Real.arctan sm + β < π / 2 →
    Real.cos β ≤ (C.e * conj M.e).re → |(C.e * conj M.e).im| ≤ Real.sin β →
    (∀ x ∈ Icc p q, |deriv gm (xm x)| ≤ sm) →
    (∀ x ∈ Icc p q, |derivWithin gc (Icc p q) x| ≤ Real.tan (Real.arctan sm + β)) ∧
    (∀ x ∈ Icc p q, iteratedDerivWithin 2 gc (Icc p q) x / (1 + derivWithin gc (Icc p q) x ^ 2) ^ ((3 : ℝ) / 2) =
        C.L / M.L * (iteratedDeriv 2 gm (xm x) / (1 + deriv gm (xm x) ^ 2) ^ ((3 : ℝ) / 2))) ∧
    ((∀ x ∈ Icc p q, |derivWithin gc (Icc p q) x| ≤ sc) →
      (∀ x ∈ Icc p q,
        |iteratedDerivWithin 2 gc (Icc p q) x| / (1 + derivWithin gc (Icc p q) x ^ 2) ^ ((3 : ℝ) / 2) ≤ kc) →
      (∀ x ∈ Icc (-1 : ℝ) 1, ContDiffAt ℝ 3 gm x) →
      ∫ x in (-1 : ℝ)..1, iteratedDeriv 3 gm x ^ 2 ≤ n ^ 2 →
      √(∫ x in p..q, iteratedDerivWithin 3 gc (Icc p q) x ^ 2) ≤ piece C.L sc kc M.L n 0 sm (C.L * (q - p)))

/-! ### (A4) Mirror members -/

/-- The mirror image of a cylinder under `z ↦ z̄` with the parameter reversed: origin `z̄₀`, axis `−ē` (so that
`ξ′(z̄) = −ξ(z)`, `η′(z̄) = η(z)`; the graph function becomes `x ↦ h(−x)`). -/
def Cyl.mirror (C : Cyl) : Cyl where
  z0 := conj C.z0
  e := -conj C.e
  L := C.L
  X := C.X
  norm_e := by rw [norm_neg, Complex.norm_conj]; exact C.norm_e
  L_pos := C.L_pos
  X_pos := C.X_pos

/-- The reflection `θ ↦ 2c − θ` of a set of centre parameters. -/
def reflectSet (c : ℝ) (Θ : Set ℝ) : Set ℝ := (fun θ => 2 * c - θ) '' Θ

/-- **Z5b / (A4): mirror members.** Under a reflection symmetry of the flow about the parameter `c` on `I`
(`c = θ₀` from `U1.SymAbout`; `c = θend = θ₀ ± π` from `SymAbout` and `2π`-periodicity), the Lemma O data (H5), the
a-priori bounds B4 and the member deviations of a family transport from the centres `Θ` to the reflected centres
`reflectSet c Θ` (the member cylinder at `2c − θ_c` is `Cyl.mirror` of the one at `θ_c`, arcs `[2c − up, 2c − um]`,
graph function `h(τ, −x)`). -/
def mirror_statement : Prop :=
  ∀ (I : Set ℝ) (γ : ℝ × ℝ → ℂ) (c : ℝ) (F : OFamily) (t₁ lam1 t : ℝ) (Θ : Set ℝ) (d : Dev),
    IsCDF I γ → Icc t₁ t ⊆ I → t₁ ≤ t → (∀ s ∈ I, ∀ φ, γ (s, 2 * c - φ) = conj (γ (s, φ))) →
    (OHandOff F γ t₁ lam1 Θ → OHandOff F γ t₁ lam1 (reflectSet c Θ)) ∧
    (OApriori F γ t₁ lam1 Θ t → OApriori F γ t₁ lam1 (reflectSet c Θ) t) ∧
    (MemberDev F γ t₁ lam1 Θ t d → MemberDev F γ t₁ lam1 (reflectSet c Θ) t d)

/-! ### The bootstrap-side premise bundle -/

/-- **The path premises on `[τ₁, τ']`** used by Z4 and Z5 (Z0 §2.3 (P1) "RayData"): `λ > 0`, the frame law, (F2),
`GS` + `G` (tip and ray charts, `OMembersAt`), and the identification of the hand-off centre parametrisation `ϑ₁`
with the ray chart at `τ₁` on `[14, 700]`. -/
structure PathData (S : Shrinker) (γ : ℝ × ℝ → ℂ) (θ₀ : ℝ) (B : BSData) (τ' : ℝ) : Prop where
  le : B.τ₁ ≤ τ'
  lam_pos : ∀ τ ∈ Icc B.τ₁ τ', 0 < B.lam τ
  frame : ∀ τ ∈ Icc B.τ₁ τ', FrameLaw B τ
  f2 : ∀ τ ∈ Icc B.τ₁ τ', MemF2 B τ
  reg : ∀ τ ∈ Icc B.τ₁ τ', MemReg S γ θ₀ B τ
  theta1 : ∀ y ∈ Icc yG0 700, B.ϑ₁ y = B.ϑ (B.τ₁, y)

/-- **Regularity of `v = f − U₁` on the two extended strip windows** (what `LemmaU.windowSobolev` asks, on
`[s_ρ − ln(150/145), s_ρ + ℓ₁]`, `ρ ∈ {150λ₁, (253/1.5)λ₁}`), for every `τ ∈ [τ₁, τ']`. Stated as a premise; whether
`MemReg`/U-1(d) already give it is a question for the review. -/
structure StripReg (B : BSData) (τ' : ℝ) : Prop where
  smooth : ∀ τ ∈ Icc B.τ₁ τ', ∀ ρ ∈ ({150 * B.lam1, 253 / (3 / 2) * B.lam1} : Set ℝ),
    ∀ s ∈ Icc (Real.log (ρ / B.lam τ) - Real.log (150 / 145)) (Real.log (ρ / B.lam τ) + ell1),
      ContDiffAt ℝ 3 (fun s => B.v τ (Real.exp s)) s
  integrable : ∀ τ ∈ Icc B.τ₁ τ', ∀ ρ ∈ ({150 * B.lam1, 253 / (3 / 2) * B.lam1} : Set ℝ), ∀ j < 3,
    IntervalIntegrable (fun s => PsiU B.lam1 (B.lam τ) ρ s * sDer j (B.v τ) s ^ 2)
      MeasureTheory.volume (Real.log 28) (Real.log (379.5 * B.lam1 / B.lam τ))

/-! ### Z4: the ray → cylinder step on the strip -/

/-- **Z4 (Z0 §3.2, route B; replaces `LemmaU.LemmaWStep2Hyp`).** U-fine on `[τ₁, τ']` (energies `≤ B̂^fine` for present
centres `ρ ∈ [150, 168.67]λ₁`) gives the U-fine strip bounds `(sS, kS, nS) = (0.163, 0.051, 0.0589)` on the strip
`[146, 252)` of every cone cylinder, for every graph arc through its centre and every cylinder time.

Premises: the flow (`IsCDF`, `[t₁, t(τ')] ⊆ I`), the path bundle, `|α(τ₁)| ≤ 1.5·10⁻⁴` (the profile `U₁`), (H5) and
B4 at `t(τ')` (arc identification), the `t₁` axis angles (route B: `sS = tan(arctan F₀ + arctan AX_cone)`), U-fine,
and `StripReg` (regularity of `v` on the extended windows). Proof content: time map; arc identification on the strip with the low-end
lemma (A3) (`Cover.lowEnd_cells`); extended window lemma with `wminExt` (`Strip.wminExt_le_WU`); pointwise and `L²`
conversion (`Strip.strip_numbers`). -/
def ufineStrip2_statement : Prop :=
  ∀ (S : Shrinker) (I : Set ℝ) (γ : ℝ × ℝ → ℂ) (θ₀ : ℝ) (B : BSData) (τ' : ℝ),
    IsCDF I γ → Icc B.t1 ((B.P τ').t) ⊆ I → PathData S γ θ₀ B τ' →
    |B.alpha B.τ₁| ≤ alpha1 →
    H5 γ B.t1 B.lam1 B.ϑ₁ B.θend → MemB4 γ B τ' →
    AxisAngles (B.f B.τ₁) →
    StripReg B τ' →
    UFine B Bf τ' →
    UFineStrip γ B.t1 B.lam1 B.ϑ₁ ((B.P τ').t) (stripSet2 S.rayY (B.P B.τ₁).xi B.lam1) sSLit kSLit nSLit

/-! ### Z5: the restated covering / transfer (v2b: split into a cone part and a far part) -/

/-- **Z5, cone part (`h6GeomCone_v2`, Z0 §2.1 with the GZ-H6 choices).** Under the flow, its reflection symmetry about
the tip parameter `θ₀`, the path bundle (ray chart, frame law, (F2), drift `≤ 10⁻⁵λ₁`), (H5), B4 at `t = t(τ')`,
`θend = θ₀ ± π`, the `t₁` axis angles, and U-fine strip bounds `(sS, kS, nS)` on the v2 strip, every cone member
satisfies on its whole base and on `[t₁, t]` the bounds `(coneSlope2, coneK2_2, coneK3_2)` at `devC`, `devF`.

v2b (review R_ZS G-2): no `Horizon`/`ā` premise. The member deviations `devC`, `devF` are obtained inside the proof
from (F2) in `PathData` (`Glue.frame_bounds` → `horizon_shift` → the shifted families, as `Glue.eta_far` does;
`(1/50)⁴/(1 − 4·10⁻⁶) ≤ 1.6001·10⁻⁷`, `(1/113)⁴/(1 − 4·10⁻⁶) ≤ 6.134·10⁻⁹`).

Proof content: covering of a cone base by strip ∪ members 300, 380, far 490 (cuts `252 / 340 / 420`), arc
identification, end-face drift, `frameChange_statement` per piece, the sums with piece lengths `Cover.*`.
The cone part does not use the far-order premise `hfar` (`ϑ₁ 490` is an end point of `farCentres`). -/
def h6GeomCone_v2_statement : Prop :=
  ∀ (S : Shrinker) (I : Set ℝ) (γ : ℝ × ℝ → ℂ) (θ₀ : ℝ) (B : BSData) (τ' sS kS nS : ℝ),
    IsCDF I γ → U1.SymAbout I γ θ₀ → Icc B.t1 ((B.P τ').t) ⊆ I → PathData S γ θ₀ B τ' →
    H5 γ B.t1 B.lam1 B.ϑ₁ B.θend → (B.θend = θ₀ + π ∨ B.θend = θ₀ - π) → MemB4 γ B τ' →
    AxisAngles (B.f B.τ₁) →
    0 ≤ sS → 0 ≤ kS → 0 ≤ nS →
    UFineStrip γ B.t1 B.lam1 B.ϑ₁ ((B.P τ').t) (stripSet2 S.rayY (B.P B.τ₁).xi B.lam1) sS kS nS →
    OBounds coneFam γ B.t1 B.lam1 (coneCentres B.ϑ₁) ((B.P τ').t)
        (coneSlope2 devC devF sS) (coneK2_2 devC devF kS) (coneK3_2 devC devF nS)

/-- **Z5, far part (`h6GeomFar_v2`).** As the cone part, for the far members: the bounds
`(farSlope2, farK2_2, farK3_2)` at `devC`, `devF` on `farCentres ϑ₁ θend`.

**Explicit premise `hfar : B.ϑ₁ 700 ∈ farCentres B.ϑ₁ B.θend`** (review R_ZS G-1): the far family contains the
chart range `[490, 700]`, i.e. the ray chart runs towards `θend` and does not pass it before `y = 700`. It is not a
consequence of the other premises (`HandOffWith.far_end` gives only `θend = θ₀ ± π` and an orientation sign) and has
no Lean producer today. It is kept as a separate, plainly named premise, **pending Micah's decision** whether it
becomes a hand-off hypothesis (step 4 certifies it in substance: the far rows run from base arclength 471 to the far
end) or is derived. With it, the side members at `ξ_F = ±145λ₁` of a far base are members (or mirror members) by the
Euclidean argument `210 > 146.84` (no arclength premise).

Proof content: far bases with centre `< 640`: cone 300, cone 380, far 490, own, upper side; centres `≥ 640`: own and
two side members at `ξ_F = ±145`, mirror members past `θend` (`mirror_statement` at `c = θend`); end-face drift,
`frameChange_statement` per piece, the sums. -/
def h6GeomFar_v2_statement : Prop :=
  ∀ (S : Shrinker) (I : Set ℝ) (γ : ℝ × ℝ → ℂ) (θ₀ : ℝ) (B : BSData) (τ' sS kS nS : ℝ),
    IsCDF I γ → U1.SymAbout I γ θ₀ → Icc B.t1 ((B.P τ').t) ⊆ I → PathData S γ θ₀ B τ' →
    H5 γ B.t1 B.lam1 B.ϑ₁ B.θend → (B.θend = θ₀ + π ∨ B.θend = θ₀ - π) →
    (hfar : B.ϑ₁ 700 ∈ farCentres B.ϑ₁ B.θend) →
    MemB4 γ B τ' →
    AxisAngles (B.f B.τ₁) →
    0 ≤ sS → 0 ≤ kS → 0 ≤ nS →
    UFineStrip γ B.t1 B.lam1 B.ϑ₁ ((B.P τ').t) (stripSet2 S.rayY (B.P B.τ₁).xi B.lam1) sS kS nS →
    OBounds farFam γ B.t1 B.lam1 (farCentres B.ϑ₁ B.θend) ((B.P τ').t)
        (farSlope2 devC devF) (farK2_2 devC devF) (farK3_2 devC devF)

/-! ### Z6: B4 open -/

/-- **Z6: B4 is open to the right** (the B4 component of `Glue/BootstrapInst.late_open_statement`). If at `σ` the
premises of `memB4_closure_v2` hold (so B4 holds at `σ` with the strict v2 bounds) and, on `[σ, ρ]`, `λ > 0`, the
frame law and `MemReg` hold, then B4 holds for all `τ ≥ σ` near `σ`. Proof content: strict `OBounds` at `σ`, arc
extension from `OMembersAt` in `MemG`, continuity of the graph functions in time (end slice), uniformly over the
(compact) centre sets.

v2b (review R_ZS G-3, G-2, G-1): `PathData` only at `σ` (what `late_open` supplies: `BS(σ)`, `MemReg` on `[τ₁, ρ]`);
on `[σ, ρ]` only `λ > 0`, `FrameLaw`, `MemReg`; no `|a| ≤ ā` premise; the far-order premise `hfar` as in
`h6GeomFar_v2_statement` (pending Micah's decision). -/
def b4Open_v2_statement : Prop :=
  ∀ (S : Shrinker) (I : Set ℝ) (γ : ℝ × ℝ → ℂ) (θ₀ : ℝ) (B : BSData) (σ ρ : ℝ),
    σ < ρ → IsCDF I γ → U1.SymAbout I γ θ₀ → Icc B.t1 ((B.P ρ).t) ⊆ I →
    PathData S γ θ₀ B σ →
    (∀ τ ∈ Icc σ ρ, 0 < B.lam τ ∧ FrameLaw B τ ∧ MemReg S γ θ₀ B τ) →
    |B.alpha B.τ₁| ≤ alpha1 →
    H5 γ B.t1 B.lam1 B.ϑ₁ B.θend → (B.θend = θ₀ + π ∨ B.θend = θ₀ - π) →
    (hfar : B.ϑ₁ 700 ∈ farCentres B.ϑ₁ B.θend) →
    MemB4 γ B σ → AxisAngles (B.f B.τ₁) → StripReg B σ → UFine B Bf σ →
    ∀ᶠ τ in 𝓝[≥] σ, MemB4 γ B τ

end CWFlow.Hairclip.Zone3V2
