import CWFlow.Hairclip.Bootstrap
import CWFlow.Hairclip.Glue.EndConv
import CWFlow.Hairclip.Cells.BSBridge
import CWFlow.Hairclip.Cells.CellsB1

/-!
# G1: the concrete `BootstrapData` of the step-3 bootstrap (scaffold)

`GAPS.md`, gap G1. `bootstrap_closure` (`Bootstrap.lean:121`) is abstract; here it is instantiated with the members
of `BSMembers.lean`. Source of the split: `bootstrap_v44.tex:46, 96–102` and the docstrings of
`BSMembers.lean:238–250`.

## Encoding

* `Reg := MemReg` (GS and G), `NoGap := MemNoGap` (B1(a,b)), as in `BSMembers.lean:238, 249`.
* `Late := MemF1 ∧ MemB3Ua ∧ MemB4`. **Deviation from `BSMembers.lean:241`:** B4 (`Defs2Families.lean:171`) is
  an existence statement (graph arcs on `[t₁, t(τ)]` with the bounds of Lemma O), not an inequality `Q(τ) ≤ c` for
  a real function `Q`; like (F1) and B3U(a) it is closed/opened by continuity *inside* the member (the arcs of G at
  `σ` exist by `Reg σ`, the bounds pass to the limit; strict OBounds of D5b/H6 give openness). So it goes to `Late`.
* The scalar members B1(c), (F2), B2′ (sup part), B2′ (energies), B3U(b,c) are the family `Q i τ ≤ c i`, `i : BSIdx`
  (7 indices). Every pointwise bound `g ≤ a` on a set is **normalised** to `g / a ≤ 1` and the group of a member is
  the `max` of the **clipped suprema** `supR s (g / a)` (`supR` caps at `2` and floors at `0`, so the supremum
  is always finite and `supR s f ≤ c ↔ ∀ x ∈ s, f x ≤ c` for `0 ≤ c < 2`, `supR_le_iff`). Hence `c i = 1` and
  `c' i` is the certified **worst ratio** of the member (`bootstrap_v44.tex:57–61`, `numbers_A_v44.tex`). The
  energies `E^A_j ≤ 2Ê^A_j` are kept unnormalised (`c = 2Ê^A_j`, `c' = Ê^A_j`, the improvement of (K1)).
* `bs_iff`: `D.BS σ ↔ Step3.BS … σ` exactly (no loss).

## Status (12 fields)
Proved: `start` (via `start_of_eq`, from `↑τ₁ < τm` of `modulation_bc`), `gap` (from `0 < Ê^A_j`), `first_touch`
(via `Cells.firstTouch_of_cells`, given `TrajObligation` — itself open, G4). Open (`*_statement` below, each a
proof obligation, **not** an assumption of any final theorem): `init_reg`, `init_gap`, `init_late`, `improve`,
`reg_closed`, `reg_open`, `cont_left`, `cont_right`, `late_closed`, `late_open`.
-/

open Set Filter Topology
open scoped ENNReal

noncomputable section

namespace CWFlow.Hairclip.Glue

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.M1

/-! ### Clipped suprema -/

/-- The supremum of `f` over `s`, with `f` capped at `2` and the value `0` adjoined (always finite). -/
def supR {X : Type*} (s : Set X) (f : X → ℝ) : ℝ :=
  sSup (insert 0 ((fun x => min (f x) 2) '' s))

theorem supR_le_iff {X : Type*} {s : Set X} {f : X → ℝ} {c : ℝ} (h0 : 0 ≤ c) (h2 : c < 2) :
    supR s f ≤ c ↔ ∀ x ∈ s, f x ≤ c := by
  have hbdd : BddAbove (insert (0 : ℝ) ((fun x => min (f x) 2) '' s)) := by
    refine ⟨2, ?_⟩
    rintro _ (rfl | ⟨x, -, rfl⟩)
    · norm_num
    · exact min_le_right _ _
  constructor
  · intro h x hx
    have hm : min (f x) 2 ≤ c := (le_csSup hbdd (Or.inr ⟨x, hx, rfl⟩)).trans h
    rcases min_le_iff.1 hm with h' | h'
    · exact h'
    · exact absurd h' (not_le.2 h2)
  · intro h
    apply csSup_le (insert_nonempty _ _)
    rintro _ (rfl | ⟨x, hx, rfl⟩)
    · exact h0
    · exact (min_le_left _ _).trans (h x hx)

theorem supR_le_one {X : Type*} {s : Set X} {f : X → ℝ} : supR s f ≤ 1 ↔ ∀ x ∈ s, f x ≤ 1 :=
  supR_le_iff zero_le_one one_lt_two

/-! ### The index type and the scalar quantities -/

/-- The scalar members with a uniform gap: B1(c), (F2), B2′ (sup part), B2′ energy `j`, B3U(b,c). -/
inductive BSIdx where
  | b1c
  | f2
  | b2core
  | b2E (j : Fin 3)
  | b3bc
  deriving DecidableEq, Fintype

section quantities

variable (S : Shrinker) (Ds : SlowData) (B : BSData)

/-- B1(c), normalised: `≤ 1` iff `B1cBox` (`BSMembers.lean:181`). -/
def qB1c (τ : ℝ) : ℝ :=
  let α := B.alpha τ
  let w := B.w Ds τ
  max (|α| / 2.5e-4) <|
  max (supR (Icc (10.25 : ℝ) 16.25) fun x => max |w x| |wD1 w x| / 1e-3) <|
  max (supR (Icc (16.25 : ℝ) 60) fun x => |wD1 w x| / 0.02) <|
  max (supR (Icc (0 : ℝ) 34.25) fun x => |w x| / 0.02) <|
  max (supR (Icc (34.25 : ℝ) 60) fun x => |w x| / (1 / 2)) <|
  max (supR (Icc (0 : ℝ) 8) fun x => max |w x| |wD1 w x| / 1e-4) <|
  max (supR (Icc (16.25 : ℝ) 31.25) fun x => max |w x| |wD1 w x| / 0.01) <|
  max (|α| / 1e-3) <|
  max (|α| / 5e-4) <|
  max (shapeRhoSq S w 0 / (1e-3) ^ 2) <|
  max (shapeRhoSq S w 1 / (1e-3) ^ 2) <|
  supR (Icc S.xChi0 S.xChi1) fun x => max |w x| (max |wD1 w x| |wD2 w x|) / 0.02

/-- (F2), normalised. -/
def qF2 (τ : ℝ) : ℝ := max (|B.a τ| / 1e-6) (|B.b τ| / 1e-6)

/-- B2′ without the energies (`s0, s1, f0, f1`), normalised. -/
def qB2core (τ : ℝ) : ℝ :=
  max (supR (Icc (28 : ℝ) 60 ×ˢ Icc (28 : ℝ) 60) fun p =>
      (|B.vA τ p.1| + |dProf Ds (B.alpha τ) p.2|) / 0.0153) <|
  max (supR (Icc (34.25 : ℝ) 60) fun x => yOf x * |wD2 (B.w Ds τ) x| / 0.6) <|
  max (supR (Icc (28 : ℝ) 60) fun y => |B.f τ y| / 0.11) <|
  supR (Icc (28 : ℝ) 60) fun y => |B.fD τ y| / 0.52

/-- B3U(b,c), normalised, on `{y ≥ 56, λ(τ) y < r_χ λ₁}`. -/
def qB3bc (τ : ℝ) : ℝ :=
  supR {y : ℝ | 56 ≤ y ∧ B.lam τ * y < rChi * B.lam1} fun y =>
    max (|B.f τ y| / 0.15) (max (|B.fD τ y| / 0.52) (|B.v τ y| / 0.16))

/-- The scalar member functions `Q i`. -/
def bsQ : BSIdx → ℝ → ℝ
  | .b1c => qB1c S Ds B
  | .f2 => qF2 B
  | .b2core => qB2core Ds B
  | .b2E j => fun τ => energyA (B.vA τ) j
  | .b3bc => qB3bc B

end quantities

/-- The bootstrap bounds `c i`. -/
def bsC (K : BSConsts) : BSIdx → ℝ
  | .b2E j => 2 * K.Eh j
  | _ => 1

/-- The improved bounds `c' i`. Only `c' < c` is used (`bs_gap`), so `c'` is chosen with room (TAKEOVER DESIGN1
decision D6, Dec 8 2026): B1(c) `0.9`, (F2) `0.5`, B2′ core `0.6`, B2′ energy `E^A ≤ Ê^A` ((K1)), B3U(b,c) `0.52`
(`LemmaU.qB3bc_le_052` proves it from U-crude alone; with U-fine `≤ 0.48`, `LemmaU.qB3bc_le_048`). The certified
worst ratios are smaller: B1(c) `0.7892` (`\BdV`, `box_hypotheses.max_ratio`); (F2) `ā = 2.14039·10⁻⁷` against
`10⁻⁶`; B2′ core `×2.116` (worst of `×2.116, 5.745, 4.407, 5.450`); B3U(b,c) `0.449411` per cell (certificate
U_cert_v36_pass2.json; see GAPS.md). (Before D6: `0.79, 0.2141, 0.473, 0.48`.) -/
def bsC' (K : BSConsts) : BSIdx → ℝ
  | .b1c => 0.9
  | .f2 => 0.5
  | .b2core => 0.6
  | .b2E j => K.Eh j
  | .b3bc => 0.52

/-- The late members: (F1), B3U(a), B4. -/
def LateMem (γ : ℝ × ℝ → ℂ) (B : BSData) (K : BSConsts) (τ : ℝ) : Prop :=
  MemF1 B K τ ∧ MemB3Ua B K τ ∧ MemB4 γ B τ

/-- **The step-3 bootstrap data.** -/
def bsBootstrapData (S : Shrinker) (Ds : SlowData) (γ : ℝ × ℝ → ℂ) (θ₀ : ℝ) (B : BSData) (K : BSConsts)
    (τmod : WithTop ℝ) : BootstrapData BSIdx where
  τ₁ := B.τ₁
  τmod := τmod
  Reg := MemReg S γ θ₀ B
  Q := bsQ S Ds B
  c := bsC K
  c' := bsC' K
  Late := LateMem γ B K
  NoGap := MemNoGap S Ds B K

/-! ### The encoding is exact -/

section exact

variable {S : Shrinker} {Ds : SlowData} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ} {B : BSData} {K : BSConsts}
  {τmod : WithTop ℝ}

theorem BSIdx.forall_iff {P : BSIdx → Prop} :
    (∀ i, P i) ↔ P .b1c ∧ P .f2 ∧ P .b2core ∧ (∀ j, P (.b2E j)) ∧ P .b3bc :=
  ⟨fun h => ⟨h _, h _, h _, fun _ => h _, h _⟩, fun ⟨h1, h2, h3, h4, h5⟩ i => by
    cases i
    exacts [h1, h2, h3, h4 _, h5]⟩

theorem qB1c_le_one (τ : ℝ) : qB1c S Ds B τ ≤ 1 ↔ MemB1c S Ds B τ := by
  unfold qB1c MemB1c
  simp (disch := positivity) only [max_le_iff, supR_le_one, div_le_one]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
    exact ⟨h1, h2, h3, h4, h5, h6, ⟨h7, h8⟩, ⟨h9, h10, h11, h12⟩⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, ⟨h7, h8⟩, ⟨h9, h10, h11, h12⟩⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩

theorem qF2_le_one (τ : ℝ) : qF2 B τ ≤ 1 ↔ MemF2 B τ := by
  unfold qF2 MemF2
  simp (disch := positivity) only [max_le_iff, div_le_one]

theorem qB2core_le_one (τ : ℝ) : qB2core Ds B τ ≤ 1 ↔
    (∀ y ∈ Icc (28 : ℝ) 60, ∀ y' ∈ Icc (28 : ℝ) 60, |B.vA τ y| + |dProf Ds (B.alpha τ) y'| ≤ 0.0153) ∧
    (∀ x ∈ Icc (34.25 : ℝ) 60, yOf x * |wD2 (B.w Ds τ) x| ≤ 0.6) ∧
    (∀ y ∈ Icc (28 : ℝ) 60, |B.f τ y| ≤ 0.11) ∧ (∀ y ∈ Icc (28 : ℝ) 60, |B.fD τ y| ≤ 0.52) := by
  unfold qB2core
  simp (disch := positivity) only [max_le_iff, supR_le_one, div_le_one]
  refine and_congr_left fun _ => ?_
  exact ⟨fun h y hy y' hy' => h (y, y') ⟨hy, hy'⟩, fun h p hp => h p.1 hp.1 p.2 hp.2⟩

theorem qB3bc_le_one (τ : ℝ) : qB3bc B τ ≤ 1 ↔ MemB3Ubc B τ := by
  unfold qB3bc MemB3Ubc
  simp (disch := positivity) only [max_le_iff, supR_le_one, div_le_one]
  exact ⟨fun h y h1 h2 => h y ⟨h1, h2⟩, fun h y hy => h y hy.1 hy.2⟩

/-- **The scalar family is exactly B1(c) ∧ (F2) ∧ B2′ ∧ B3U(b,c).** -/
theorem scalar_iff (τ : ℝ) :
    (∀ i, bsQ S Ds B i τ ≤ bsC K i) ↔
      MemB1c S Ds B τ ∧ MemF2 B τ ∧ MemB2 Ds B K τ ∧ MemB3Ubc B τ := by
  rw [BSIdx.forall_iff]
  simp only [bsQ, bsC]
  rw [qB1c_le_one, qF2_le_one, qB2core_le_one, qB3bc_le_one]
  constructor
  · rintro ⟨h1, h2, ⟨s0, s1, f0, f1⟩, hE, h5⟩
    exact ⟨h1, h2, ⟨s0, s1, f0, f1, fun j hj => hE ⟨j, hj⟩⟩, h5⟩
  · rintro ⟨h1, h2, hB2, h5⟩
    exact ⟨h1, h2, ⟨hB2.s0, hB2.s1, hB2.f0, hB2.f1⟩, fun j => hB2.energy j j.2, h5⟩

theorem others_iff (τ : ℝ) :
    (bsBootstrapData S Ds γ θ₀ B K τmod).Others τ ↔ Cells.MemOthers S Ds γ θ₀ B K τ := by
  show MemReg S γ θ₀ B τ ∧ (∀ i, bsQ S Ds B i τ ≤ bsC K i) ∧ LateMem γ B K τ ↔ _
  rw [scalar_iff]
  unfold Cells.MemOthers MemScalar MemLate LateMem
  constructor
  · rintro ⟨hR, ⟨h1, h2, h3, h4⟩, hF1, hU, hB4⟩
    exact ⟨hR, ⟨h1, h2, h3, h4, hB4⟩, hF1, hU⟩
  · rintro ⟨hR, ⟨h1, h2, h3, h4, hB4⟩, hF1, hU⟩
    exact ⟨hR, ⟨h1, h2, h3, h4⟩, hF1, hU, hB4⟩

theorem mem_iff (τ : ℝ) :
    (bsBootstrapData S Ds γ θ₀ B K τmod).Mem τ ↔ Step3.Mem S Ds γ θ₀ B K τ := by
  show (bsBootstrapData S Ds γ θ₀ B K τmod).Others τ ∧ MemNoGap S Ds B K τ ↔ _
  rw [others_iff]
  unfold Cells.MemOthers Step3.Mem
  exact ⟨fun ⟨⟨a, b, c⟩, d⟩ => ⟨a, b, c, d⟩, fun ⟨a, b, c, d⟩ => ⟨⟨a, b, c⟩, d⟩⟩

/-- **`D.BS σ ↔ Step3.BS σ`**: the abstract bootstrap set of the data is the real one. -/
theorem bs_iff (σ : ℝ) :
    (bsBootstrapData S Ds γ θ₀ B K τmod).BS σ ↔ Step3.BS S Ds γ θ₀ B K σ :=
  forall₂_congr fun τ _ => mem_iff τ

/-! ### The proved fields -/

/-- `gap`: the improved constants are strictly smaller (needs only `0 < Ê^A_j`, certified numbers). -/
theorem bs_gap (hEh : ∀ j : Fin 3, 0 < K.Eh j) : ∀ i, bsC' K i < bsC K i := by
  intro i
  rcases i with _ | _ | _ | j | _
  · simp only [bsC', bsC]; norm_num
  · simp only [bsC', bsC]; norm_num
  · simp only [bsC', bsC]; norm_num
  · simp only [bsC', bsC]; linarith [hEh j]
  · simp only [bsC', bsC]; norm_num

/-- `start`, from the modulation interval `[τ₁, τm)` of `U1P.modulation_bc` (`↑τ₁ < τm`). -/
theorem bs_start {τm : EReal} (h : (B.τ₁ : EReal) < τm) :
    ((bsBootstrapData S Ds γ θ₀ B K (toWithTop τm)).τ₁ : WithTop ℝ) <
      (bsBootstrapData S Ds γ θ₀ B K (toWithTop τm)).τmod :=
  start_of_eq _ rfl rfl h

/-- `first_touch`, via `Cells.firstTouch_of_cells` (`Cells/BSBridge.lean:71`) and `Cells.cells_B1`. The
trajectory obligation `hO` is open (G4); `hC` is Cert3; `hT` is a kernel check (`tableCheck_A15` for A15). -/
theorem bs_first_touch {T : Cells.Table} {totS : Cells.Rhs} {K₀ : BSConsts}
    (hT : T.tableCheck = true) (hC : Cells.CellsCert totS T) (hJ : Cells.JointScaling totS)
    (hO : Cells.TrajObligation S Ds γ θ₀ B K₀ τmod T totS) :
    ∀ σ : ℝ, (σ : WithTop ℝ) < (bsBootstrapData S Ds γ θ₀ B (Cells.bsConsts T B.τ₁ K₀) τmod).τmod →
      (∀ τ ∈ Icc (bsBootstrapData S Ds γ θ₀ B (Cells.bsConsts T B.τ₁ K₀) τmod).τ₁ σ,
        (bsBootstrapData S Ds γ θ₀ B (Cells.bsConsts T B.τ₁ K₀) τmod).Others τ) →
      ∀ τ ∈ Icc (bsBootstrapData S Ds γ θ₀ B (Cells.bsConsts T B.τ₁ K₀) τmod).τ₁ σ,
        (bsBootstrapData S Ds γ θ₀ B (Cells.bsConsts T B.τ₁ K₀) τmod).NoGap τ :=
  fun σ hσ hO' => Cells.firstTouch_of_cells (Cells.cells_B1 T) hT hC hJ hO σ hσ
    fun τ hτ => (others_iff τ).1 (hO' τ hτ)

end exact

/-! ### The open fields, as named proof obligations

None of these is assumed by a final theorem of the project; each is an open gap (GAPS.md G1) whose producer is
named in its docstring. They are stated in the `Step3` vocabulary; `bootstrapHyp_of_fields` translates. -/

section statements

variable (S : Shrinker) (Ds : SlowData) (γ : ℝ × ℝ → ℂ) (θ₀ : ℝ) (B : BSData) (K : BSConsts)
  (τmod : WithTop ℝ)

/-- **Open (init_reg).** GS and G at `τ₁`. Producers: GS-1 (`GS_tau1.json`, hand-off) for `MemGS`;
`HandOffWith.isCharts_τ₁` (`BSMembers.lean:318`) for the chart part of G. Missing: identification of the hand-off
witnesses with `B.u, B.θ, B.h, B.ϑ` at `τ₁`; `|f| ≤ ½` on `[14, 700]` from (H4)/(K6); `OMembersAt` at `t₁`
(from `OHandOff`, `Defs2Families.lean`). Size: small–medium; depends on G6b (hand-off data). -/
def init_reg_statement : Prop := MemReg S γ θ₀ B B.τ₁

/-- **Open (init_gap).** The scalar members at `τ₁` (by `scalar_iff`, equivalent to `∀ i, Q i τ₁ ≤ c i`).
Producers: B1(c) by the first cell's box assertion (`closure.box_assert`; no Lean producer); (F2) by the
modulation lemma at the hand-off state; B2′, B3U(b,c) by (K6) and (H2)–(H5) (`lemmaU_v44.tex:451, 460`). Missing:
all Lean statements of these hand-off implications (Cert4 numbers + a Sobolev lemma). Size: medium. -/
def init_gap_statement : Prop :=
  MemB1c S Ds B B.τ₁ ∧ MemF2 B B.τ₁ ∧ MemB2 Ds B K B.τ₁ ∧ MemB3Ubc B B.τ₁

/-- **Open (init_late).** (F1) at `τ₁` (windows of length `0`: trivial modulo `0 ≤ C0_k`), B3U(a) at `τ₁` by
Lemma launch (a) and (K2) (`lemmaU_v44.tex:460`), B4 at `t₁` by (H5)/(K6). Producers: none in Lean. Size: small
for (F1), medium for B3U(a) (G2) and B4 (hand-off cone data). -/
def init_late_statement : Prop := LateMem γ B K B.τ₁

/-- **Open (improve), the implication step.** Under `BS(σ)`: every B1(c) box quantity `≤ 0.9 ×` its bound,
`|a|, |b| ≤ 0.5·10⁻⁶`, B2′ core `≤ 0.6 ×`, `E^A_j ≤ Ê^A_j`, B3U(b,c) `≤ 0.52 ×` (the `c'` of `bsC'`). Intended producers:
B1(c): verifier asserted boxes (no Lean producer; needs B1(b) ⇒ boxes via Sobolev, Cert3 table);
(F2): D1 `mod_sups` (none); B2′/energies: `SA_theorem_holdsT` (`SAD1/CoreChartProof.lean:158`) via
`SAHypT` (28 state fields, unproduced) and `lemmaU_closure` (`LemmaU/Closure.lean:240`; currently returns its own
`LemmaUHyp.energy_*` hypotheses, G2); B3U(b,c): Lemma W (`ufineStrip_of_ufine`, `LemmaU/Closure.lean:331`, G3).
Size: large (it is the analytic core of step 3); consumes G2, G3, G4. -/
def improve_statement : Prop :=
  ∀ σ : ℝ, (σ : WithTop ℝ) < τmod → Step3.BS S Ds γ θ₀ B K σ →
    ∀ i, ∀ τ ∈ Icc B.τ₁ σ, bsQ S Ds B i τ ≤ bsC' K i

/-- **Open (reg_closed).** GS and G at `σ` from the members on `[τ₁, σ)`. Producers: GS-4 =
`U1P.gs_limit_frame` (`U1P/GS4D.lean:41`), `U1P.gs_limit_curve` (`U1P/GS4C.lean:34`), uniqueness `GSo_unique`
(`GSUnique.lean:255`); G: Lemma `C:lem:G` (no Lean producer). Missing: the strict GS-2 bounds along the path (GS-2
in Lean), the G lemma, flow smoothness at `t(σ)` (G6). Size: medium–large. -/
def reg_closed_statement : Prop :=
  ∀ σ : ℝ, B.τ₁ < σ → (σ : WithTop ℝ) < τmod →
    (∀ τ ∈ Ico B.τ₁ σ, Step3.Mem S Ds γ θ₀ B K τ) → MemReg S γ θ₀ B σ

/-- **Open (reg_open).** GS and G on `[σ, σ + δ]`. Producers: GS-3 = `U1P.OGS_open` (`U1P/Graph.lean:119`),
`U1P.gsGap_open_holds` (`U1P/Graph2.lean:91`), `U1P.OGSP_open` (`U1P/ModA.lean:51`); G "Open" (none). Missing:
continuity of `P` on `[τ₁, τmod)` in this form (`modulation_bc`, G4/G5), the G lemma, `IsCDF` on the right interval
(G6). Size: medium. -/
def reg_open_statement : Prop :=
  ∀ σ : ℝ, B.τ₁ ≤ σ → (σ : WithTop ℝ) < τmod → Step3.BS S Ds γ θ₀ B K σ →
    ∃ δ > 0, ∀ τ ∈ Icc σ (σ + δ), MemReg S γ θ₀ B τ

/-- **Open (cont_left), Theorem U-1 (left-sided at the closing point).** Given all members on `[τ₁, σ)` and GS, G on
`[τ₁, σ]`, each `Q i` is continuous at `σ` within `[τ₁, σ)`: continuity of `α, a, b`, of `w, w′, w″` jointly in `(τ, x)`
on compact `x`-sets (then the clipped suprema are continuous), of `v_A, f, y f_y, d`, of `shapeRhoSq`, `energyA`; for
`qB3bc` also of the moving end `r_χλ₁/λ(τ)`. The member hypotheses supply (F2), i.e. `a ≤ ¼`, hence `λ ≤ λ₁` and
`Ymax ≥ 700`. Producers: none (U-1 (a)-(d) are in `U1P`; assembly is `SCOPE_REG_CONT_SLOPE.md` §2). -/
def cont_left_statement : Prop :=
  ∀ σ : ℝ, B.τ₁ < σ → (σ : WithTop ℝ) < τmod →
    (∀ τ ∈ Ico B.τ₁ σ, Step3.Mem S Ds γ θ₀ B K τ) → (∀ τ ∈ Icc B.τ₁ σ, MemReg S γ θ₀ B τ) →
      ∀ i, ContinuousWithinAt (bsQ S Ds B i) (Ico B.τ₁ σ) σ

/-- **Open (cont_right), Theorem U-1 (right-sided at the open point).** Given `BS(σ)` and GS, G on `[τ₁, ρ]` for some
`ρ > σ`, each `Q i` is continuous at `σ` within `[σ, ∞)`. Same producers as `cont_left_statement`. -/
def cont_right_statement : Prop :=
  ∀ σ ρ : ℝ, B.τ₁ ≤ σ → σ < ρ → (ρ : WithTop ℝ) < τmod → Step3.BS S Ds γ θ₀ B K σ →
    (∀ τ ∈ Icc B.τ₁ ρ, MemReg S γ θ₀ B τ) → ∀ i, ContinuousWithinAt (bsQ S Ds B i) (Ici σ) σ

/-- **Open (late_closed).** (F1) by continuity of window integrals in the window end (U-1(d); `SA_F1_holds`,
`SAD1/CoreChartProof.lean:163`, gives F1 from window bounds); B3U(a) by joint continuity of `(τ, ρ) ↦ 𝔈^ρ_j(τ)`
(`lemmaU_v44.tex:462`); B4: graph arcs at `σ` from `Reg σ` (`MemG` contains `OMembersAt`), bounds by
continuity of the graph functions in time. Size: medium; needs U-1 (as `cont_left`). -/
def late_closed_statement : Prop :=
  ∀ σ : ℝ, B.τ₁ < σ → (σ : WithTop ℝ) < τmod →
    (∀ τ ∈ Ico B.τ₁ σ, Step3.Mem S Ds γ θ₀ B K τ) → (∀ τ ∈ Icc B.τ₁ σ, MemReg S γ θ₀ B τ) →
      LateMem γ B K σ

/-- **Open (late_open).** (F1): the window bound without the factor 2 (Lemma S(A)/D, G2) plus local integrability;
B3U(a): `𝔈 ≤ B̂ < 2B̂` (U-crude, G2) plus uniform continuity on `𝒦₁` (`lemmaU_v44.tex:464`); B4: strict OBounds of
D5b/H6 (`memB4_closure_of_bs`, `Zone3/Assemble.lean:357`, with `Zone3GeomHyp`, G4) plus continuity. Size: large;
consumes G2, G3, G4. -/
def late_open_statement : Prop :=
  ∀ σ ρ : ℝ, B.τ₁ ≤ σ → σ < ρ → (ρ : WithTop ℝ) < τmod → Step3.BS S Ds γ θ₀ B K σ →
    (∀ τ ∈ Icc B.τ₁ ρ, MemReg S γ θ₀ B τ) → ∀ᶠ τ in 𝓝[≥] σ, LateMem γ B K τ

end statements

/-! ### Assembly -/

variable {S : Shrinker} {Ds : SlowData} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ} {B : BSData}

/-- **`BootstrapHyp` from the open obligations** (with `K = bsConsts T τ₁ K₀`, `τmod = toWithTop τm`). The
hypotheses `h_*` are the open G1 obligations above; `hO` is G4; `hC` Cert3; `hT`, `hEh` numeric. -/
theorem bootstrapHyp_of_fields {T : Cells.Table} {totS : Cells.Rhs} {K₀ : BSConsts} {τm : EReal}
    (h : (B.τ₁ : EReal) < τm) (hEh : ∀ j : Fin 3, 0 < K₀.Eh j)
    (hT : T.tableCheck = true) (hC : Cells.CellsCert totS T) (hJ : Cells.JointScaling totS)
    (hO : Cells.TrajObligation S Ds γ θ₀ B K₀ (toWithTop τm) T totS)
    (h_init_reg : init_reg_statement S γ θ₀ B)
    (h_init_gap : init_gap_statement S Ds B (Cells.bsConsts T B.τ₁ K₀))
    (h_init_late : init_late_statement γ B (Cells.bsConsts T B.τ₁ K₀))
    (h_improve : improve_statement S Ds γ θ₀ B (Cells.bsConsts T B.τ₁ K₀) (toWithTop τm))
    (h_reg_closed : reg_closed_statement S Ds γ θ₀ B (Cells.bsConsts T B.τ₁ K₀) (toWithTop τm))
    (h_reg_open : reg_open_statement S Ds γ θ₀ B (Cells.bsConsts T B.τ₁ K₀) (toWithTop τm))
    (h_cont_left : cont_left_statement S Ds γ θ₀ B (Cells.bsConsts T B.τ₁ K₀) (toWithTop τm))
    (h_cont_right : cont_right_statement S Ds γ θ₀ B (Cells.bsConsts T B.τ₁ K₀) (toWithTop τm))
    (h_late_closed : late_closed_statement S Ds γ θ₀ B (Cells.bsConsts T B.τ₁ K₀) (toWithTop τm))
    (h_late_open : late_open_statement S Ds γ θ₀ B (Cells.bsConsts T B.τ₁ K₀) (toWithTop τm)) :
    BootstrapHyp (bsBootstrapData S Ds γ θ₀ B (Cells.bsConsts T B.τ₁ K₀) (toWithTop τm)) where
  start := bs_start h
  gap := bs_gap hEh
  init_reg := h_init_reg
  init_gap := (scalar_iff B.τ₁).2 h_init_gap
  init_late := h_init_late
  improve σ hσ hBS := h_improve σ hσ ((bs_iff σ).1 hBS)
  reg_closed σ h1 h2 hM := h_reg_closed σ h1 h2 fun τ hτ => (mem_iff τ).1 (hM τ hτ)
  reg_open σ h0 hσ hBS := h_reg_open σ h0 hσ ((bs_iff σ).1 hBS)
  cont_left σ h1 h2 hM hR := h_cont_left σ h1 h2 (fun τ hτ => (mem_iff τ).1 (hM τ hτ)) hR
  cont_right σ ρ h0 h1 h2 hBS hR := h_cont_right σ ρ h0 h1 h2 ((bs_iff σ).1 hBS) hR
  late_closed σ h1 h2 hM hR := h_late_closed σ h1 h2 (fun τ hτ => (mem_iff τ).1 (hM τ hτ)) hR
  late_open σ ρ h0 h1 h2 hBS hR := h_late_open σ ρ h0 h1 h2 ((bs_iff σ).1 hBS) hR
  first_touch := bs_first_touch hT hC hJ hO

/-- **Corollary (`bootstrap_closure` applied):** the real members on all of `J = modDom τ₁ (durOf τ₁ τm)`
(`= [τ₁, τm)`), in the form consumed by `M1.endgame_of_BS`, `Zone3.buildM1Inputs_of_BS`, `Zone3.m1Inputs_of_BS`. -/
theorem bs_members_of_fields {T : Cells.Table} {totS : Cells.Rhs} {K₀ : BSConsts} {τm : EReal}
    (h : (B.τ₁ : EReal) < τm) (hEh : ∀ j : Fin 3, 0 < K₀.Eh j)
    (hT : T.tableCheck = true) (hC : Cells.CellsCert totS T) (hJ : Cells.JointScaling totS)
    (hO : Cells.TrajObligation S Ds γ θ₀ B K₀ (toWithTop τm) T totS)
    (h_init_reg : init_reg_statement S γ θ₀ B)
    (h_init_gap : init_gap_statement S Ds B (Cells.bsConsts T B.τ₁ K₀))
    (h_init_late : init_late_statement γ B (Cells.bsConsts T B.τ₁ K₀))
    (h_improve : improve_statement S Ds γ θ₀ B (Cells.bsConsts T B.τ₁ K₀) (toWithTop τm))
    (h_reg_closed : reg_closed_statement S Ds γ θ₀ B (Cells.bsConsts T B.τ₁ K₀) (toWithTop τm))
    (h_reg_open : reg_open_statement S Ds γ θ₀ B (Cells.bsConsts T B.τ₁ K₀) (toWithTop τm))
    (h_cont_left : cont_left_statement S Ds γ θ₀ B (Cells.bsConsts T B.τ₁ K₀) (toWithTop τm))
    (h_cont_right : cont_right_statement S Ds γ θ₀ B (Cells.bsConsts T B.τ₁ K₀) (toWithTop τm))
    (h_late_closed : late_closed_statement S Ds γ θ₀ B (Cells.bsConsts T B.τ₁ K₀) (toWithTop τm))
    (h_late_open : late_open_statement S Ds γ θ₀ B (Cells.bsConsts T B.τ₁ K₀) (toWithTop τm)) :
    ∀ τ ∈ modDom B.τ₁ (durOf B.τ₁ τm), Step3.Mem S Ds γ θ₀ B (Cells.bsConsts T B.τ₁ K₀) τ := by
  intro τ hτ
  rw [mem_modDom_durOf_iff_withTop h] at hτ
  have H := bootstrapHyp_of_fields h hEh hT hC hJ hO h_init_reg h_init_gap h_init_late h_improve
    h_reg_closed h_reg_open h_cont_left h_cont_right h_late_closed h_late_open
  have hBS := bootstrap_closure BSIdx _ H τ hτ.1 hτ.2
  exact (mem_iff τ).1 (hBS τ ⟨hτ.1, le_rfl⟩)

/-- info: 'CWFlow.Hairclip.Glue.bs_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms bs_iff

/-- info: 'CWFlow.Hairclip.Glue.bs_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms bs_gap

/-- info: 'CWFlow.Hairclip.Glue.bs_first_touch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms bs_first_touch

/-- info: 'CWFlow.Hairclip.Glue.bootstrapHyp_of_fields' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms bootstrapHyp_of_fields

/-- info: 'CWFlow.Hairclip.Glue.bs_members_of_fields' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms bs_members_of_fields

end CWFlow.Hairclip.Glue
