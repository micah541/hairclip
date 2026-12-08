# SCOPE_REG_CONT_SLOPE.md: plan for `reg_open`/`reg_closed`, `cont` (+ continuity residuals) and the far slope equation (M6)

Scoping only (2026-12-06, Opus, read-only). No Lean was built or run. Tags: **[V]** = verified by reading the file;
**[I]** = inferred, not checked. Paths are relative to `C:\agy\hairclip-main`; Lean paths relative to
`lean/CWFlow/Hairclip/`. `v44/` = `s1spec/writeup/lemmaU/bulk/fix27_texts_v44/`. Size tags as in SCOPE_LEMMA_U.md:
SMALL ≤ 80 lines, MEDIUM 80–600, LARGE > 600, NEEDS-CERT = a fixed-number fact for an external verifier.
All Lean below is **UNCOMPILED**; expect elaboration fixes.

## 0. Summary

* **`cont` as stated is not provable from its own hypotheses (important).** `cont_statement` (and the abstract field
  `BootstrapHyp.cont`) give only `MemReg` on `[τ₁, σ]`. The ray-side quantities (B2′ `f, y f_y`, `E^A_j`, B3U(b,c))
  are continuous only where the slope is jointly smooth on `{14 ≤ y ≤ Ymax(τ)}`. The only Lean route,
  `U1P.U1dV_holds` (`U1P/U1DV.lean:29`), needs `Ymax(τ) > 184`, and `E^A_j` reads `f` up to `y = 700`, so it needs
  `Ymax ≥ 700`. Both mean `λ(τ) ≤ λ₁`, which comes from `a ≤ ¼` (member F2), not from `Reg`. Without it `B.f` beyond
  `Ymax` is `derivWithin` junk and `Q` can jump. **For the real data the field is true** (a posteriori `BS` holds on
  `[τ₁, τm)`), but proving it would be circular. **Both use sites need only continuity at one point and have F2 in
  scope** (§2.1). Recommended fix: replace `cont` by `cont_left`/`cont_right` (`ContinuousWithinAt` at `σ`). This is a
  SMALL edit in `BootstrapStatement.lean`, `Bootstrap.lean` and `BootstrapInst.lean`. **Owner decision.** The same
  flaw is in `late_closed_of`'s `hE` premise (no member hypothesis); fix by adding `hM`.
* **U-1 is largely formalised.** GAPS G8 and `cont_statement`'s docstring say "U-1 is not formalised; `U1P` has the
  modulation ODE only". That is out of date [V]:
  * `U1P.U1X_holds` and `U1_holds` (`U1P/U1Main.lean`) prove U-1 (a), (b): a jointly `C^∞` tip chart `uC`, `w`-jets,
    `A², B², V₀², V₂², Λ ∈ C¹`.
  * `U1dV_holds` proves U-1 (d) on the moving region; `U1c_holds` proves U-1 (c).
  * Generic helpers exist: `contOn_param`, `contOn_sSup` (`U1P/U1C.lean:44, 59`).

  So `cont` is **MEDIUM (~1.2–1.8k lines)**, not LARGE.
* **`reg_closed` is cheaper than `reg_open`.**
  * GS closed: `U1P.gs_limit_frame` (EXISTS, needs no strict bounds).
  * G closed: one new limit lemma for ray charts.
  * The Lemma O clause closed: from `Gauge.arcPersist`/`arcUnique` (EXIST).
  * `reg_open` needs strictness at `σ`:
    * GS-2 (NEEDS-CERT; also consumed by `M1Inputs.gs2` at the exact constants `5.40e-4`, `0.0410`);
    * `|f| < ½` on all of `[14, Ymax(σ)]`. On `[14, 28]` and on zone III `[253, 700]λ₁` this needs chart conversions
      (tip→ray, cylinder→ray). The zone-III piece is the P-f block of SCOPE_LEMMA_U.md.
  * It also needs a uniform-in-member arc extension (new).
  * Block A total: **~4–6.5k lines**.
* **M6 (slope equation) is smaller than SCOPE_LEMMA_U.md estimated.** The exact equation follows from WP-14
  `rescaledFrame`, `Gauge.curv_graph`/`dS_curv_graph`, WP-16 `kssNu_reparam` and the U-1(d) chart `(Θr, H)`, along
  the template of `GraphOpAssemble.graphEquation_of`. **~1.1–1.9k lines** (SCOPE said 1.5–3k). The same module also
  produces `SAHypT.slope` (the `(ln 14, ln 700)` case).
* **Global estimate to `hairclip_blowup`: ~45k Lean lines (range 30–70k), low confidence.** Lemma U proper
  dominates.

## 1. Block A: `reg_closed` / `reg_open` (Lemma G, GS-2, GS-3/4)

### 1.1 Paper vs Lean statements
**Paper.**
* G (`v44/continuation_v44.tex:20–22` after stripping the `%` header) [V]: "on `Ω(τ) := {14 ≤ y, r ≤ 700λ₁}` the arc
  `Γ_tip(τ)` is a normal graph over the `S₁` ray with slope `|f| ≤ ½`, and for every member of the Lemma O families of
  B4 the arc is a graph over the member's cylinder".
* Lemma `C:lem:G` (ibid. :24–28) [V]:
  * *Strictness*: under `BS_U(τ')`, `|f| ≤ 0.11` on `[14, 60]` (verifier ramp `≤ 7.13e-3` on `[14, 28]` + B2′),
    `< 0.15` on zones I/II, `≤ 0.1003` on `[253, 379.5]λ₁` (Z1), `≤ 0.2276` on `[253, 700]λ₁` (Z2). Lemma O gives
    graph persistence on each cylinder up to `t*`, and the horizon is below `t*`.
  * *Closed*: "(P1) … `Ω(τ)` compact in physical space, a `C¹` limit of normal graphs with `|f| ≤ ½` over the fixed
    ray is such a graph".
  * *Open*: "slope `< ½` with a uniform gap … stable under `C¹`-small perturbations, `Ω(τ)` moves continuously".
* GS-2 (`v44/GS_lemma_v44.tex:79–107`) [V]: under BS (B1(b), B1(c) boxes, B2′ `S^V_0`, GS),
  `sup|ku| ≤ 5.40e-4`, `sup|u′| ≤ 0.0410`. This is certified cellwise (1/64 cells) by
  `s1spec/step4/p2/out_v38/iface/GS_boot_v4c.json` (file present [V]). `[8, 10.25]` is by hand from `Λ`.
* GS open = GS-3 (`GS:lem:open`, :114–123). GS closed = GS-4 (`GS:lem:boot`, :125–135, Arzelà–Ascoli).
* The closure proof (`v44/bootstrap_v44.tex`, Closed and Open paragraphs) says GS and G "use only the members on
  `[τ₁, τ*)`, the continuity of `P` and the smoothness of the flow" [V].

**Lean** (`Glue/BootstrapInst.lean:314–324`) [V]:
```lean
def reg_closed_statement : Prop :=
  ∀ σ : ℝ, B.τ₁ < σ → (σ : WithTop ℝ) < τmod →
    (∀ τ ∈ Ico B.τ₁ σ, Step3.Mem S Ds γ θ₀ B K τ) → MemReg S γ θ₀ B σ
def reg_open_statement : Prop :=
  ∀ σ : ℝ, B.τ₁ ≤ σ → (σ : WithTop ℝ) < τmod → Step3.BS S Ds γ θ₀ B K σ →
    ∃ δ > 0, ∀ τ ∈ Icc σ (σ + δ), MemReg S γ θ₀ B τ
```
Definitions:
* `MemReg = MemGS ∧ MemG` (`BSMembers.lean:239`).
* `MemGS = GSOf … (1/2) 1 (B.uAt τ) (B.θ τ ·)` (:142).
* `MemG = IsCharts … (B.Ymax τ) … ∧ (∀ y ∈ Icc yG0 (Ymax τ), |B.f τ y| ≤ ½) ∧ OMembersAt γ t₁ λ₁ ϑ₁ θend (B.P τ).t`
  (:147).
* `Ymax τ = 700λ₁/λ(τ)` (:96).

**Mismatches / notes.**
1. *GS-2 is not needed for closedness in Lean* [V]: `gs_limit_frame` (`U1P/GS4D.lean:41`) passes the non-strict
   (½, 1) bounds to the limit without GS-2 (the paper's GS-4 text cites GS-2). GS-2 is needed only for `reg_open`.
2. *Moving top at the closed step* [I]. `Ymax` increases in τ, so the charts at `τ_n ↑ σ` cover less than
   `[14, Ymax(σ)]` in rescaled `y`. In physical radius the outer end `r = 700λ₁` is fixed, and the inner end
   `r = 14λ(τ)` moves inward and is covered by the tip chart (`IsCharts.link`). So the limit must be taken in physical
   coordinates. The paper does not mention this.
3. *Strictness on `[14, 28]` and zone III is not a member.* B2′ covers `[28, 60]` and B3U(b) covers zones I/II.
   * `[14, 28]` needs the tip→ray conversion. It is the same fact as `SAHypT.box_ramp` (`|f| ≤ 1/20` on `[14, 28]`,
     `SAD1/HypT.lean:44`), whose producer is also open (P-e).
   * Zone III needs B4 + (H5) → ray slope. A crude `< ½` suffices here, not the sharp Z1/Z2.
4. *The Lemma O clause* `OMembersAt` quantifies over a continuum of members (`coneCentres`, `farCentres`). Openness
   needs a δ uniform in the member. The paper's "Lemma O gives persistence up to `t*`" uses B4 beyond `σ`, which lives
   in `Late` (circular in the field order). Use a uniform `arcExtend` instead (A9).
5. Chart choice: for `B = bsCanon`, `memReg_bsCanon_of_wit` (`Glue/ChartReg.lean:214`) [V] reduces `MemReg σ` at
   `σ ≠ τ₁` to `∃ w, RegWit (B.P σ) (B.Ymax σ) w` plus the chart-free `OMembersAt`. Both fields are therefore pure
   existence statements about the curve `Γ_{P(σ)}`. Good: no chart bookkeeping.

### 1.2 Inventory of existing Lean (all proved, 0 sorry per headers; signatures read [V] unless noted)
| name | file:line | use |
|---|---|---|
| `gs_limit_frame` | `U1P/GS4D.lean:41` | GS at a limit frame point (closed); needs `IsCDF`, `SymAbout`, `qs.1 ∈ I`, `λ ≠ 0` |
| `gs_limit_curve` | `U1P/GS4C.lean:34` | engine of the above |
| `gsGap_open_holds` / `gsGap_open_statement` | `U1P/Graph2.lean:91`, `U1/GraphStatement.lean:49` | GS with gap `c₁ < ½, c₂ < 1` at `q₀` ⇒ GS near `q₀` (open) |
| `OGS_open`, `local_GSo` | `U1P/Graph.lean:119` | `𝒪_GS` open, jointly `C^∞` local chart |
| `OGSP_open`, `AMod_smooth`, `OMod_open` | `U1P/ModA.lean:51` | continuity of `a, b` along the path |
| `tipChart_unique`, `GSo_unique` | `GSUnique.lean:207, 255` | chart uniqueness |
| `exists_pathChart` | `U1P/Chart.lean:143` | U-1 chart along a path (needs GS° at every τ) |
| `rayFamilyV_of_tip`, `local_rayV`, `rayChart_familyV` | `U1P/RayFamilyV.lean:284, 56, 170` | joint ray chart given charts at every τ (not an existence-near-σ result; `local_rayV` assumes `hray` on all of `[ta, tb]`) |
| `rayChart_unique`, `ray_core`, `arm_rayY_lt` | `U1P/RayUnique.lean:109, 58, 158` | uniqueness of the tip-arc ray chart |
| `local_ray`, `rayY_pθ_pos` | `U1P/RayFamily.lean:120, 74` | IFT window root for `rayY∘Γ = y` |
| `Chart.exists_implicit`, `invCoord_contDiffOn` | `Chart/IFT1D.lean:119, 247` | 1-D IFT; graph functions `C^∞` on closed rectangles |
| `arcUnique`, `arcExtend`, `arcPersist` | `Gauge/GaugeStatement.lean:37, 45, 55` (proved `Gauge/All.lean:17`) | graph-arc uniqueness, local extension, persistence under `|h_x| ≤ ¼` |
| `monoArc_eq`, `oApriori_closed` | `Glue/BootstrapLate.lean:64, 232` | arc identification, B4 closed |
| `RegWit`, `canonWit`, `bsCanon`, `memReg_bsCanon_of_wit`, `memReg_bsCanon_of_bsOfMod` | `Glue/ChartReg.lean:186–241` | chart-free reduction |
| `init_reg_of_handOff_flow` | `Glue/ChartReg.lean:361` | Reg at τ₁ (done) |
| `M1Inputs.gs2` (consumer) | `M1Assemble.lean:76` | needs `GSWith … 5.40e-4 0.0410` on all of J: same GS-2 |

No Lean exists for: GS-2; the G ray-chart limit; G strictness on `[14, 28]` or zone III; G openness with a moving
top; uniform arc extension [V, grep].

### 1.3 Dependency-ordered lemma list (for `B = bsCanon …`, σ < τm, path = `modulation_bc` solution)
| # | lemma | size | inputs |
|---|---|---|---|
| A1 | `gs_closed`: GS at `P(σ)` from GS on `[τ₁, σ)`: `gs_limit_frame` + left-continuity of `P` + `t(σ) ∈ I` + `λ(σ) > 0`; repackage `GS ↔ GSOf` witness | SMALL–MEDIUM 150–250 | EXISTS `gs_limit_frame`, `hsol`, FlowIend |
| A2 | `rayG_limit`: G-chart at σ (on `[14, Ymax(σ)]`, with `link`/`dir` and `|f| ≤ ½`) from G-charts at `τ_n ↑ σ`. Uniform lower bound `rayY(∂_θΓ) ≥ c₀·2/√5` from `|f| ≤ ½`; window root as GS4A; inner end via the tip chart at σ (A1); outer end via physical radius `700λ₁` | MEDIUM–LARGE 600–1000 | `local_ray`, `ray_core`, GS4A–C as template |
| A3 | `oGraph_closed`: `OGraph` at `t(σ)`: `arcPersist` on `[t₁, t(σ)]`. Its slope hypothesis comes from B4 at τ < σ (+ `arcUnique`) and, at the end slice, from continuity of `dx 1` (shared with B5 `ArcEndCont`) | MEDIUM 250–400 | EXISTS `arcPersist`, `arcUnique`, `invCoord_contDiffOn` |
| A4 | `reg_closed_of`: assembly via `memReg_bsCanon_of_wit` | SMALL 100 | A1–A3 |
| A5 | **GS-2** `gs2_of_members`: `MemB1c ∧ MemB1b ∧ MemGS ⇒ GSWith … 5.40e-4 0.0410` (`u = w + αψ̂₃ + α²ĥ₂`; `[8, 10.25]` `w′` bound from `Λ ≥ εB²`); region-level sups of `|k_{S₁}|`, `|ψ̂₃|`, `|ĥ₂|`, `|ψ̂₃′|`, `|ĥ₂′|` in a `NumGS2 S D` Prop | MEDIUM 400–800 + **NEEDS-CERT** (`GS_boot_v4c.json`, ~3840 cells; about 10 region sups may suffice for `< ½, < 1`, but **not** for `M1Inputs.gs2`'s 5.40e-4) | `K.Lbar` numeric premise (abstract barrier) |
| A6 | `gs_open`: `gsGap_open_holds` + path continuity ⇒ GS on `[σ, σ+δ]` | SMALL 100–200 | A5 |
| A7a | `slope_strict_ramp`: `|f(σ)| ≤ c < ½` on `[14, 28]` from B1(c) boxes (`d1`, `w34`) + α box via the tip→ray conversion. Needs `S₁` arm-vs-ray angle on `x ∈ [16.25, 30.25]` | MEDIUM–LARGE 500–1000 + NEEDS-CERT (`Shrinker` facts) | shared with `SAHypT.box_ramp` (P-e) |
| A7b | strictness on `[28, 60]` and zones I/II | SMALL 50 | members B2′ `f0` (0.11), B3U(b) (0.15): EXIST in `BS σ` |
| A7c | `slope_strict_zoneIII`: `|f(σ)| < ½` on `r ∈ [253, 700]λ₁` from B4 (`|h_x| ≤ ¼` on cone/far members) + (H5) axis angles (`s₀ = 0.08`) + drift; `tan(atan 0.08 + atan ¼ + ε) ≈ 0.34` [I] | LARGE 800–1500 | crude half of P-f (SCOPE_LEMMA_U §2.0); reuse `H6.EndFace.axis_angle_of_slopes`, `H6.TwoArcs.slope_ratio` |
| A8 | `rayG_open`: G-charts on `[14, Ymax(τ)]` for `τ ∈ [σ, σ+δ]`, with `|f| ≤ ½`, from a G-chart at σ with a uniform gap (IFT tube; the strict slope at `y = Ymax(σ)` continues past it) | MEDIUM 500–800 | `local_ray`/`local_rayV` as template, A6 for the link |
| A9 | `oGraph_open_uniform`: all members' arcs extend to `[t₁, t(σ)+ε]` with ε uniform (compactness of the member set; uniform `C¹` bounds of γ near `t(σ)`; `|h_x| ≤ ¼` at `t(σ)` from B4 ∈ `BS σ`) | MEDIUM–LARGE 400–800 | `arcExtend` (non-uniform) EXISTS |
| A10 | `reg_open_of`: assembly | SMALL 150 | A5–A9 |

### 1.4 Trajectory inputs and circularity
* `reg_closed` uses only `Mem` on `[τ₁, σ)` and flow facts: `IsCDF`/`SymAbout` on `Iend` (`Glue/FlowIend.lean`),
  `hsol` from `modulation_bc`, `t(σ) ∈ I`. **No circularity.**
* `reg_open` uses `BS σ`:
  * GS-2: B1(c), B1(b), GS;
  * strictness: B2′, B3U(b,c), B4, plus (H5) (hand-off).

  It uses no Lemma U or SA conclusions, provided A7a is proved from B1(c) and not from (A). **No circularity** [I].
  The one trap is A9: do not use B4 *beyond* σ (that is `late_open`).

### 1.5 First two modules
**A-M1 `Glue/RegClosedGS.lean`** (~250; imports `Glue.ChartReg`, `U1P.GS4D`) [OPUS signature, SONNET proof]:
```lean
namespace CWFlow.Hairclip.Glue
/-- GS at the limit frame (GS-4, no strictness needed). UNCOMPILED. -/
theorem gs_closed {S : Shrinker} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θtip τ₁ σ : ℝ} {B : BSData}
    (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip) (hσ : τ₁ < σ)
    (hP : ContinuousWithinAt B.P (Iio σ) σ) (hI : (B.P σ).t ∈ I) (hl : 0 < B.lam σ)
    (hGS : ∀ τ ∈ Ico τ₁ σ, MemGS S γ θtip B τ) :
    ∃ u θ : ℝ → ℝ, GSOf S ((B.P σ).curve γ) θtip (1 / 2) 1 u θ
/-- The Lemma O clause is closed. UNCOMPILED. -/
theorem oGraph_closed {Fm : OFamily} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {t₁ lam1 : ℝ} {Θ : Set ℝ}
    {ts : ℝ → ℝ} {τ₁ σ : ℝ} (hγ : IsCDF I γ) (hsub : Icc t₁ (ts σ) ⊆ I) (hσ : τ₁ < σ) (h1 : ts τ₁ = t₁)
    (hts : ContinuousWithinAt ts (Iio σ) σ) (hmono : MonotoneOn ts (Icc τ₁ σ))
    (hprev : ∀ τ ∈ Ico τ₁ σ, OApriori Fm γ t₁ lam1 Θ (ts τ)) : OGraph Fm γ t₁ lam1 Θ (ts σ)
```
Proof hints:
* `gs_closed`: take `q n = P(σ − 1/(n+1))` as a triple; `GS` from `hs.1` via `GSOf.gsWith`; then apply
  `gs_limit_frame`.
* `oGraph_closed`: `arcPersist` with `ta = t₁`, `tb = ts σ`.
  * For `s < ts σ`, choose τ with `s ≤ ts τ`. By `arcUnique`, the arc equals the B4 arc, which gives the slope bound.
  * At `s = ts σ`, the end slice follows by continuity of `dx 1` (graphFn `C^∞` on the closed rectangle,
    `invCoord_contDiffOn`).

**A-M2 `Glue/GS2.lean`** (~500 + cert) [OPUS statement/NumGS2, SONNET proof, HAIKU cert wiring]:
```lean
/-- Region sups of the shrinker/slow-manifold data used by GS-2 (fixed numbers; verifier: GS_boot_v4c). -/
structure NumGS2 (S : Shrinker) (D : SlowData) : Prop where
  cells : ∀ i : Fin NCellGS, ∀ x ∈ Icc (cellLo i) (cellHi i),
    |S.k x| * (2.5e-4 * |D.psi3 x| + (2.5e-4) ^ 2 * |D.h2 x| + boxW0 i) ≤ 5.40e-4 ∧
    2.5e-4 * |deriv D.psi3 x| + (2.5e-4) ^ 2 * |deriv D.h2 x| + boxW1 i ≤ 0.0410
/-- GS-2. UNCOMPILED. -/
theorem gs2_of_members {S D γ θ₀ B K τ} (hN : NumGS2 S D) (hL : K.Lbar τ + K.twoC ≤ (5.3085e-8) ^ 2)
    (hGS : MemGS S γ θ₀ B τ) (h1c : MemB1c S D B τ) (h1b : MemB1b S D B K τ) :
    GSWith S ((B.P τ).curve γ) θ₀ XS 5.40e-4 0.0410
```
`boxW0 i`, `boxW1 i` are the B1(c) box values on the cell's region. On `[8, 10.25]` `boxW1` is the Λ-derived
`1.415e-3`; there the lemma needs `shapeRhoSq S w 2 ≤ Λ/ε` from `LamOf`.

### 1.6 Size, confidence, risks
**Size.**

| part | lines |
|---|---|
| A1–A4 (`reg_closed`) | ~1.1–1.8k |
| A5–A10 (`reg_open`) | ~2.9–5.3k (incl. A7c ~1–1.5k, shared with P-f) |
| **Total** | **~4–6.5k**, confidence low–medium |

**Risks.**
1. A7a/A7c conversions and their certificates (S₁ arm angle; (H5) axis angles).
2. A2's moving top and inner end.
3. A9 uniformity over the member family (the paper is silent).
4. GS-2 at the exact `M1Inputs` constants needs the full cell table.

## 2. Block B: `cont` (Theorem U-1, G8), `energyCont_input`/`hE`, `ArcEndCont`

### 2.1 Statement, use sites, and the finding
Lean (`Glue/BootstrapInst.lean:330–332`; abstract field `BootstrapStatement.lean`, `cont`) [V]:
```lean
def cont_statement : Prop :=
  ∀ σ : ℝ, (σ : WithTop ℝ) < τmod → (∀ τ ∈ Icc B.τ₁ σ, MemReg S γ θ₀ B τ) →
    ∀ i, ContinuousOn (bsQ S Ds B i) (Icc B.τ₁ σ)
```
Paper (`v44/bootstrap_v44.tex`, Closed) [V]: "each other member … is an inequality `Q(τ) ≤ c` for a function `Q` that
is defined and continuous wherever GS and G hold … (Theorem U-1: `P`, `Λ`, the energies and the sups of `w, w′` on
compact x-sets are continuous)". The Lean field is a faithful copy. The paper leaves implicit that its energies need
`λ ≤ λ₁`.

**Use sites (`Bootstrap.lean`)** [V]:
```lean
-- Closed step (s = sup, hgt : τ₁ < s; hIco : members on Ico τ₁ s; hreg : Reg on Icc τ₁ s)
      have hc := H.cont s (hlt s hsb) hreg i
      exact ContinuousWithinAt.closure_le hcl
        ((hc s ⟨hs1, le_rfl⟩).mono Ico_subset_Icc_self) continuousWithinAt_const
        (fun y hy => (hIco y hy).1.2.1 i)
-- Open step (hBSs : BS s; hregρ : Reg on Icc τ₁ ρ, ρ = min (s+δ₁) b)
    have hc := H.cont ρ (hlt ρ hρb) hregρ i
    have hcw : ContinuousWithinAt (D.Q i) (Ici s) s := (hc s ⟨hs1, hsρ.le⟩).mono_of_mem_nhdsWithin ?_
```
* The closed step uses only `ContinuousWithinAt (Q i) (Ico τ₁ s) s`. Even weaker would do: `Q i` lower-semicontinuous
  from the left.
* The open step uses only `ContinuousWithinAt (Q i) (Ici s) s`. Even weaker would do: upper-semicontinuous from the
  right.
* In both places F2 is available: on `[τ₁, s)` in the closed step and on `[τ₁, s]` in the open step. `a = AMod(P)(0)`
  is continuous (`AMod_smooth` + path), so `a ≤ ¼` extends to `[τ₁, s]` (closed step) and to `[τ₁, s+ε]` (open step).

**Why the field as stated fails** [V for the dependencies, I for the counterexample logic]:
1. `qB2core` and `bsQ (.b2E j)` read `B.f τ y` on `y ∈ [28, 60]` and `[14, 700]`. `B.f = slopeOf (Ymax τ) h` is a
   `derivWithin` on `Icc 14 (Ymax τ)` (`HandOff.lean`), so it is junk (0) for `y > Ymax τ`.
2. `qB3bc`'s set `{56 ≤ y, λy < 253λ₁}` is empty when `λ > 253λ₁/56`. Then the set changes from empty (Q = 0) to
   nonempty.
3. `f_smoothV_of_U1dV` needs `Yt > 184` (`U1P/U1DVStatement.lean`, `U1dV_statement`). `smooth_input_bsOfMod` takes
   `ha : a ≤ ¼` for exactly this reason (`Glue/ChartReg.lean:152–179`).
4. `MemReg` constrains neither `a` nor `λ/λ₁`. For data with `λ > λ₁` at some τ, `Q` can be discontinuous where
   `Ymax` crosses 700 or 60, or where the B3U set empties. So `cont` is unprovable from its premises and false for
   such data. The real data never leave `λ ≤ λ₁` (a posteriori), so the field is "true" but not provable
   non-circularly.

**Recommended weaker fields** (replace `cont`; UNCOMPILED):
```lean
  cont_left : ∀ σ : ℝ, D.τ₁ < σ → (σ : WithTop ℝ) < D.τmod → (∀ τ ∈ Ico D.τ₁ σ, D.Mem τ) →
    D.Reg σ → ∀ i, ContinuousWithinAt (D.Q i) (Ico D.τ₁ σ) σ
  cont_right : ∀ σ ρ : ℝ, D.τ₁ ≤ σ → σ < ρ → (ρ : WithTop ℝ) < D.τmod → D.BS σ →
    (∀ τ ∈ Icc D.τ₁ ρ, D.Reg τ) → ∀ i, ContinuousWithinAt (D.Q i) (Ici σ) σ
```
Edits needed:
* Closed step: `ContinuousWithinAt.closure_le hcl (H.cont_left s hgt (hlt s hsb) hIco hregs i) …`.
* Open step: `hcw := H.cont_right s ρ hs1 hsρ (hlt ρ hρb) hBSs hregρ i`.
* `Unit` example: `continuousWithinAt_const`.
* `bootstrapHyp_of_fields`: translate `Mem`/`BS` with `mem_iff`/`bs_iff`.

Size SMALL (~40 lines) plus a rebuild of the light chain (as in PROGRESS_LOG §14/§15).

**Same flaw, internal:** `late_closed_of`'s `hE` (`Glue/BootstrapLate.lean:351–352`) quantifies over all σ with no
member hypothesis; add `hM : ∀ τ ∈ Ico B.τ₁ σ, Step3.Mem … τ`. The `energyCont_input B σ'` used by
`memB3Ua_eventually_of_uCrude` (`LemmaU/Spec.lean`) must be produced for σ' close to σ (where `a ≤ ¼` holds by
continuity); check that its consumer quantifies σ' existentially [I].

### 2.2 Per index: what continuity of what (for B = `bsCanon`/`bsOfMod` data, on `[τ₁, σ]` with `a ≤ ¼`)
`supR s g = sSup (insert 0 (min (g x) 2 '' s))` (`BootstrapInst.lean:47`) [V]. The cap and the adjoined 0 keep
continuity: `supR s g = max 0 (sSup (min g 2 '' s))` for `s ≠ ∅`.
* For a fixed compact `s`, joint continuity on `[τ₁, σ] × s` suffices: `U1P.contOn_sSup` (`U1C.lean:59`), plus
  `max`/`min` continuity.
* More generally, equicontinuity in τ uniformly in `x ∈ s` suffices. This handles `dProf`, which is not jointly
  continuous in its `y` argument but is polynomial in α with bounded coefficients.

| index | quantity | underlying continuity needed | Lean supplier |
|---|---|---|---|
| `.b1c` | `|α|/c` (3×), clipped sups of `|w|,|wD1 w|,|wD2 w|` over 7 fixed `Icc`s in `[0, 60]`, `shapeRhoSq S w 0/1` | `α` continuous; `(τ,x) ↦ ∂ₓᵏw`, k ≤ 2, on `[τ₁,σ]×[−60,60]`; parametric integrals `∫₀^{xχ1} ρ (∂ₓʲ(χw))²` | `U1Concl.path_smooth`, `.w_cont` (k ≤ 4), `.u_chart` (B's GS chart = `uC` on `[−60,60]`), `contOn_param`. `wD1/wD2` are `derivWithin`/`iteratedDerivWithin` on `Icc (−60) 60`; equal to `dxk` since `uC` is `C^∞` on open `W ⊇ rect` (needs a SMALL congruence lemma) |
| `.f2` | `max(|a|,|b|)/1e-6` | `a, b` continuous | `B.a = AMod(extPath P)(0)` (`Glue/FrameOfMod.lean`), `AMod_smooth` (`U1P/ModA.lean`), path continuity from `hsol` |
| `.b2core` | sup over `[28,60]²` of `(|vA τ y| + |dProf α y′|)/0.0153`; `sup yOf x·|wD2 w x|` on `[34.25,60]`; `sup|f|`, `sup|fD|` on `[28,60]` | `f`, `y f_y` jointly continuous on `[τ₁,σ]×[28,60]` (needs `Ymax ≥ 60`); `α` continuous; `deriv ψ̂₃`, `deriv ĥ₂` bounded on `[30.25, 62.25]` | `f_smoothV_of_U1dV` (`B.f = pθ H` on `regionV`), `SlowData5` far smoothness; uniform-in-y lemma for the product sup |
| `.b2E j` (3) | `energyA (vA τ) j = ∫_{ln14}^{ln700} 28/y·η²·(sDer j vA)²` | `(τ,s) ↦ ∂ₛʲ[f(τ,eˢ) − U(α,eˢ)]` continuous on `[τ₁,σ]×[ln14, ln700]` (needs `Ymax ≥ 700`, i.e. `λ ≤ λ₁`). At the end points `sDer` is junk at `τ = τ₁` (`Ymax = 700`); replace by the `H` version, a.e. equal | `f_smoothV_of_U1dV` third conjunct, `contOn_param`, `ChartReg.shell_integrable`'s a.e. trick |
| `.b3bc` | `supR {56 ≤ y, λ(τ)y < 253λ₁} (max(|f|/.15, |fD|/.52, |v|/.16))` | Joint continuity of `g = (|f|, |fD|, |v|)` on the **closed** moving region `{56 ≤ y ≤ Yb(τ)}`, `Yb = 253λ₁/λ(τ)` (inside `regionV(14, Ymax)` since 253 < 700); `Yb > 56` (from `λ ≤ λ₁`). Half-open end: for each τ, `sup` over `[56, Yb)` = `sup` over `[56, Yb]` by continuity of `g(τ,·)` (dense subset). Moving end: substitute `y = 56 + t(Yb(τ) − 56)`, `t ∈ [0,1]`, then `contOn_sSup`. **Continuous, not only semicontinuous.** | `f_smoothV_of_U1dV`, `ymax_continuousOn`, `U1At` continuity |

Supplier note: `smooth_input_bsOfMod` gives only the `f∘exp` smoothness. The tip side (`.b1c`, the `wD2` part of
`.b2core`) uses U-1 (a), which needs only GS° (from `OMod`), not `a ≤ ¼`. `IsCDF` smoothness enters through
U1X/U1dV (via `FlowIend`).

### 2.3 `energyCont_input`, `hE`, `ArcEndCont`
* **`energyCont_input`** (`LemmaU/Spec.lean:153`) [V]: joint continuity of
  `(τ, ρ) ↦ energyU λ₁ λ(τ) ρ (v τ) j` on `[τ₁, σ'] × (0, r_χλ₁]`. The integrand `PsiU·(sDer j v)²` is supported in
  `s ∈ [ln 28, ln(379.5λ₁/λ)]` ⊂ `[ln 14, ln Ymax]`.
  * Use a fixed superinterval locally in τ (Ψ vanishes outside its support: `PsiU_eq_zero_of_le/_ge`,
    `LemmaU/Weight.lean`) and `continuous_parametric_intervalIntegral_of_continuous'`.
  * Needs `PsiU` jointly continuous in `(λ, ρ, s)` for `ρ > 0` [I], and the `H` version of `sDer`.
  * MEDIUM 400–600. Same item as SCOPE_LEMMA_U M20. `hE` follows from it (restrict to `Iio σ ×ˢ univ`, `ρ > 0`;
    ρ > r_χλ₁ needs the same argument).
* **`ArcEndCont`** (`Glue/BootstrapLate.lean:225`) [V]: for every `GraphArc` on `[t₁, t(σ)]` through a member centre,
  `s ↦ dx X h k s x` (k = 1, 2) and `s ↦ ∫(dx 3)²` are left-continuous at the end cylinder time.
  * `graphFn` is `C^∞` on the closed rectangle by `invCoord_contDiffOn` (`Chart/IFT1D.lean:247`, with `U` = the open
    set where `∂_u(ξ∘γ̂) > 0`, as inside `Gauge.graphGauge`, `Gauge/Gauge.lean:211`).
  * `dx` is `iteratedDerivWithin` on `Icc (−X) X` (`LemmaO/Defs.lean:112`); `contOn_param` handles the integral.
  * Needs `Icc t₁ t(σ) ⊆ I` (`FlowIend`). SMALL–MEDIUM 200–350. Extract the smoothness step of `graphGauge` as a lemma
    `graphFn_contDiffOn`; A3 reuses it.

### 2.4 Lemma list (dependency order)
| # | lemma | size |
|---|---|---|
| B0 | restate `cont` → `cont_left`/`cont_right`; `hE` + `hM` | SMALL 40–80 (owner) |
| B1 | `Glue/SupCont.lean`: `supR_continuousOn_of_unif`, `supR_Icc_continuousOn`, `supR_moving_continuousOn`, `supR_Ico_eq_Icc` (dense end) | MEDIUM 200–300 |
| B2 | `lam_le_lam1_of_aQuarter` on `[τ₁,σ]` (from `lam_le_of_path`, `U1P/U1DGlue.lean:86`) and `a_le_quarter_near` (continuity of `AMod∘P`) | SMALL 80–120 |
| B3 | `Glue/ContTip.lean`: `.b1c`, `.f2`, the `wD2` part of `.b2core` from `U1X_holds` + `u_chart`; `derivWithin`↔`dxk` congruence | MEDIUM 350–500 |
| B4 | `Glue/ContRay.lean`: `.b2core` ray parts, `.b2E j`, `.b3bc` from `U1dV_holds`/`f_smoothV_of_U1dV` | MEDIUM 400–600 |
| B5 | `graphFn_contDiffOn` + `arcEndCont_of_flow` | SMALL–MEDIUM 200–350 |
| B6 | `LemmaU/JointCont.lean` (M20): `energyCont_input`, `hE` | MEDIUM 400–600 |
| B7 | `Glue/ContField.lean`: `cont_left_of`, `cont_right_of` for `bsCanon` data | SMALL 100–150 |

**Inputs:**
* `hsol` (from `modulation_bc`, given `P₁ ∈ OMod`: `t₁ ∈ I` + `det m(P₁) ≠ 0`);
* `IsCDF`/`SymAbout` on `Iend` (FlowIend, light module built; heavy module not compiled);
* `Num.TipS`, `SigmaTipBox`;
* members F2 (from `Mem`/`BS` in the restated fields) and `Reg`.

No Lemma U or SA input, so no circularity.

### 2.5 First two modules
**B-M1 `Glue/SupCont.lean`** (~250; imports `Glue.BootstrapInst`, `U1P.U1C`) [SONNET]:
```lean
theorem supR_continuousOn_of_unif {X : Type*} {s : Set X} {F : ℝ → X → ℝ} {J : Set ℝ}
    (h : ∀ τ ∈ J, ∀ ε > 0, ∃ δ > 0, ∀ τ' ∈ J, |τ' - τ| < δ → ∀ x ∈ s, |F τ' x - F τ x| ≤ ε) :
    ContinuousOn (fun τ => supR s (F τ)) J
theorem supR_Icc_continuousOn {F : ℝ × ℝ → ℝ} {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hF : ContinuousOn F (Icc a b ×ˢ Icc c d)) :
    ContinuousOn (fun τ => supR (Icc c d) fun x => F (τ, x)) (Icc a b)
theorem supR_moving_continuousOn {g : ℝ × ℝ → ℝ} {Yb : ℝ → ℝ} {a b y₀ : ℝ} (hab : a ≤ b)
    (hYc : ContinuousOn Yb (Icc a b)) (hY : ∀ τ ∈ Icc a b, y₀ < Yb τ)
    (hg : ContinuousOn g {p | p.1 ∈ Icc a b ∧ p.2 ∈ Icc y₀ (Yb p.1)}) :
    ContinuousOn (fun τ => supR {y | y₀ ≤ y ∧ y < Yb τ} fun y => g (τ, y)) (Icc a b)
```
Proof hints:
* `supR_continuousOn_of_unif`: `|supR s F − supR s G| ≤ sup |F − G|`, since `min · 2` and `insert 0` are
  1-Lipschitz.
* `supR_moving_continuousOn`: reparametrise to `t ∈ [0,1]`, then apply `supR_Icc_continuousOn`. The half-open end
  goes through `csSup` of a dense subset (`closure_Ico`, `ContinuousOn.image_closure`).

**B-M2 `Glue/ContTip.lean`** (~450; imports `Glue.SupCont`, `U1P.U1Main`, `Glue.ChartReg`) [OPUS signature, SONNET]:
```lean
theorem contOn_tip_bsOfMod (S : Shrinker) (D : SlowData6) (I : Set ℝ) (γ : ℝ × ℝ → ℂ) (θtip : ℝ)
    (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip) (htip : SigmaTipBox S) (τ₁ σ : ℝ) (P : ℝ → P4)
    {u θ hy ϑ : ℝ × ℝ → ℝ} {ϑ₁ : ℝ → ℝ} {θend : ℝ} (hle : τ₁ ≤ σ)
    (hsol : ∀ τ ∈ Icc τ₁ σ, P τ ∈ OMod S D.toSlowData I γ θtip ∧
      HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Ici τ₁) τ)
    (hreg : ∀ τ ∈ Icc τ₁ σ, MemGS S γ θtip (bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend) τ) :
    ContinuousOn (bsQ S D.toSlowData (bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend) .b1c) (Icc τ₁ σ) ∧
    ContinuousOn (bsQ S D.toSlowData (bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend) .f2) (Icc τ₁ σ) ∧
    ContinuousOn (fun τ => supR (Icc (34.25 : ℝ) 60) fun x =>
      yOf x * |wD2 ((bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend).w D.toSlowData τ) x| / 0.6) (Icc τ₁ σ)
```
Route:
* `U1X_holds` on `[τ₁, σ]` (σ = τ₁ is trivial) with `𝒪 = OMod`, `(Aa, Ab, Aβ) = AMod`.
* `u_chart` gives `B.uAt τ = uC(τ,·)` on `[−60, 60]`.
* `w_cont` with k ≤ 2 gives the sups; `contOn_param` gives `shapeRhoSq` for j = 0, 1.

### 2.6 Size, confidence, risks
**Size:** `cont` (B0–B4, B7) ~1.2–1.8k; with B5 and B6, **~1.8–2.8k**. Confidence medium.

**Risks.**
1. The owner may prefer keeping the field. Then the only alternative is to add F2-type content to `Reg` (changing
   member G) or to carry `a` in `D`; both are worse.
2. `derivWithin` junk at the chart ends (`x = ±60`, `y = 14`, `y = Ymax`). Each needs a congruence lemma (pattern:
   `ChartReg.iteratedDerivWithin_Icc_eq`).
3. `dProf` regularity in `y` (use the uniform lemma, not joint continuity).

## 3. Block C: far-field slope equation `slopeEq_input` (M6)

### 3.1 Statements
Lean target (`LemmaU/Spec.lean:102–104`) [V]:
```lean
def slopeEq_input (B : BSData) (σ : ℝ) : Prop :=
  ∃ cθ : ℝ, |cθ| ≤ 1 ∧ ∀ τ ∈ Ioo B.τ₁ σ, ∀ s ∈ Ioo (Real.log 28) (Real.log (379.5 * B.lam1 / B.lam τ)),
    SA.SlopeEqAt (B.a τ) (B.b τ) cθ (fun q : ℝ × ℝ => B.f q.1 (Real.exp q.2)) τ s
```
`SA.SlopeEqAt a b cθ V τ s` (`SA/Defs.lean:134`) [V] is `HasDerivAt (σ ↦ V(σ,s))` with value
`−(¼ − a − b cθ e^{−s})·V_s − e^{−4s}(G_ss − 5G_s + 6G)`, where `G = slopeG V(τ,·) = 𝔞(V)(V_ss − V_s) + 𝔟(V)V_s²`
(`LemmaO.coefA/coefB`).

Paper: `v44/lemmaU_v44.tex:63–65` (eq. V) [V]:
`∂_τV = −∂_y²(𝔞(V′)V″ + 𝔟(V′)V′²) − c∂_sV + β_s∂_sV`, with `β_s = b cos θ e^{−s}` and `c = ¼ − a`. It is cited to
"`lemmaS.tex` l.94" (the exact equation, hand).

**Match** [I, computed by hand]:
* With `f = H_y`, `y = eˢ`: `𝔞f″ + 𝔟f′² = e^{−2s} G(V)` and `−∂_y(Jκ_ss) = −e^{−4s}(G_ss − 5G_s + 6G)`.
* The translation term gives `cθ = cos θ_∞` up to the orientation sign; `cθ` is existential with `|cθ| ≤ 1`, so the
  sign is absorbed.
* So the Lean form is the exact equation (no remainder). **No mismatch** except the range. SA's version
  `SAHypT.slope` (`SAD1/HypT.lean:41–43`) covers only `s ∈ (ln 14, ln 700)`. `slopeEq_input` covers
  `(ln 28, ln(379.5λ₁/λ))` ⊂ `(ln 14, ln Ymax)`, since 379.5 < 700.

### 3.2 How Lemma S(A) gets it now
* It is assumed: field `SAHypT.slope` [V]. It is consumed by `SAD1/UEq.lean` (`u_equation`: `u_τ = −cu_s − εL(G(V) −
  G(U)) + R`, from `SlopeEqAt` + (P1)).
* `SA_theorem_holdsT` is proved only given `SAHypT`. No producer exists anywhere [V, grep]: neither for `(ln14, ln700)`
  nor for the moving range.

### 3.3 Existing Lean for deriving it [V]
| piece | where | role |
|---|---|---|
| `rescaledFrame` (`rescaledFrame_statement`) | `RescaledFrame.lean:90`, stmt `RescaledFrameStatement.lean:47` | `∂_τΓ = −κ_ss ν + (¼ − a)Γ + b` and `⟨Γ_τ,ν⟩ = −κ_ss + (¼−a)⟨Γ,ν⟩ + b⟨1,ν⟩` for `frameCurve γ t λ ξ`, from `IsCDF` + two-sided frame derivatives |
| `kssNu_reparam` | `GraphOpReparam.lean:118` | `κ_ss ν` invariant under reparametrisation |
| `Gauge.graphCurve`, `curv_graph`, `dS_graph`, `dS_curv_graph`, `gA`, `gB`, `gOp` | `Gauge/Reparam.lean:93–140` | graph over a line `y + i k(y)`: `κ = k″J^{−3}`, `∂_s = J^{−1}∂_y`, `∂_sκ = gA(k′)k‴ + gB(k′)k″²` (doc: matches `LemmaO.coefA/coefB`) |
| `graphEquation_of` / `graphGeom` | `GraphOpAssemble.lean`, `GraphOpKss.lean:64` | the template: normal graph over S₁ + `NormalGraphChartAt` ⇒ `u_τ` formula |
| `Gauge.graphGauge` | `Gauge/Gauge.lean:211` | the same for a graph over a fixed straight cylinder in physical time (`LemmaO.GraphCDF`) |
| `U1dV_holds`, `U1dVConcl` (`Θr, H` `C^∞` on open `W ⊇ regionV`, graph identity `Γ(Θr) = rayPt y H`, uniqueness) | `U1P/U1DV.lean:29`, `U1DVStatement.lean` | the jointly smooth ray chart on the moving region |
| `f_smoothV_of_U1dV` (`B.f = pθ H` on `regionV`) | `U1P/U1DV.lean:114` | links `B.f` to `H` |
| `Slice.pt_pxk` (Schwarz) | `U1P/Slice.lean` | commute `∂_τ∂_y` |
| `frameLaw_bsOfMod`, `frame_input_bsOfMod` | `Glue/FrameOfMod.lean` | two-sided `FrameLaw` with `B.a, B.b = AMod(P)` |
| C1 `kinematic_angle_eq_P1RHS` | `C1/GaugePDE.lean:165` | tangent-angle gauge of step 4 (normalized arclength, periodic odd θ): **not** applicable to a ray graph |
| K5 `wPath`, `wEquation` | `K5Join.lean`, `GraphOpMain.lean` | tip-chart `w`-equation; template only |

### 3.4 Lemma-by-lemma plan
| # | lemma | size |
|---|---|---|
| C1 | `Far/RayGraphGeom.lean`: for `c(y) = S.rayPt y (H y) = rayDir·graphCurve H y`: `|c′| = J`, `ν = rayDir(i − H′)/J` (orientation fixed), `J·κ_ss = ∂_y(gOp H)` (rotation invariance of `curv`/`dS`: rotation by a unit complex is an isometry; `curv_rescale`-style lemma), `gA = coefA`, `gB = coefB` | SMALL–MEDIUM 150–250 |
| C2 | `RayGraphChartAt` + `rayKinematics`: from `Γ(σ, Θ(σ,y)) = rayPt y (H(σ,y))` on an open `W`, `H_τ = J·⟨Γ_τ(τ,Θ), ν⟩` (differentiate the identity; `ν ⊥ Γ_θ`) | MEDIUM 200–350 |
| C3 | `rayGraphEquation`: with `rescaledFrame` and `kssNu_reparam`: `H_τ = −∂_y(gOp H) − (¼−a)(yH′ − H) − b(cθ H′ + sθ)`, with `(cθ, sθ)` from `rayDir` (signs [I]) | MEDIUM 300–450 |
| C4 | `slopeEqAt_of_rayGraph`: `∂_y` of C3 (Schwarz on `W`), then `y = eˢ`: `f_τ = −(¼ − a − b cθ e^{−s})V_s − e^{−4s}L G(V)`, in exactly the `SlopeEqAt` shape (`deriv`/`iteratedDeriv` of slices are local, so `eventuallyEq` with `pθ H`) | MEDIUM 300–500 |
| C5 | `Far/SlopeEqInst.lean`: `slopeEq_input_bsOfMod` and `saHypT_slope_bsOfMod` for `bsOfMod` (hence `bsCanon`) data from `U1dV_holds` + `f_smoothV_of_U1dV` + `frameLaw_bsOfMod`; `regionV` interior ⊇ `{τ ∈ Ioo, 14 < y < Ymax(τ)}` by continuity of `Ymax` | SMALL–MEDIUM 150–300 |

**Inputs** (all via `BS σ` and existing glue):
* `MemReg` on `[τ₁, σ]`;
* `a ≤ ¼` on `[τ₁, σ]` (F2);
* `hsol`, `IsCDF`/`SymAbout` on `Iend`, `Num.TipS`, `SigmaTipBox`.

No Lemma U or SA input, so **no circularity**. M6 feeds M7 (`LemmaU/VEq.lean`) and the P-e (`SAHypT`) producer.

### 3.5 First two modules
**C-M1 `Far/RayGraphGeom.lean`** (~250; imports `Gauge.Reparam`, `GraphOpReparam`, `Shrinker`) [SONNET]:
```lean
namespace CWFlow.Hairclip.Far
open Gauge
def rayCurve (S : Shrinker) (H : ℝ → ℝ) : ℝ → ℂ := fun y => S.rayPt y (H y)
theorem rayCurve_eq (S : Shrinker) (H : ℝ → ℝ) : rayCurve S H = fun y => S.rayDir * graphCurve H y
theorem gA_eq_coefA (p : ℝ) : gA p = LemmaO.coefA p
theorem gB_eq_coefB (p : ℝ) : gB p = LemmaO.coefB p
/-- `J κ_ss = ∂_y(gOp H)` and the unit normal of the ray graph. UNCOMPILED; sign of ν to be fixed. -/
theorem kss_rayCurve {S : Shrinker} {H : ℝ → ℝ} {O : Set ℝ} (hO : IsOpen O) (hH : ContDiffOn ℝ 5 H O)
    {y : ℝ} (hy : y ∈ O) :
    unitNormal (rayCurve S H) y = S.rayDir * (Complex.I - (deriv H y : ℂ)) / (√(1 + deriv H y ^ 2) : ℂ) ∧
    √(1 + deriv H y ^ 2) * kss (rayCurve S H) y = deriv (gOp H) y
```
**C-M2 `Far/RayGraphEq.lean`** (~400; imports `Far.RayGraphGeom`, `RescaledFrame`) [OPUS statement, SONNET]:
```lean
structure RayGraphChartAt (S : Shrinker) (Γ : ℝ × ℝ → ℂ) (Θ H : ℝ × ℝ → ℝ) (τ y : ℝ) : Prop where
  W : Set (ℝ × ℝ)
  W_open : IsOpen W
  mem : (τ, y) ∈ W
  Θ_smooth : ContDiffOn ℝ ∞ Θ W
  H_smooth : ContDiffOn ℝ ∞ H W
  graph : ∀ p ∈ W, Γ (p.1, Θ p) = S.rayPt p.2 (H p)
/-- The rescaled ray-graph equation. UNCOMPILED; the `b`-term signs follow `rescaledFrame`'s `+ b`. -/
theorem rayGraphEquation {S : Shrinker} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} (hγ : IsCDF I γ)
    {t lam xi a b : ℝ → ℝ} {Θ H : ℝ × ℝ → ℝ} {τ y : ℝ} (ht : t τ ∈ I) (hl : 0 < lam τ)
    (hT : HasDerivAt t (lam τ ^ 4) τ) (hL : HasDerivAt lam (-(1 / 4 - a τ) * lam τ) τ)
    (hX : HasDerivAt xi (-(lam τ * b τ)) τ) (hC : RayGraphChartAt S (frameCurve γ t lam xi) Θ H τ y) :
    HasDerivAt (fun σ => H (σ, y))
      (-(deriv (gOp fun z => H (τ, z)) y)
        - (1 / 4 - a τ) * (y * deriv (fun z => H (τ, z)) y - H (τ, y))
        - b τ * ((S.rayDir).re * deriv (fun z => H (τ, z)) y - (S.rayDir).im)) τ
```
(The exact `b`-term must come out of the proof; only `|cθ| ≤ 1` is used downstream. Check against
`BSMembers.lean:29–33` (frame vs graph `b`) and the `β_s = b cos θ e^{−s}` of LU:63.)

### 3.6 Size, confidence, risks
**Size: ~1.1–1.9k lines**, confidence medium. The analytic content is an exact identity; most tools exist.

**Risks.**
1. Sign and orientation. Ray charts come in two orientations (`rayChart_reflect`); `b_frame = −b_graph`
   (`BSMembers.lean:29`); the normal orientation fixes the sign of `cθ`.
2. `frameCurve γ t λ ξ` vs `FramePt.curve` (need `rfl` or a lemma).
3. `deriv`/`iteratedDeriv` of `V(τ,·) = B.f τ (exp ·)` are local only off the chart ends (fine on the open range).
4. `SlopeEqAt` uses `HasDerivAt` (two-sided) in τ; only `τ ∈ Ioo τ₁ σ` is asked.

## 4. Recommended global order (interleaving A, B, C with M6–M19 and the remaining GAPS items)

Principle: first the light glue that turns existing theorems into field producers (B, C), then the GS/G block (A),
which shares conversions with P-e and P-f, then the Lemma U energy core.

| step | item | size (lines) | notes |
|---|---|---|---|
| 1 | **B0** restate `cont` (owner decision) + `hE` `hM` | 40–80 | touches `BootstrapStatement`/`Bootstrap`/`BootstrapInst`/`BootstrapLate`; rebuild light chain |
| 2 | **B1–B4, B7** `cont` producer | 1.2–1.8k | independent; uses U1X/U1dV |
| 3 | **C1–C5** M6 slope equation (+ `SAHypT.slope`) | 1.1–1.9k | unblocks M7 and part of P-e |
| 4 | **B5** `ArcEndCont`, **B6** M20 `energyCont` | 0.6–0.95k | closes the `late_closed` residuals (with G4 done) |
| 5 | `init_gap`: first-cell B1(c) boxes at τ₁ (Cert3 table + Sobolev from Λ), F2 at τ₁ (`AMod` bound via `BmodM`/`cbarM`), B2′ sups, B3U(b,c) at τ₁ (Lemma W from (H3)) | 0.8–1.5k + cert | shares inputs with 6 |
| 6 | `det m(P₁) ≠ 0` via `ModM.subM_point` (`P₁ ∈ BmodM`) | 0.3–0.6k | then `P₁ ∈ OMod` closes, so `hsol` is unconditional |
| 7 | **A1–A4** `reg_closed` | 1.1–1.8k | |
| 8 | **A5** GS-2 + cert, **A6** | 0.5–1.0k + cert | also feeds `M1Inputs.gs2` |
| 9 | M7 VEq, M8 Transport, M9 EnergyId, M10 `NumU` Lean half | 3–5k | SCOPE_LEMMA_U §4 |
| 10 | P-e: `SAHypT` producers (28 fields, incl. `box_ramp` = A7a, `slope` from step 3, `ab`/`alpha_mod` from D1) and P-d D1 verifier bridge (`ā, β̄`) | 4–8k + cert | shared by `improve` (B2′, F2, B1(c) 0.79) and Lemma U |
| 11 | M15 = P-f zone-III conversion (crude part = **A7c**, sharp Z1/ramp norms for Lemma U) | 2–4k + cert | |
| 12 | **A7–A10** `reg_open` (A7a reuses step 10, A7c reuses step 11) | 1.5–3k | |
| 13 | M11–M14 Base/InnerRamp/OuterRamp/Forcing, M16 Launch, M17 PropU, M18 Cells, M19 Fine | 13–20k | the Lemma U core |
| 14 | M21 restated `ray_to_cyl` (G3, K₃ = 0.0541453, (H5)/FrameLaw/drift premises), M22 ClosureV2 → `improve`, `late_open` (B3U(a), F1 without factor 2, B4 strict via `memB4_closure_of_bs` + **`Zone3GeomHyp`** producer) | 3–5k | |
| 15 | `TrajObligation` (pointwise `pairings_le_totS` vs integrated `TrajHyp.energy`) | 0.8–1.5k | needed by `first_touch` (already wired) |
| 16 | G5b `ContSet` + box premise `hB` of `p2cEnd_bsOfMod` (path stays in `𝔅`: from `BS.inBmod` after closure; `B1cBox16` vs `B1cBox`; `Λ̄ ≥ sup L + 2C′` number) | 0.4–0.8k | |
| 17 | `M1Inputs.far`/`.energy` producers (if not already from `Zone3.buildM1Inputs_of_BS`; not checked here) | ? | flag |
| 18 | compile heavy `HairclipGlue/FlowIend.lean`; write `HairclipMain.lean` | 0.3–0.6k | last |

**Rough total to `hairclip_blowup`: ~45k lines (range 30–70k), low confidence.**

| part | lines |
|---|---|
| A + B + C | ~7–11k |
| Lemma U M7–M22 (SCOPE_LEMMA_U, minus M6 and A7c overlap) | ~22–28k |
| P-e/P-d | 4–8k |
| `init_gap`/det/G5b/Traj/Zone3Geom | 3–6k |
| certificates (`cert5`, GS-2, S₁ arm, (H5) axes) | outside Lean |

**Parallelism:**
* Steps 2, 3, 5 and 8 are independent of each other.
* Step 4 needs only 2's lemmas.
* Steps 10 and 11 gate 12 and 13.

## 5. Sources and what was not checked
* Read [V]:
  * `GAPS.md`, `SCOPE_LEMMA_U.md`, PROGRESS_LOG Session 4 §§7, 9–20;
  * `Glue/BootstrapInst.lean` (full), `Bootstrap.lean` (full), `BootstrapStatement.lean` (fields), `BSMembers.lean`
    (full), `HandOff.lean` (`IsCharts`, `slopeOf`);
  * `U1/U1Statement.lean` (full), U1P headers and the signatures cited, `Glue/ChartReg.lean` 152–256,
    `Glue/BootstrapLate.lean` 215–360, `LemmaU/Spec.lean` 83–156, `SA/Defs.lean` 120–140, `SAD1/HypT.lean` 38–46,
    `GraphOpStatement.lean`, `RescaledFrameStatement.lean`, `Gauge/GaugeStatement.lean`, `Gauge/Defs.lean`,
    `H6/Arc.lean` 95–140;
  * `v44/continuation_v44.tex` (full), `v44/GS_lemma_v44.tex` (full), `v44/bootstrap_v44.tex` (closure proof lines),
    `v44/lemmaU_v44.tex:58–66`.
* Not read: `U1_regularity_v44.tex` body, `C1_identification_v44.tex`, `lemmaO_v32.tex`, `step3_proof_v32.tex`,
  `lemmaS.tex` l.94 (the hand derivation of eq. V), proofs of the U1P theorems. The sign of `cθ` and the claim
  `gA = coefA` are taken from docstrings [I].
* Not checked: whether `energyCont_input`'s consumer quantifies σ′ existentially; whether `M1Inputs.far`/`.energy`
  have producers; the compactness of the B4 member sets used in A9.
