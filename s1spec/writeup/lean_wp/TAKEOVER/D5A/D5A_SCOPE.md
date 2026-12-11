# D5A scope: a Lean producer for `Glue.ZoneIIIData` (Dec 9 2026)

This is a read-only scoping. Nothing in the repo was edited. The gate scripts are in `gate/` and their results in `gate/out/`. Every gate was run at nice 19 under a VmRSS watchdog (kill at 800 MB, no ulimit -v). Peak memory was 34 MB and each run took under 1 s. Two runs of `d5a_gate.py` are identical apart from timing. The inputs `lemmaO_v32_consts.json` and `lemmaR_consts.json` are hash-checked against manifest_v39 by `common.use`. Labels: [cert] = arb or exact; [est] = estimate; [hand] = an argument not yet checked by machine.

## 0. Verdict

- **`intIII` cannot be met along the chain's route** (whole pieces plus a μ-grid, as in g_zone3/zone3.py):
  - with the exact kernel-checked Lemma O literals the room is only **4.5e-7 / 1.1e-6 / 3.0e-6 relative** (k = 0, 1, 2) [cert];
  - with the deviation literals now in the repo (`H6/Arc.devC/devF`) it **FAILS by 4e-6 / 1.5e-4 / 1.5e-4** [cert];
  - the frame drift (1e-5 λ₁), the coordinate Jacobians and the unit change of `coneFam'` each cost at least 1e-7, and Lean's rational tan/atan/log bounds cost more.
- **Fix without a new certificate and without touching `N2supR2`: the clipped-window route R6** (§4).
  - The zone-III window has log-length at most ln 2 and only partly meets the four chain pieces. The sup parts of the far pieces are bounded by a 4-cell step majorant.
  - Room [cert, arb]: **×1.335 / ×1.31 / ×1.084**. This holds with the repo's present `devC/devF` literals, the 1e-5 drift and a (1+1e-6) Jacobian allowance.
  - With 8 cells: ×1.40 / ×1.35 / ×1.092.
  - The Lean form is 10 closed numeric cases, one `norm_num` inequality each.
  - This also settles R_LNZ LN-2's "about 7-digit literals" warning: with R6, 4-digit intermediates suffice (§8).
- **`boxIII` and `ramp` are thin in the other direction**, against the literals in `LemmaU/Spec.lean`:
  - at the exact Lean Lemma O literals the rooms are 2.2e-5 (b1), 5.5e-5 (bz), −1.7e-6 (N²₀; it fails because C0 0.00227 > 0.00226524) and 1.8e-5 (N²₂);
  - with `devC/devF` they FAIL (b1 −2.3e-4, bz −2.2e-4, N²₀ −5.4e-4, N²₁ −3.6e-4, N²₂ −2.9e-4).
  - **Decision needed (D-2):** pad the eight `LemmaU/Spec.lean` literals by about 0.5% (table in §5). Their only numeric consumer is the not-yet-built `NumU` (Lemma U), which has consumer room ×1.24 (Z1) and 20–30% (N² at level 2, `LU_SCOPE` §3).
  - The alternative is a chain reproduction to about 1e-5, which is not realistic.
- **`seg3` and `box_out` have large room**: ×1.2 to ×2 and more on every component. They are mostly re-use.
- **The k = 3 part of `ramp`** (the time-integrated z₃² term) **needs Lemma R in Lean**. Lemma R is not formalised. This is the largest single new item (§6, U9).
- **Size:** about 5–9k Lean lines, plus Lemma R at 1.5–3k. That is roughly 25–45 agent-h at the observed rates. Risks are in §6.

## 1. The five fields (verbatim from `Glue/EndgameCanon5.lean:66–76`), what each needs, and the source

| field | Lean | numbers needed | source of the bound |
|---|---|---|---|
| `seg3` | `∀ τ ∈ Icc τ₁ σ, ∀ y ∈ Icc 60 350, rChi*λ₁ ≤ λ τ * y → SA.BoxAt B (3/20) (13/25) (161/1000) (61/100) τ y` | \|f\| ≤ 0.15, \|y f_y\| ≤ 0.52, \|v_A\| ≤ 0.161, \|∂_s v_A\| ≤ 0.61 on r ∈ [253, 350]λ₁ | the Z1 box (`boxIII` restricted to r ≤ 350) + Lemma dU + `fD_eq_vA` (as `A3Seg.boxSeg_of_members`). Rooms ×1.49 / ×1.24 / ≥ ×11 / 0.61 vs ≤ 0.50 |
| `box_out` | `∀ τ ∈ Icc τ₁ σ, ∀ y ∈ Icc 350 700, SA.BoxAt B (1/2) 1 (331/500) (1166/1000) τ y` | on y ∈ [350, 700], **no radius condition** | **two parts.** (i) λy < 253λ₁: member B3U(b,c) (y ≥ 56) gives 0.15 / 0.52 / 0.16 + δU, and \|∂_s v_A\| ≤ 0.52 + p·c₁₃α₁700^p ≤ 0.69. (ii) λy ≥ 253λ₁: the 700 box b0 0.22757, b1 0.54234 [cert], so \|v_A\| ≤ 0.228 + 0.161 and \|∂_s v_A\| ≤ 0.71. Rooms ≥ ×1.6 |
| `boxIII` | `LemmaU.zoneIIIBox_input B σ`: on 253λ₁ ≤ λy ≤ 379.5λ₁, \|f\| ≤ 0.10032, \|fD\| ≤ 0.41974, \|v\| ≤ 0.014291 | chain b0 0.1003144, b1 0.4197312, bz 0.0142902 | point bounds of `g_zone3.point_bounds` (cone family, §3 U5) |
| `ramp` | `LemmaU.rampNorms_input B σ`: k ≤ 2, `∫_{ln(253λ₁/λ)}^{ln(379.5λ₁/λ)} (sDer k v)² ≤ rampN2 k`; k = 3: `∫_{τ₁}^{σ} λ⁴ ∫_ramp (sDer 3 v)² ≤ λ₁⁴ q rampN2 3` | chain N² = (8.27996e-5, 0.1014835, 1.3566769, 25349.011) | `piece_norms` on [253, 331.5] (cone 300) and [331.5, 379.5] (cone 380). k = 3 uses `κ₄ = √2·0.12 + √R₄` (**Lemma R**) |
| `intIII` | `∀ τ ∈ Icc τ₁ σ, ∀ k : Fin 3, ∫_{LN.cIII B τ}^{ln 700} (sDer k (vA τ))² ≤ LN.nIIIneed k` | nIIIneed2 = 0.07144377, 0.32706373, 3.04441306 | four pieces (cone 300, cone 380, far 490, far 650.25) + δU (Lemma dU) |

Notes on the reading:
- **Physical window of `intIII`.** `cIII = max(ln 350, min(ln 700, ln(253λ₁/λ)))`, so in physical radius the window is `[max(350λ, 253λ₁), 700λ]`. It is a subset of `[253, 700]λ₁` and has `hi ≤ 2·lo`. In the hand-off ray coordinate it is `[lo, hi]` with `lo ≥ 253 − ε`, `hi ≤ 700 + ε`, `hi ≤ 2lo + 3ε`, where ε = 1e-5 is the drift (`frame_bounds`) [hand].
- **The ramp is fixed physically**, at `[253, 379.5]λ₁` (± ε). No clipping gain is possible there.
- `vA = v + δU` with `δU = U₁At − Uprof(α(τ))`. `intIII` is stated for vA, so the producer goes through v and Minkowski with `|sDer k δU| ≤ p^k c_δU y^p` (Lemma dU with exact `LemmaU.cdU`, as `LN.dUterm`). `boxIII` and `ramp` are stated for v directly.

## 2. Inputs available in the `hZ` context of `endgame_handOff''''`

From `ModPath`, plus the global premises already in `EndgameCanon5` (`hγ`, `hsym` from `flowIend_of_maxCDF`, `hN`, `htip`, `H`, `hP`), the following is available:

- `BS(σ)`, giving, at every τ ∈ [τ₁, σ]:
  - MemB4 (HypA on every cone/far member, on `[t₁, t(τ)]`);
  - MemB3Ubc;
  - MemF2 (|a|, |b| ≤ 1e-6), and through it `frame_bounds`: `(1−4e-6)(t−t₁) ≤ λ₁⁴`, drift ≤ 1e-5λ₁, λ ≤ λ₁;
  - MemReg (ray charts).
- `h5_of_handOff`: (H5) cone and far, i.e. OData on the whole cylinder `[−X, X]`.
- `HandOffWith.h3`: the (H3) windows.
- `Zone3CoverLate.cover_core`: a zone-III point lies on the member's B4 arc, with `hϑc` from `contOn_ϑ_bsOfMod`.
- `Zone3V2` machinery:
  - `ConeDev.memberDev_cone'/far'` (Lemma O deviations, no Horizon premise);
  - `ConeCover.covered` (the point lies on the member arc with |x_M| ≤ 1);
  - `ConeLocal` and `ConePoint` (local frame change, `slope_transfer`, `curv_local`);
  - `FrameChange*` (`FC.frame_jets`, `g3_bound`, `cov_bound`, `segment_L2`);
  - `Z4L2`/`Z4Core` (1-D change of variables on a measurable set, `l2_change`, `nWin_scale`).
- LN glue: the Lemma dU inputs on [τ₁, σ], `regularity_of_smooth`, `smooth_input_bsOfMod`.
- `LemmaO.lemmaO_core_numeric` + `NumbersCone/Far`. These are sharp: C1 ≤ 2336547/125000, C2 ≤ 2471557/25000, C3 = 357351/100; far 11164631/200000, 486386019/1000000, 134945. Also `LemmaO.C0_bound` + `H6.cone_C0_dev` (0.00227) and `far_C0_dev` (0.00093).

**Producer statement (proposed), new file `Zone3D5a/Canon.lean`:**
```lean
theorem zoneIIIData_bsCanon (S : Shrinker) (hN : Num.TipS S) (D : SlowData6) (I : Set ℝ) (γ) (θtip)
    (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip) (htip : SigmaTipBox S) (τ₁ : ℝ) (τm : EReal) (P : ℝ → P4)
    (u θ h ϑ : ℝ → ℝ) (θend : ℝ) (K : BSConsts) (hτm : (τ₁ : EReal) < τm) (hsol : …modulation_bc clause…)
    {P₁} (hP : toFP (P τ₁) = P₁) (H : HandOffWith S D.toSlowData γ θtip P₁ u θ h ϑ θend)
    (hR4 : LemmaR.R4Cert)                       -- only if Lemma R is a certificate premise (U9 option b)
    (σ : ℝ) (hσ : τ₁ ≤ σ) (hστ : (σ : WithTop ℝ) < toWithTop τm)
    (hBS : Step3.BS S D.toSlowData γ θtip (bsCanon …) K σ) :
    ZoneIIIData (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) σ
```
- Its premises are exactly those of `zone3Cover_bsCanon` + `LN.outer_bsCanon`, all of which are already discharged inside `endgame_handOff''''`. So `EndgameCanon6` drops `hZ` with no new premise (except `hR4` under option U9b).
- **Note:** `ZoneIIIData` holds for every `K`. The producer needs only the B4/B3Ubc/F2/Reg members, never `K`.

## 3. Route per field (the math, in Lean shape)

**Member selection (all fields).**
- A point with hand-off ray coordinate `Y ∈ [253−ε, 700+ε]` is assigned a member by piece:

| piece | member |
|---|---|
| [253−ε, 331.5] | cone `ϑ₁(300)` |
| [331.5, 379.5] | cone `ϑ₁(380)` |
| [379.5, 600.5] | far `ϑ₁(490)` |
| [600.5, 700+ε] | far `ϑ₁(650.25)` |

- The conclusion regions (|x| ≤ 1, GZ_H6 [cert]) are cone 300 = [250.44, 349.56], cone 380 = [330.60, 429.40], far 490 = [378.97, 601.03], and far 650.25 ⊃ [539, 761]. Every piece fits with margin ≥ 0.47.
- Arc membership follows `cover_core` / `ConeCover.covered`.
- New item: `ϑ₁ 650.25 ∈ farCentres` needs monotonicity of ϑ₁ on [490, 700] up to `θend` (`Glue/FarChain` has the far-family continuity).

**Pointwise (b0, b1, bz; far chained).** This mirrors `g_zone3.point_bounds`.
- Let `ψ₀` be the t₁ tangent angle relative to the ray at the corresponding t₁ point. The corresponding t₁ point has the same cylinder coordinate, and its radius differs by ≤ d₀L.
  - On [50, 379.6875], `tan ψ₀ ≤ F₀(window)`, from the (H3) window Sobolev bound (GZ_H6 literals: F₀ 0.0675761, S₀ 0.0108035).
  - Beyond that, `ψ₀ ≤ atan F₀ + (0.04/113)·√1.25·(Y − 379.5)`. This is the far-490 t₁ data m₂ = 0.04 plus the arclength factor, and needs a slope ≤ ½ bootstrap.
- Then:
  - `|f| ≤ tan(ψ₀ + d₁)`;
  - `|y f_y| ≤ σ^{3/2}(D₁·y/(y − d₀L) + (y/L)·(d₂ + 1.5 m₂ d₁(2s₀ + d₁)))`, with `σ = 1 + b0²`;
  - `|v| ≤ σ d₁ + S₀ + p U₁(y + d₀L)·d₀L/y`.
- These are pointwise (Lean has no cells). The sup over y ∈ [253, 379.5] is a finite check per (H3) window, because every term is monotone on each window piece. The gate shows the 1/64-cell form is already ≥ the chain's 1/4-cell numbers, so pointwise Lean is at least as sharp.

**L² pieces.** `piece_norms` split as `n_k = A_k + B_k√ℓ`:
- A is the L² part: for k = 2, `N2f = (b/L)^{3/2} sf² (sp^{1/4} K_s + 3F κ₂² ℓ_x)` with `K_s = (n₃ + √(C₃t)) + 3 p_m κ₂² ℓ_x`.
- B is the sup part.
- In Lean: per piece P and any subset W ⊆ P, `∫_W (sDer k v)² ≤ (A_P,k + ‖B_k‖_{L²(W)})²`. B is a step majorant. The proof uses Minkowski plus `FC.g3_bound` plus the 1-D change of variables (`Z4Core.l2_change` pattern).

**Field routes:**
- `intIII`: route R6 (§4) + Minkowski with δU.
- `ramp`, k ≤ 2: whole pieces (the ramp is fixed physically), with the padded literals (§5).
- `ramp`, k = 3: `N3f` uses `κ₄ = √2 M + √R₄(t_h)`, the time-averaged L² of g₍ₓₓₓₓ₎ (**Lemma R**). Then `∫_{τ₁}^{σ} λ⁴(·)dτ = ∫_{t₁}^{t(σ)}(·)dt` (FrameLaw `t′ = λ⁴`), and `t − t₁ ≤ λ₁⁴/(1−4e-6)`.
  - That horizon is 3.1e-6 above `λ₁⁴ qU`. The N²₃ room absorbs this (3.9e-5 chain form; more with the pad), so `modAB_input` is not needed [cert].
  - It also needs the 4th-order frame jet `G⁗ D⁷ = …` (FrameChangeCore has orders ≤ 3).
- `boxIII`: pointwise, on the cone pieces.
- `seg3`: `boxIII` + δU, with large room.
- `box_out`: B3Ubc part + 700-box part (chained far, b0 0.2276, b1 0.5423), with large room.

## 4. The `intIII` gate (gate/d5a_gate.py, d5a_gate_r5.py, d5a_gate_r6.py; arb 128 bits) [cert]

NEED2 is `nIIIneed2` from N2PAD (0.0714437695…, 0.3270637312…, 3.0444130631…).

| route | n^III (k = 0, 1, 2) | room rel vs NEED2 |
|---|---|---|
| R0 chain constants, whole pieces, μ-grid 400 (= certified n^III with exact c_δU) | 0.07144374, 0.32706359, 3.04440656 | 4.1e-7, 4.4e-7, 2.1e-6 |
| R1 repo literals devC/devF/C0 | 0.07144406, 0.32711286, 3.04486908 | **−4.0e-6, −1.5e-4, −1.5e-4 FAIL** |
| R2 exact kernel Lemma O literals (C0 0.00227/0.00093) | 0.07144374, 0.32706338, 3.04440385 | 4.5e-7, 1.1e-6, 3.0e-6 (too thin for Lean) |
| R3 clipped windows (μ-grid 4000, ε = 1e-5, ×(1+1e-6)) | 0.07137757, 0.24649128, 2.64165398 | 9.3e-4, 0.327, 0.152 |
| R5 = R3 + far sup parts as 64-cell step majorant | 0.04874, 0.18012, 2.46525 | 0.466, 0.816, 0.235 |
| **R6 (proposed Lean route), 4 far sub-cells, 10 cases, no grid, R2 literals** | 0.05353, 0.24976, 2.80837 | **0.335, 0.310, 0.0841** |
| R6, R1 literals (devC/devF as in repo) | 0.05353, 0.24980, 2.80883 | 0.335, 0.309, 0.0839 |
| R6, 8 sub-cells (18 cases) | 0.05094, 0.24251, 2.78763 | 0.402, 0.349, 0.0921 |

**R6 in Lean.**
- Fix the window `[lo, hi]` in the hand-off coordinate. There is one case per cell `c` containing `lo`: the 2 cone pieces and the 2×4 far sub-cells. Then `W ⊆ [a_c, min(2b_c + 3ε, 700 + ε)]`.
- Each cell meeting the container contributes `B_cell² · ln(min(b,hi)/max(a,lo))` to `‖B‖²_P`. Each piece met contributes `A_P`.
- The sum over pieces is `Σ (A_P + ‖B‖_P)²`. Then `(√Σ + p^k c_δU 700^p √ln 2)²·(1+1e-6) ≤ NEED2_k`.
- Every case is a closed expression in rationals, logs of rationals, `atan`/`tan` of rational bounds and `y^p`. These use the GZ_H6 `ri.py` bounds: `atan A ≤ A`, `tanAdd_bounds`, `q^5000 ≥ y^5123`, `ln x ≤ (x−1)/√x`. With ≥ 8% room these are harmless.
- **Owed before the Lean numerics:** an exact-rational (ri.py-backend) replay of R6 and of the box/ramp rows (U0b).
- The worst case is `lo ∈ [253, 331.5]` (container [253, 663]) for k = 1, 2, and `lo ∈ cone-380 piece` for k = 0.
- **Sensitivity:** whole-piece n^III per 1e-4 relative change of each deviation is in `d5a_gate.json` → `sensitivity_R0_dev_x1.0001`.

## 5. `boxIII` / `ramp` literal rooms (gate/d5a_gate_box.py, d5a_gate.json) [cert] and decision D-2

Values are rooms relative to the present `LemmaU/Spec.lean` literals.

| quantity | literal | chain (R0) | exact Lean LemmaO (R2) | repo devC/devF (R1) | R2 + sharp C0 | proposed pad (+≈0.5%) | room of R1 vs pad |
|---|---|---|---|---|---|---|---|
| b0 | 0.10032 | 5.9e-5 | 5.6e-5 | 1.7e-5 | 5.6e-5 | 0.1009 | 5.8e-3 |
| b1 | 0.41974 | 2.1e-5 | 2.2e-5 | **−2.3e-4** | 2.2e-5 | 0.4220 | 5.2e-3 |
| bz | 0.014291 | 5.8e-5 | 5.5e-5 | **−2.2e-4** | 5.9e-5 | 0.01437 | 5.3e-3 |
| N²₀ | 8.280e-5 | 5.2e-6 | **−1.7e-6** | **−5.4e-4** | 6.1e-6 | 8.33e-5 | 5.5e-3 |
| N²₁ | 0.10149 | 6.4e-5 | 6.6e-5 | **−3.6e-4** | 6.6e-5 | 0.1021 | 5.6e-3 |
| N²₂ | 1.3567 | 1.7e-5 | 1.8e-5 | **−2.9e-4** | 1.8e-5 | 1.3640 | 5.1e-3 |
| N²₃ | 25350 | 3.9e-5 | 3.9e-5 | 2.3e-5 | 3.9e-5 | 25480 | 5.1e-3 |

- **Step majorants do not fix this.** With 32 sub-cells and local point bounds, N²₁ gains 29% and N²₂ 6%, but N²₀ (bz-dominated) gains only 1e-5, and the Z1 box gains nothing.
- **D-2 (Micah / main session):** pad the eight literals as in the table.
  - Where: `LemmaU/Spec.lean` `rampN2`, `zoneIIIBox_input`. Per DESIGN1, in-place edits in `LemmaU/` are allowed; its only importers are A3Improve, A4Wire and EndgameCanon5, which pass it through as a premise.
  - What it costs: the Lemma U numeric consumer (`NumU`, not built yet) must then use the padded values. The Z1 box enters `Z1R` → the `K^o` fold → ΔR; N² enters ΔR and ΔR^b. ΔR₂ is 3% of the level-2 budget, and the (K2) slack after the bhat101 retune is 1.0100653. A 0.5% pad moves ΔR₂ by about 6e-5 abs, ≪ 1% of B̂₂ [est].
  - **Owed:** rerun the bhat101 retune closure (`g_zone3` → `g_closure`) with the padded Z1/N² as inputs, as a small certified addendum stage, before the edit.
  - With the pad, D5a can use `memberDev_cone'/far'` and the `devC/devF` literals unchanged (room ≥ 5e-3), so no sharp-deviation lemma is needed.
- **Alternative without the pad:** the exact LemmaO literals and a new sharp `cone_C0_dev ≤ 0.002266`, and Lean must reproduce the chain to 2e-6 (N²₀ 6.1e-6 room). Not recommended.

## 6. Units, sizes, risks

Rates: the repo's 1-D analysis has run at about 1100–1400 lines per agent-hour (WP3, K6). The estimates below assume that rate.

| unit | content | lines | risk |
|---|---|---|---|
| U0b | Python: ri.py (exact rational) replay of R6, the boxes, N² (padded) and the 700-box; `@cert` literal table; the D-2 addendum stage (retune closure rerun with padded Z1/N²), pinned in a new dir | (py 300–500) | low |
| U1 | `Zone3D5a/Statements.lean`: producer statement, piece/cell data, ε conventions | 150–250 | low |
| U2 | `Member.lean`: piece → member, arc membership with \|x_M\| ≤ 1 (cover_core + ConeCover pattern, 4 members incl. far 650.25), `ϑ₁ 650.25 ∈ farCentres` | 400–800 | medium (far 650.25 centre membership; ε at 700) |
| U3 | `Dev.lean`: Lemma O at each member via `memberDev_cone'/far'`; `coneFam'` unit 1+1e-5 factor bookkeeping (≤ 2e-5 rel) | 150–300 | low |
| U4 | `T1Slope.lean`: (H3) window Sobolev at t₁ (F₀, S₀, D₁ per window; reuse ZS/GZ_H6 literals) and the chained far t₁ slope `ψ₀(Y)` (far-490 m₂ data, slope-½ bootstrap) | 400–700 | medium |
| U5 | `Point.lean`: cyl→ray pointwise b0/b1/bz (+ far chained); `boxIII`, `seg3`, `box_out` (incl. B3Ubc part, Lemma dU, `fD_eq_vA`) | 800–1400 | medium (b1 formula, t₁-point correspondence) |
| U6 | `L2Piece.lean`: per-piece `(A_P + ‖B‖_{L²(W)})²` for k ≤ 2 on any measurable W ⊆ P (Z4 l2_change, FC.g3_bound) | 800–1300 | medium–high |
| U7 | `IntIII.lean`: R6 case split (10 cases), Minkowski with δU, `intIII` | 300–600 (+ generated numerics) | medium (log/atan/pow numerics; room 8%) |
| U8 | `Ramp.lean`: k ≤ 2 whole pieces; k = 3 with 4th-order frame jets, time change of variables `dt = λ⁴dτ`, horizon (1−4e-6) | 600–1000 | medium–high |
| U9 | **Lemma R** (`lemmaR.tex`, 109 lines): `(1/t)∫∫ g₍ₓₓₓₓ₎² ≤ R₄(t)` on \|x\| ≤ 1+w from the Lemma O energy machinery (E3 + one level), numbers R₄(L = 50, 1.6001e-7) ≤ 0.366035. (a) prove in Lean; (b) fallback: a stated `LemmaR.R4Cert` premise (an analysis fact, not a number — **not recommended** as a final state) | (a) 1.5–3k | high (new energy level; the shape is known from E1/E3) |
| U10 | `EndgameCanon6.lean`: discharge `hZ` with `zoneIIIData_bsCanon` | 100–200 | low |

- **Total:** 3.7–6.6k lines + U9 (1.5–3k), plus about 0.5k generated numerics. That is about 25–45 agent-h.
- **Order and parallelism:**
  1. U0b and U1 first.
  2. Then U2, U3, U4 and U9 in parallel.
  3. Then U5 and U6.
  4. Then U7 and U8.
  5. Then U10.
- **Gates:** a Fable statement review after U1, and before U6/U7 (piece-L² statement); a final review.

**Risks:**
1. The k = 3 ramp needs Lemma R. Without U9a, `ramp` stays conditional.
2. Far chained t₁ slope (U4): the slope-½ bootstrap and the arclength factor are hand-only in the chain.
3. Far 650.25 member and centre membership.
4. 4th-order frame jets (U8).
5. D-2 literal pad: Lemma U side to confirm.
6. The chain's `F0MAX`/tilt `e` validity windows: Lean uses its own honest regions (GZ_H6), which are wider, so this is fine.
- **Not a risk:** `intIII` numerics, once R6 is adopted (8.4% at k = 2).

## 7. Findings (no repo edits)

- **F-1.** The `intIII` premise is not reachable along the certified chain route. N2PAD's "room 2.9e-8 / 1.4e-7 / 2.1e-6 abs" is relative to the arb chain value, which Lean cannot reproduce (R1 fails, R2 is ≤ 3e-6). **Adopt R6.** No re-pad of N2supR2 and no new certificate are needed for `intIII`.
- **F-2.** The `boxIII`/`rampN2` literals in `LemmaU/Spec.lean` are 6-digit roundings of the chain with room 5e-6..6e-5. They fail under the repo's own `devC/devF` deviation literals. Decision D-2: pad by 0.5%, with a Lemma U consumer recheck.
- **F-3.** `box_out` has no radius premise, so on y ∈ [350, 700] with λy < 253λ₁ it is fed by B3Ubc, not zone III. The A3 report lists `box_out` as "D5a", but half of it is the zones I/II route (`boxSeg_of_members` pattern).
- **F-4.** g_zone3's `U1(b)` uses the physical radius, which is correct for v = f − U₁(physical). The `vA` fields (`seg3`, `box_out`, `intIII`) need the δU (Lemma dU) step; `boxIII`/`ramp` are on v.
- **F-5.** The time ratio for Lemma O follows directly from `frame_bounds`: (1+4e-6)·1.6e-7 = 1.6000064e-7 ≤ 1.6001e-7. Only the `H6.Horizon`-based lemmas need the `coneFam'` trick. The k = 3 horizon `λ₁⁴/(1−4e-6)` exceeds `λ₁⁴qU` by 3.1e-6 relative, which is absorbed.
- **F-6.** The chain's n^III μ-loop already takes the sum over **all four whole pieces** (for μ ∈ [0.858, cut/350]), i.e. it is the whole-[253, 700] bound. All the room of R6 comes from that slack.

## 8. Relation to review R_LNZ LN-2 ("the producer needs about 7-digit literals")

- **LN-2 is correct for the chain route**, and the gate confirms it. With R0/R2 the relative room is 4e-7..3e-6, so any intermediate n^III literal would need about 7 significant digits, and the paper's `(0.071444, 0.32707, 3.0445)` does not fit.
- **The gate shows the chain route is not reachable in Lean in the first place.** R1, with the repo literals, FAILS by up to 1.5e-4. R2, with the exact kernel literals, leaves ≤ 3e-6, and drift, Jacobians and rational tan/atan/log bounds each cost more than that.
- **Under the recommended R6 route the 7-digit requirement disappears.**
  - `intIII` is proved directly against `LN.nIIIneed k`, which is defined as `N2supR2 k − innerN BhLit k` and needs no literal.
  - The worst case has relative room ×1.335 / ×1.31 / ×1.084.
  - If a named intermediate is wanted, 4 significant digits rounded up suffice: `n^III_R6 ≤ (0.05354, 0.2499, 2.809)` against NEED2 `(0.0714437…, 0.3270637…, 3.0444130…)`. With the repo devC/devF the values are 0.053531 / 0.249802 / 2.808826.
  - The per-case ingredient literals (piece A/B parts, cell B-values, logs) can be 4–5 digits outward, chosen by U0b's exact replay.
- **Text round:** replace lemmaU_v44.tex:396's n^III quote by the R6 statement, or by `n^III ≤ nIIIneed` with the R6 values. This is LN-2's text item, updated.

## Files
- `gate/d5a_gate.py` (R0–R4, Z1/N², 700 box, sensitivity), `gate/d5a_gate_r5.py`, `gate/d5a_gate_r6.py` (env `D5A_VAR=R1|R2`), `gate/d5a_gate_box.py`, `gate/run_watch.sh`.
- `gate/out/*.json` and logs; `gate/out/c0sharp/` (R2 with chain C0). `gate/SHA256SUMS`.
- These import, read-only, `step3nl_v4c_lemmaU_bhat101/tools/g_zone3.py` (sha d0207ee0…) and `common.py`.
