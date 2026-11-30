# DESIGN_NUMMOD: `Num.Mod` and unit M (the modulation algebra) for WP-20

28 Nov 2026. Fable (design; read-only on the proof tree and on Lean). Labels: [cert] exact-rational recheck of mine;
[read]; [hand]; [est]. Nothing here says step 3 is closed. Companion: `REVIEW_WP20S2.md`.
Includes the coordinator's inputs from `R_WP22/REVIEW_WP22.md` (D-2, D-3, X-1): §6, §7, §8.

## 0. Decisions in one page

1. **Unit M works at one time**, on the state `(α, a, b, β, w)` with `ModEq` + `Constraints`, as `E02S` does. It never
   touches the path-level `AMod` of WP-19; one bridge lemma links the two (§9).
2. **One exact identity, then bounds.** `ModEq` is the linear system `xᵀ(G + E) = R`. Unit M defines `G`, `E`, the four
   pieces of `R` and `H = (G⁻¹)ᵀ` as Lean reals built from inner products of fixed functions, proves
   `x = H(R − Eᵀx)`, and bounds every piece. All consumers are corollaries.
3. **`Num.Mod` has three kinds of field** (§2): Gram entries and norms; form sups on `{f₁,f₂}^⊥` / `{f₁,f₂,f₃}^⊥` in the
   style of `NumSpectral.q2lead`; pointwise or integral sups of coefficient functions (strip, `E` matrix, the
   integrated-by-parts nonlinear pairing). No composite constant is a field.
4. **Composites are closed arithmetic** (`ModArith`, §3): `H` entry bounds, `lead`, `c_F`, the Neumann constant, `LOOPC`,
   `HOB`, `H12AB`, `H12B`, `DAB`, `Π₃^true`, `N(α_E)`, the forcing total, and the eight `EIC` modulation constants.
5. **Five exports** (§4): `ModBounds` (the EIS U-3 state form); `ModBoundsR2` (the `closure.py` constant-strip form,
   needed by `Cells.TrajHyp.alpha_ode`); `ModFine` (`β` and `(a,b)` minus their leads); `E0_mod`; `E2_mod`.
6. **`𝔅` must include `c_j = 0`** (§9): yes, use `𝔅_mod ∩ {c₁ = c₂ = c₃ = 0}`.
7. **`λ̃`: the exact double everywhere** (§8).
8. **Staging.** The integrated-by-parts nonlinear pairing (MOD_IBP) is about half of the work and the main risk. It is
   isolated as one interface `NlPair`. Stage 1 proves all five exports from `NlPair` + `Num.Mod`; stage 2 proves
   `NlPair`. After stage 1 the interface shrinks from three statements (`ModBounds`, `E0_mod`, `E2_mod`) to one.
9. **Gate first.** A Python replay of the whole of unit M in exact rationals (`mod_replay.py`, G0) before any Lean
   proof. The preview I ran shows why (§3, §10 R-1).

## 1. The algebra (one time)

`w̃ = χw`, `g₀ = χψ̂₃`, `f₁ = χψ₁`, `f₂ = χψ₂`, `f₃ = D.f3`, `⟨·,·⟩ = ipRho`. With
`χM = −βg₀ − 2αβχĥ₂ − af₁ − bf₂ + aχA₁(u) + bχB₁(u)`, `ModEq` reads, for `j = 1, 2, 3`,

    a(⟨f₁,f_j⟩ − ⟨χA₁(u),f_j⟩) + b(⟨f₂,f_j⟩ − ⟨χB₁(u),f_j⟩) + β(⟨g₀,f_j⟩ + 2α⟨χĥ₂,f_j⟩) = R_j,
    R_j = ⟨Lw̃,f_j⟩ − ⟨[L,χ]w,f_j⟩ + ⟨χΦ_F,f_j⟩ + ⟨χN(w),f_j⟩.

So `G = (⟨f₁,f_j⟩; ⟨f₂,f_j⟩; ⟨g₀,f_j⟩)` (rows `a, b, β`), `E = (−⟨χA₁(u),f_j⟩; −⟨χB₁(u),f_j⟩; 2α⟨χĥ₂,f_j⟩)`, and
`x = H(R − Eᵀx)` when `det G ≠ 0`. This is MOD_LEMMA / E0L:30 [read]. The pieces of `R`:

| piece | definition | bound | uses `c_j = 0` |
|---|---|---|---|
| `R^lin_j` | `⟨Lw̃, f_j⟩` | `j = 1,2`: projected Gram `G_π` of `(L*f₁, L*f₂)`; `j = 3`: `⟨w̃,u₃⟩ + λ̃⟨w̃,f₃⟩`, `‖u₃‖ ≤ ε₁` | yes (projection; `⟨w̃,f₃⟩ = 0`) |
| `R^S_j` | `−⟨[L,χ]w, f_j⟩` | strip: `Σ_i κ_{j,i}S_i` (U-3) or `Σ_{i≤2} κ′_{j,i}S_i` (R-2) | no |
| `R^F_j` | `⟨χΦ_F, f_j⟩` | `‖χΦ_F‖ ≤ F_n(α)` (WP-21 field) and the Gram of `f_j` | no |
| `R^N_j` | `⟨χN(w), f_j⟩` | MOD_IBP: `m_j\|α\|A` + quadratic forms + cubic + strip (`NlPair`) | no |
| `E` | above | `α`-part (`e`), `w`-part (`P`), strip part (`IS`), `E_{3j}` | yes: `E_{1j}` drops `⟨χw,f_j⟩ = c_j` |

## 2. `Num.Mod`: the fields

`structure NumMod (S : Shrinker) (D : SlowData) (CM : ModC) : Prop`, constants in a new record `ModC` (generated,
`@cert` tags). Every field is about fixed functions of `S₁`, `ψ̂₃`, `ĥ₂`, `f₃`. Sources are under `step3nl_v4c/`.

| group | field (meaning) | certificate | literals |
|---|---|---|---|
| **G-a** Gram | `⟨f₁,f₁⟩, ⟨f₁,f₂⟩, ⟨f₂,f₂⟩ ∈` boxes; `\|⟨f₁,f₃⟩\| ≤ g₁₃`, `\|⟨f₂,f₃⟩\| ≤ g₂₃`; `⟨g₀,f₁⟩, ⟨g₀,f₂⟩, ⟨g₀,f₃⟩ ∈` boxes; `‖f₃‖ ≤ nf₃`; `‖g₀‖` (have: `g0norm`); `⟨g₀,f_j⟩`-based `n₁₂₃` (have: `proj123`), plus the sharper certified `N3Pi = 6.58052…` from the intersected `G₃₃` | `gram8_g1s4.json` `[6..7]`, `psi3ip.json` + `lem_integrals.json SP`, `lyap_consts2.json psif3`, `lyap_extra.json`, `pair_f3.json g0`, `e0_lemma_consts.json n3_proj` | 12 boxes |
| **G-b** lead | `∀ v ∈ SpecClass, v ⊥ f₁,f₂, ∀ h₁ h₂ : (h₁⟨Lv,f₁⟩ + h₂⟨Lv,f₂⟩)² ≤ (ĝ₁₁h₁² + 2ĝ₁₂h₁h₂ + ĝ₂₂h₂²)‖v‖²`, with `Ĝ_π` a literal majorant of the projected Gram | `gram8` Schur complement (`ibp_consts.py:38`); needs export of `Ĝ_π = mid + diag(rad)` | 3 |
| **G-c** `f₃` residual | have: `u3res` (`EPS1`, `XU3`) | – | – |
| **G-d** forms | `Qfull`: for `v ⊥ f₁,f₂,f₃` and `(y₁,y₂)` the 2×2 lead (as in `q2lead`): `\|y₁⟨g_A,v⟩ + y₂⟨g_B,v⟩ + H₃₃^{loop}(e₁₃y₁ + e₂₃y₂)⟨g₀,v⟩\| ≤ QFULL‖v‖²`; `q2lead` (have) | `bloop.json Qfull_f123perp/abs_upper = 6.19418`; the exact form is `bloop_forms.py` (to transcribe in M-S, with the sign check of §10 R-4) | 1 (+ the box of `(H₃₃e₁₃, H₃₃e₂₃)` the form is certified over) |
| **G-e** `E` matrix | `α`-part: `\|⟨χA₁(u₀),f_j⟩\| ≤ e₁ⱼ\|α\|`, `\|⟨χB₁(u₀),f_j⟩\| ≤ e₂ⱼ\|α\|` (`\|α\| ≤ 10⁻³`); sharp `j = 3`: `⟨g_A,f₃⟩, ⟨g_B,f₃⟩ ∈` boxes and `\|⟨χA₁(u₀),f₃⟩ + α⟨g_A,f₃⟩\| ≤ r₁α²`, same with `r₂`; `2⟨χĥ₂,f₃⟩ ∈` box. `w`-part: the `L²(ρ)` norms `‖χqf_j/α_g‖ ≤ Pq1_j`, … (4 per `j`, sup over the box `\|w\| ≤ 0.02`, `\|α\| ≤ 10⁻³`). Strip part: `IS*_j` integrals | `lem_integrals.json` (`e1_j`, `e2_j`, `Pq1_j`, `Pc1_j`, `Pq0_j`, `Pc0_j`, `ISq_j`, `ISc_j`, `ISqk_j`, `ISck_j`); `bloop.json` (`e13`, `e23`, `r1`, `r2`, `E33`) | ~40 |
| **G-f** strip commutator | `∫_strip ρ\|f_j\|\|coef_i\| ≤ κ_{j,i}` (`i = 0..3`; `coef_i` = `comCoef i`, already in `E0TDefs`); R-2: `∫_strip ρ\|2f_jχ″ − 4f_j′χ′ + 4φ′f_jχ′\| ≤ κ′_{j,2}` | `lem_integrals.json kappa_j`; `v4bcert/out/r2_strip_ibp.json kappa_new` (unpinned: R_WP22S) | 15 |
| **G-g** `NlPair` data | per component `i ∈ {a,b,β}`, with the dual test function `Ψ_i = Σ_j H_{ij}χf_j`: `m_j` (`α`-linear), `γ^i_{ab}` (6 quadratic coefficients), `M₁,M₂,M₃` (cubic remainder), and their strip `L¹` versions | `ibp/run_0.0005_0.02_n8.json`, `final_5e-4.json quad_cubic`, `strip` | ~60 |
| **G-h** norms already in `NumE0N` | `GABN`, `NH2R`, `RA2`, `RB2` | – | – |

Notes.
- **G-b avoids `L*`.** The field is a form bound, like `q2lead`; Lean never defines the adjoint and never integrates
  by parts against `f₁, f₂`. The alternative (define `L*f_j`, prove the adjoint identity, take 10 Gram entries, do the
  Schur complement in Lean) checks more in the kernel, at about +400 lines; `L*f₁` and `L*f₂` have correlation −0.998,
  so the interval arithmetic would be delicate. I recommend the form bound now.
- **`H` is not a field.** It is defined as the inverse transpose of the true `G` and bounded in Lean from G-a by the
  block formula (`M⁻¹`, Schur complement `s = g₃₃ − rM⁻¹c ≥ 0.0311`). `E02C.H33` and `OFFD` then become theorems.
- **G-g is defined through derivatives, not expanded formulas**, as `acoef` and `R3` are in `NumE0T`: the density of
  the integrated-by-parts pairing is built from the EIS coefficient functions (`cC`, `d010C`, …) and `deriv`; the
  fields bound its second-order Taylor coefficients at `w = 0` and its third-order remainder on the jet box. This
  avoids a Lean copy of `ibp_gen.py` (290 kB). Whether the existing run JSON holds exactly these quantities, or a small
  certified export stage is needed (new directory, as `d1_export`), is decided in M-S2 (§5). **An export stage needs
  Micah's OK.**
- G-a, G-b, G-d, G-e read floats that the scripts stored without outward rounding in places (`ibp_final.py` uses numpy
  for `d`, `τ`, `m_ab`). Lean takes ingredient literals only from arb-certified keys; the float glue is redone in Lean.

## 3. Closed arithmetic (`ModArith`, `norm_num`)

1. `det G ≠ 0`; entry bounds of `H` (`|H₃₁|, |H₃₂| ≤ 1.31e-5, 1.93e-5`; `H₃₃ ≤ 32.1486`; the 2×2 block within 1e-4 of
   `M⁻¹`).
2. `lead_i = (h_iᵀĜ_πh_i)^{1/2} + |H_{i3}|ε₁` and the `(a,b)` vector form; `OFFD`; `c_F` from the Gram of `f_j`; `DAB`.
3. Neumann: with the reference matrix `N_ref` (at `|α| ≤ 5·10⁻⁴`, `A, W₁ ≤ 10⁻³`, strip sups `≤ 0.02`) and a rational
   weight vector `d > 0`: `N_ref d ≤ νd`, `ν < 1` (certificate: `ν = 0.0466`). Lean chooses its own rational `d`.
4. The eight `EIC` constants: `BETA0`, `BETA0_dlead`, `BETA1`, `QB`, `BETAF`, `CAB0`, `CAB0_dlead`, `MAB`, `QAB`, `PHIAB`,
   and the strip forms `SF_*` (U-3) and `STRIP_*_R2`. `QB` and `QAB` are maxima of a quadratic form over the simplex:
   in Lean, `Σ J_{ab}N_aN_b ≤ QB(A + W₁ + B)²` for `N ≥ 0`, a 3-variable copositivity fact.
5. E0 composites: `LOOPC = n₁₂₃H₃₃(|e| + α_E|r|)`, `HOB = 2‖χĥ₂‖ + n₁₂₃H₃₃E₃₃/α`, `H12AB`, `H12B`, `Π₃^true`, the forcing
   total `≤ 5.72`.
6. **`N(α)`**: define `Nneed (al : ℝ) : ℝ := c₀ + c₁·al + c₂·al²` with `c₀, c₁, c₂` explicit expressions in the
   ingredient fields (the parts list of `e0_lemma_consts.py` §6 plus the two A-1 pieces of `e0_A2_budget_v4c.py`; the
   third-order loop piece is the `al²` term, so `N` is quadratic, not affine as E0L:75 says). Prove `0 ≤ c₁`, `0 ≤ c₂`,
   hence `Nneed` nondecreasing on `al ≥ 0`; then `(Nneed al − M_α)·al ≤ (Nneed α_E − M_α)·α_E` for `0 ≤ al ≤ α_E` given
   `M_α ≤ Nneed α_E` (two cases on the sign of `Nneed al − M_α`). `E02Arith`'s first conjunct becomes
   `Π₃^true + (Nneed α_E − M_α)α_E ≤ Π₃` over ingredients; the fields `NEEDE`, `FNEED`, `PI3T` leave `E02C`.
7. `(A + W₁ + B)² ≤ qblSup·Λ` (§7).

**Preview** (`tools/mod_replay_mini.py`, exact rationals, E0 composites only) [cert]:

| composite | room with `N3P` (lemma `G₃₃`) | room with `N3Pi` (intersected `G₃₃`) |
|---|---|---|
| `LOOPC` | 7.7e-11 | 1.2e-3 |
| `HOB` | 1.7e-16 | 2.5e-4 |
| `H12AB` | 1.5e-16 | 1.2e-3 |
| `FNEED` | 7.8e-14 | 9.4e-4 |
| `NEEDE` | 1.9e-12 | 9.2e-4 |
| `PI3T` | 5.1e-17 | 2.2e-4 |

With the ingredient literals equal to the exact certificate doubles, every composite passes, some by one ulp. With
ingredient literals rounded outward by an ulp (as `gen_e02.py` prints them) those would fail: this is review F-2 of
round 1 again. Rule: **composite checks use `N3Pi`**, which is certified by the same script and gives 2e-4 to 1e-3 of
room, and ingredient literals are the exact binary values of the certificate doubles (long decimals), not the shortest
repr.

## 4. What unit M proves

All statements at one time, under `E02Common`-type hypotheses (`Constraints`, `ModEq`, `EIReg`, `E02Tip`, tip
enclosure, `NumSpectral`, `NumMod`, `NumE0T`, `NumE0N`, `NumEIW`/`NumEIT` for `F_n`, `EIBox` with `Bf`, `E0Box`).

```lean
-- M0: the exact system
theorem modSys_of_modEq : ModEq S D α a b β w → Constraints S D w → … →
    ∀ j, x ⬝ᵥ (Gmat S D + Emat S D α w) j = Rvec S D α w j
theorem modSys_solve : … → x = Hmat S D *ᵥ (Rvec … − (Emat …)ᵀ *ᵥ x)

-- M2: the modulation lemma, two strip forms
theorem modBounds : … → ModBounds eiC α a b β (normsOf S w) P                         -- EIS, U-3 state form
theorem modBoundsR2 : … → ValidityBox S α w →                                        -- closure.py:22, mod_sups.py:5
    |β| ≤ (CE.BETA0 + CE.BETA0_dlead + CE.BETA1 * |α|) * N.A + CE.QB * Qs N + CE.BETAF * Fn CE |α| + CM.STRIP_BETA_R2 ∧
    √(a^2 + b^2) ≤ (CE.CAB0 + CE.CAB0_dlead + CE.MAB * |α|) * N.A + CE.QAB * Qs N + CE.PHIAB * Fn CE |α| + CM.STRIP_AB_R2
theorem modFine : … →                                                                 -- E0L (v), E2 R_ABx
    |β − betaLead| ≤ (CE.BETA0_dlead + CE.BETA1 * |α|) * N.A + CE.QB * Qs N + BTs CE |α| P + CE.BETAF * Fn CE |α| ∧
    √((a − y₁)^2 + (b − y₂)^2) ≤ (C.DAB + CE.CAB0_dlead + CE.MAB * |α|) * N.A + CE.QAB * Qs N + ABs CE |α| P + CE.PHIAB * Fn CE |α|
-- M3
theorem E0_mod : E0_mod_statement   (hair form)        theorem E2_mod : E2_mod_statement   (hair form)
-- M5
theorem beta_closure : … → |β| ≤ (β₀ + β₁|α|)√Λ + β_F F_n(|α|) + QBL·Λ + STRIP_BETA_R2          -- for Cells.alpha_ode
```

`betaLead = β₃ + β₁₂ = H₃₃⟨w̃,u₃⟩ + H₃₁⟨Lw̃,f₁⟩ + H₃₂⟨Lw̃,f₂⟩`; `(y₁, y₂)` is the 2×2 lead of `q2lead`.

**`E0_mod`** (E0L (i)–(v)), from `modFine` and the exact decomposition
`β = β₃ + β₁₂ + β_Lin + β_Q + β_F + β_S + β_E`:
- (i) `⟨g₀,w̃⟩ = ⟨Πg₀,w̃⟩`: `proj123`;
- (ii) rank-one symmetrisation `|⟨w,u⟩⟨w,v⟩| ≤ ½(‖u‖‖v‖ + |⟨u,v⟩|)‖w‖²` (a 15-line lemma) with `u3res`;
- (iii) forcing by Cauchy–Schwarz (the oblique-projection identity is not used);
- (iv) `Qfull` field + the `Nneed` parts, each a Cauchy–Schwarz line;
- (v) `𝓗₃…𝓗₇`: `|A₁(u) − A₁(u₀)|`, `|B₁(u) − B₁(u₀)|` pointwise from `NumE0T.drift` (`CA*`, `CB*`), `RA2`/`RB2`, `GABN`.

**`E2_mod`**: `q2lead` for the lead; everything else Cauchy–Schwarz against `D_ρw̃` with `drho` (proved), `nf12`,
`g0norm`, `nh2r`, `modFine`.

**`NlPair`** (the stage-1 interface, stage-2 theorem): for `i ∈ {a, b, β}`,
`|Σ_j H_{ij}⟨χN(w),f_j⟩ − (α-linear part)| ≤ form_i(A, W₁, B) + strip_i(S)`, with the `α`-linear part bounded by
`m_i|α|A`, in exactly the grouping of `ibp_final.forms_of`.

## 5. Units, files, estimates

New directory `CWFlow/Hairclip/Mod/` (statements `ModS/`). Light imports only.

| unit | files | content | lines [est] | agent-h [est] |
|---|---|---|---|---|
| **G0** | `tools/mod_replay.py` | exact-rational replay of M0–M5 with the proposed literals; every composite against its coded literal; kill check | 600 py | 4–6 |
| **M-S1** | `ModS/Const`, `ModS/Defs`, `ModS/NumMod`, `ModS/Arith`, `ModS/Statement`, `ModS/Sanity` | `ModC` (generated), `Gmat/Emat/Rvec/Hmat`, `NumMod` groups G-a…G-f, G-h, `ModArith`, the statements of §4, `NlPair` as a `def … : Prop`; zero-state sanity | 1,300–1,800 (600 generated) | 5–8 |
| **RM1** | – | Fable statement review of M-S1 + G0 verdict | – | 3–4 |
| **M0** | `Mod/Sys` | the exact system from `ModEq`; integrability of the pieces | 300–500 | 2–4 |
| **M1a** | `Mod/Gram`, `Mod/Lead` | `H` from G-a (block inverse), lead and forcing bounds | 500–800 | 4–7 |
| **M1b** | `Mod/EMat`, `Mod/Strip` | `E` entries; strip commutator in both forms (U-3 and R-2) | 500–800 | 4–7 |
| **M2** | `Mod/Neumann`, `Mod/Bounds` | generic 3×3 Neumann lemma; `modBounds`, `modBoundsR2`, `modFine` from `NlPair` | 500–800 | 4–7 |
| **M3** | `Mod/E0`, `Mod/E2`, `Mod/RankOne` | `E0_mod`, `E2_mod` | 900–1,500 | 6–12 |
| **M4** | `Mod/Arith` | `ModArith` at the literals; `Nneed` monotone; copositivity of `QB`, `QAB` | 250–450 | 2–4 |
| **M5** | `Mod/Closure` | `qbl` lemma (§7), `beta_closure`, the bridge to `AMod` (§9) | 200–350 | 2–3 |
| **M-S2** | `ModS/NlDefs`, `ModS/NumNl` | G-g: definitions by derivatives, fields; decision on an export stage | 500–900 | 5–8 (Fable for the design part) |
| **M6** | `Mod/Nl*` | `NlPair`: divergence identities (`ring`, generated as `SAD1/DivAlg`), Taylor, simplex forms, strip | 2,500–4,500 (+1–2k generated) | 15–30 |
| **RM2** | – | Fable final review | – | 3–4 |

Stage 1 (G0 … M5): 4.5–7k lines, 33–58 agent-h. Stage 2 (M-S2, M6): 3–5.4k lines plus generated, 20–38 agent-h.
Total 7.5–12.4k lines, 53–96 agent-h plus about 7 h of review. Parallel after RM1: {M0, M1a, M1b} then {M2, M3, M4,
M5}; M-S2 can start with M0. Compile cost is small (light closure).

## 6. D-2: the closure-form `β` bound

`EIS.ModBounds` carries `SF_beta_3·sup|v″|` and gives the `closure.py` form only if `sup|w‴| ≤ 7.2·10⁻³`, which no
box member states. So unit M must export **`modBoundsR2`** (§4): the same chain with the strip commutator pairing
integrated by parts once (`r2_strip_ibp.py`): `κ′_{j,3} = 0`, new `κ′_{j,2}`; then the U-3 linearisation with
`S₀, S₁, S₂ ≤ 0.02` and the Neumann feedback, giving `STRIP_BETA_R2 = 7.7866e-11`, `STRIP_AB_R2 = 4.2271e-10` [read].
Hypothesis: `ValidityBox` only (in `B1cBox.valid`). Cost: one extra lemma in `Mod/Strip` (the integration by parts
needs `f_j ∈ C¹` on the strip: true for `f₁, f₂`; for `f₃` it needs the regularity field R_WP19 lists, `f₃ ∈ C³`), and
the second assembly in `Mod/Bounds`. Both forms come from one strip-sup lemma; about 150 extra lines.

**D-3 (literals).** `Cells/Table.lean` has `beta0dlead` and `qb` below the `eiC` literals by 3e-17 and 5e-17
relative. `ModArith` proves each composite against the **smaller** of the two literals (both are above the
certificate double); the other follows by monotonicity. If G0 shows that a composite cannot reach the smaller literal,
regenerate `Table.lean` from `eiC` (needs `gen_cells` + `tableCheck`; ask Micah). Do not keep two literals for one
constant in the long run.

## 7. `(A + W₁ + B)² ≤ qblSup·Λ`: feasible, 40 lines

`qblSup = 102637.0987731658` cannot be padded. The true sup is `102631.870` [est, R_WP22], room 5.1e-5.

Route (no optimisation over an angle, no square root in the final check) [cert, `tools/qbl_route.py`]:
1. `W₁² ≤ A(B + c₁A)` (WP-21d `interp`, level 0).
2. AM–GM with a fixed rational `λ > 0`: `W₁ ≤ ½(λA + (B + c₁A)/λ)`.
3. So `A + W₁ + B ≤ pA + rB`, `p = 1 + λ/2 + c₁/(2λ)`, `r = 1 + 1/(2λ)`.
4. Cauchy–Schwarz: `(pA + rB)² ≤ (p² + r²/ε)(A² + εB²) ≤ (p² + r²/ε)Λ` (`energyE_le_Lam`, `ε = 10⁻⁵`).
5. `norm_num`: `p² + r²/ε ≤ qblSup` at **`λ = 58`**: `K(58) = 102631.869792`, room **5.095e-5** (all of the true room;
   `λ = 57` and `59` also pass, room 4.3e-5; `λ = 60` passes with 2.1e-5). Checked with `c₁ = 0.5804000000000001`
   (the `eiC` literal) and with `0.5805`.

The route loses nothing because `q = A + (A(B + c₁A))^{1/2} + B` is concave and 1-homogeneous: its sup over the
ellipse is the minimum over tangent linear majorants [hand].

## 8. X-1: one `λ̃`

Recommendation: **`D.lamt` is the exact double** `−0.256153222457746299056680072681047022342681884765625`
(`= Cells.lamtRes`). Reason: `f₃`, `u₃`, `ε₁`, `X` and the forcing residuals were computed with the double
(`step3/gen_hs3.py:19`); it is the only value for which `u3res` is certified without an extra term.
- `E02C.LAMTabs` gets the 52-digit literal; `NumSpectral.lamt` is unchanged in form.
- Add `theorem lamtAbs_eq : -(e02C.LAMTabs) = (AEq.lamtRes : ℝ)` in the WP-28 bridge (`norm_num`).
- `numerics_table`: compare `dir=exact` rows as rationals.
- The verifier's `LAMT = −0.2561532` stays a derived bound (`lamtRes_le`), never a value of `D.lamt`.

## 9. Does `𝔅` need `c_j = 0`? Yes

Uses of the constraints in the modulation bound [read MOD_LEMMA, E0_AUDIT]: the projection in `R^lin` (`j = 1, 2`);
`⟨w̃,f₃⟩ = 0` in `R^lin_3`; `E_{1j}` (the dropped term is exactly `a·c_j`). Without them a bound still exists, but it
is a different lemma with different constants. So:
- take `𝔅 := 𝔅_mod ∩ {P : c₁(P) = c₂(P) = c₃(P) = 0} ∩ {t ∈ I, λ > 0}`. It is closed on slabs (`cMod` is continuous
  on `OMod`, `cMod_smooth`), the solution stays in it (`modulation_b`: `c_j ≡ 0`), and `ContSet` is generic in `𝔅`
  (R_WP19 §6), so nothing proved in WP-19 changes. The text's `𝔅` gains one clause (`bootstrap_v44.tex:44`).
- `ContSet.modBound` then follows from **`modBoundsR2`**, not from `ModBounds`: on `𝔅` the right side is bounded
  (`A, W₁ ≤ 10⁻³`, `B ≤ (Λ̄/ε)^{1/2}`, `|α| ≤ 5·10⁻⁴`, constants), whereas `ModBounds` contains `sup|w‴|`, which `𝔅_mod`
  does not control. This is a second reason for §6.
- Bridge lemma (M5): at `P ∈ OMod`, the triple `AMod(P)` satisfies `ModEq` for the state `(α, w(P))`. It is the
  chain rule `Σ_i x_i m_{ij} + r_j = ⟨χ·wRHS1(x), f_j⟩`, an identity affine in `x`, valid whether or not `c_j = 0`.
  It needs the `w`-equation at fixed `P` (U-1, `w_eq`). `ContSet.sub` (`det m ≠ 0` on `𝔅`) follows from the Neumann
  step: `m = −(G + E)` up to the row scaling, `‖HEᵀ‖_d ≤ ν < 1`.

## 10. Risks

- **R-1 (ulp-level closure of composites).** The certificate chain rounds some composites with float glue; the preview
  shows one-ulp rooms. Mitigations: `N3Pi`; exact-double ingredient literals; Lean's own rational `d`, `τ` in the
  Neumann step. G0 decides before any proof. If a coded `EIC` constant (`QB`, `MAB`, …) cannot be reached, the options
  are a small addendum certificate or a literal change with `tableCheck` rerun; both need Micah.
- **R-2 (`NlPair`, stage 2).** Largest unit; needs the quasilinear structure `F = c₄u⁗ + c₃u‴ + G` in Lean and three
  integrations by parts with exact cancellation of the `w″³` term (MOD_IBP). Estimate uncertain by a factor 2.
  Stage 1 does not depend on it.
- **R-3 (copositivity).** `QB`, `QAB` are simplex maxima; the Lean inequality may need a case split or an explicit SOS
  certificate (generated). Small, but check in G0 that the simplex maximum is not attained with zero room.
- **R-4 (signs).** `Qfull` depends on the relative sign of `g_B` and `f₂` (`cos θ`, and `b_graph = −b_frame`).
  `q2lead` was checked line by line in round 1; `Qfull` must get the same check against `bloop_forms.py:1–6` in RM1,
  with a float eigenvalue evaluation in the Lean convention (expected `[−5.74, 1.34]`).
- **R-5 (regularity of `f₃`).** The R-2 strip lemma and MOD_IBP need `f₃ ∈ C³` (R_WP19 (f)); today `SlowData6` gives
  continuity only. Add the field with M-S1.
- **R-6 (hypothesis boxes).** MOD_IBP was certified at `|α| ≤ 5·10⁻⁴`, jet box 0.02 on the core, `A, W₁ ≤ 10⁻³`. The
  E0 lemma uses it at `|α| ≤ 2.5·10⁻⁴`. `NumMod` fields must carry the certificate's own boxes; M-S1 lists them next
  to each field.
- **R-7 (unpinned inputs).** `bloop.json`, `gram7_g3.json`, `pair_f3.json`, `lem_integrals.json`, `final_5e-4.json`,
  `r2_strip_ibp.json`, `mod_forms.json` are [read] inputs of the E0 lemma and not pinned in manifest_v38. A pin stage
  is owed before anything is called closed.

## 11. Order of work

1. Apply review F-1, F-2, F-3 in `E02S` (small); start the nl/comm proof round (independent of unit M).
2. G0 (`mod_replay.py`) and M-S1 in parallel; then RM1.
3. Stage 1 proofs; switch `E0_mod`, `E2_mod`, `ModBounds` consumers to the theorems-from-`NlPair`.
4. M-S2 (Fable design of G-g, export decision → Micah), then M6, then RM2.
