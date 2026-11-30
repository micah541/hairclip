# DESIGN_D1: a Lean route for (D1) = `SA_level_statement` at levels 0, 1 (WP-23a), with notes for level 2 (WP-23b)

26 Nov 2026. Design lead: Fable. Read-only task; this directory (`lean_wp/WP23a_DESIGN/`) is the only place written.
No Lean was compiled. Nothing here says step 3 is closed, in Lean or on paper.

Labels: [meas] = measured today by `tools/count_d1.py` (read-only import of the chain, 74 MB, `logs/count_d1.json`);
[read] = read in the cited file; [est] = estimate; [design] = a choice made here.

Paths: `SA:` = `lemmaU/bulk/fix27_texts_v44/lemmaS_A_v44.tex`; `C/` = `lemmaU/bulk/fix13_v37chain/t2_A/`;
`H/` = `/mnt/c/Users/micahw/agents/lean/CWFlow/CWFlow/Hairclip/`.

---------------------------------------------------------------------------------------------------------------

## 0. Summary of the route

1. **(D1) is proved level by level** against a new per-level `Prop` `SA_level_at K j` (new file; the RC1-reviewed
   `SA/Statement.lean` stays byte-identical, and `SA_level_statement K ↔ ∀ j, SA_level_at K j` is a one-line lemma).
   23a proves `SA_level_at SAlit 0` and `SA_level_at SAlit 1`; 23b proves level 2.
2. **The target constants have 1e-9 of room** (RC1 S-3) and the leaf has 9.3e-8 (`C1₂`). So the Lean proof cannot
   choose its own inequalities: it has to **replay the chain's tree node by node** (same Young parameters, same
   splits, same sup-of-sum tables), with every intermediate a rational literal rounded outward at ≤ 1e-13.
   The tree is first built in Python (`d1_replay.py`, exact rationals + arb), which is also the kill check: if the
   Lean-shaped tree does not land below the `SAlit` fields, no Lean is written.
3. **Num hypotheses are sups of explicit Lean functions**, one field per (table, index), certified by a new export
   stage that reuses the chain's cell machinery. No cell-indexed data enters Lean at levels 0, 1 (§2.3).
   About **110–125 new fields** for levels 0, 1 [est], in six families.
4. **Sympy supplies one polynomial identity per level** (signed divergence form + explicit flux), transferred by
   `ring` on jet variables, split by `A_i` (three identities per level, ≤ ~60 monomials a side each [est]).
5. **F-1 is resolved by a lemma from (P1)**, not by a statement amendment (§3). The same lemma is needed inside
   the proof of (D1) anyway (differentiation under the integral), and it also discharges F-2.
6. Size: **7–11k hand-written Lean lines + ~2k generated, 30–50 agent-h** including the replay script and two
   reviews [est]. The plan row 23a said 3–6k / 15–30 h; the difference is the conversion lemma with chart and
   sliver, the regularity package, and the replay tooling, which the plan row did not count.

---------------------------------------------------------------------------------------------------------------

## 1. What (D1) consists of, measured

Census of the chain objects [meas] (`logs/count_d1.json`):

| | level 0 | level 1 | level 2 (23b) |
|---|---|---|---|
| pairs `(a,b)` in the divergence form | 4 | 6 | 8 |
| monomials `(m,i,r)` | 26 | 34 | 63 |
| `A_i^{(r)}` used by the base form | `A0: r≤2`, `A1: r≤1`, `A2: r≤1` | all `r ≤ 2` | all `r ≤ 3` |
| jets `z_k, k ≥ 2` inside those | `z₂` (in `A0″`, `A1′`) | `z₂, z₃` | `z₂, z₃, z₄, z₂²` |
| core classification (`classify_x`) | `P(0,2)`, `P(1,2)` | `P(1,2)×2`, `P(2,2)×2`, `P(1,3)`, `P(2,3)`, `L4(r=2)` | pairs, `L4(2)`, `L4(3)×2`, `S33×2` |
| `m = 3` (jumping weight) | pair `(0,1)` only | pair `(1,2)` only | pair `(2,3)` only |
| ramp, route J: jet-free tables | `(0,0)`: 21 comps; top `(1,1)`: 4 | `(0,1)`: 3; `(1,1)`: 23; top `(2,2)`: 4 | 12 + 23 + 41; top by IBP |
| ramp classes | pair `(0,2)` (4 terms), pair `(0,1)` (1, the `m=3` one) | pair `(1,2)` (9), pair `(1,3)` (2) | pairs, `(2,2,2)`, `(2,2,3)` |
| ramp basis functions `D[m,q]` used | `(1,0),(1,1),(2,0),(2,1),(3,0)` | same five | + `(3,1)`, IBP: `(1,2),(2,2)` |

Consequences for the design [read + meas]:
- **Level 0 has no cubic class at all** (no `L⁴`, no S33, no Φ). It needs: transport, the divergence identity,
  pairs + Young, the interpolation Lemma L(ii), ramp pairs, conversion, outer T1–T2, forcing, time integration.
- **Level 1 adds** exactly: one `L⁴` class (`r = 2`) with the partition-of-unity localisation and its ramp foot
  (`footw₁`, `SA:256`), two Young-against-dissipation pairs, the ramp class `(1,3)` (Young or data), the outer
  class `(1,3)` by T3 and the outer foot. **No Φ and no `(2,2,2)`/`(2,2,3)` class at levels 0, 1** (`W33 = 0`,
  `C/out/weights_t2.json` `ramp.0/1.W33` [read]). `SAProof/Phi.lean` is not consumed before 23b.
- Lemma P is case (iii) at levels 0, 1 on both ramps: **no integration by parts touches a jumping weight**, so no
  point term appears; `Ξ‴` only occurs as an a.e.-defined coefficient.

---------------------------------------------------------------------------------------------------------------

## 2. Sub-lemmas, with statement sketches

New directory `H/SAProof/D1/` (light imports only). Names are proposals. `Ξ(s) = ω η_A²`, `Θ = ε Ξ`,
`z_k(τ,s) = sDer k (B.vA τ) s`, `n = j + 2`.

### 2.1 Regularity package (unit U1; resolves F-1, F-2; §3)

```lean
/-- Jets of the ray-chart slope on the closed rectangle. From `SAHyp.smooth`, `alpha_smooth`. -/
structure Jets (B : BSData) (τ' : ℝ) where
  ζ  : ℕ → ℝ × ℝ → ℝ                      -- ζ k (τ,s) = ∂_s^k vA
  ζτ : ℕ → ℝ × ℝ → ℝ                      -- ∂_τ ∂_s^k vA
  cont  : ∀ k, ContinuousOn (ζ k)  (Icc B.τ₁ τ' ×ˢ Icc (log 14) (log 700))
  contτ : ∀ k, ContinuousOn (ζτ k) (Icc B.τ₁ τ' ×ˢ Icc (log 14) (log 700))
  eq    : ∀ k, ∀ τ ∈ Icc B.τ₁ τ', ∀ s ∈ Ioo (log 14) (log 700), sDer k (B.vA τ) s = ζ k (τ, s)
  ds    : ∀ k, ∀ τ ∈ Icc B.τ₁ τ', ∀ s ∈ Ioo (log 14) (log 700), HasDerivAt (fun s' => ζ k (τ, s')) (ζ (k+1) (τ, s)) s
  dτ    : ∀ k, ∀ τ ∈ Ioo B.τ₁ τ', ∀ s ∈ Ioo (log 14) (log 700), HasDerivAt (fun τ' => ζ k (τ', s)) (ζτ k (τ, s)) τ
theorem exists_jets (h : SAHyp S D B τ' N2) : Nonempty (Jets B τ')
theorem EA_continuousOn (h : SAHyp ..) (j) : ContinuousOn (EA B j) (Icc B.τ₁ τ')          -- F-1 (i)
theorem EA_datum_split (h : SAHyp ..) (j) :
    EA B j B.τ₁ ≤ shellE (B.vA B.τ₁) j 14 60 + shellE (B.vA B.τ₁) j 60 700                 -- F-1 (ii)
theorem EA_hasDerivAt (h : SAHyp ..) (J : Jets B τ') (j) : ∀ τ ∈ Ioo B.τ₁ τ',
    HasDerivAt (EA B j) (∫ s in log 14..log 700, 2 * Xi s * J.ζ j (τ,s) * J.ζτ j (τ,s)) τ
theorem core_reg (h : SAHyp ..) : ...                                                      -- F-2 (ContDiffOn 2, ∫ωz² ≤ E^A)
```
`ζ k := iteratedFDerivWithin` of `(τ,s) ↦ B.f τ (exp s) − Uprof (B.alpha τ) (exp s)` on the rectangle, applied to
`e₂^k`; continuity from `ContDiffOn.continuousOn_iteratedFDerivWithin` + `uniqueDiffOn_Icc.prod`. `eq` holds only
for interior `s` (junk values, design D-13 of 23-S); integrals are transferred by `integral_congr_ae`.
`EA_hasDerivAt`: `hasDerivAt_integral_of_dominated_loc_of_deriv_le` with the sup over the compact rectangle as
dominating constant. Reuse: `H/EnergyV0.lean`, `H/LemmaO/Partials.lean`, `H/LemmaO/CutoffEnergy.lean` already do this
pattern [read: grep]. `ζτ k = ∂_s^k (∂_τ vA)` needs symmetry of mixed partials once at level 1, twice at level 2.

### 2.2 The equation for `u = vA` (unit U2)

```lean
/-- (A:eq:u) at an interior point: u_τ + c u_s = −ε(∂_s²−5∂_s+6)𝒢 + R, 𝒢 = A2 z₂ + A1 z₁ + A0 z₀. -/
theorem u_equation (h : SAHyp ..) (J : Jets B τ') : ∀ τ ∈ Ioo B.τ₁ τ', ∀ s ∈ Ioo (log 14) (log 700),
    J.ζτ 0 (τ,s) = -(cOf (B.a τ) (B.b τ) cθ s * J.ζ 1 (τ,s)) - exp (-(4*s)) * LG (calG B τ) s + Rforc B τ s
```
Algebra: `G(V) − G(U) = A2 u_ss + A1 u_s + A0 u` with `A2 = 𝔞(V)`, `A1 = −𝔞(V) + 𝔟(V)(V_s + U_s)`,
`A0 = Δ𝔞·(U_ss − U_s) + Δ𝔟·U_s²` (`SA:92`; `ring` after unfolding the difference quotients as below), and
`R = −U_τ − cU_s − εL G(U)` (`SA:282`; sympy record `C/../r3/r3_symcheck.py`). `SlopeEqAt` supplies the rest.

### 2.3 Coefficient jets and their boxes (unit U3) — proved in Lean from 32 sup fields

```lean
def aD (k : Fin 4) (p : ℝ) : ℝ   -- explicit rational functions 𝔞^{(k)}, k ≤ 3;  bD likewise
theorem iteratedDeriv_coefA (k) : iteratedDeriv k LemmaO.coefA = aD k
/-- Δ𝔞(s) = ∫₀¹ 𝔞′(U + θu) dθ (difference quotient; smooth through u = 0). -/
def dqA (U u : ℝ) : ℝ := ∫ θ in (0:ℝ)..1, aD 1 (U + θ * u)
/-- A_i^{(r)} = Ab-part + Σ_X coefficient · z_X, with certified bounds under a box. -/
theorem A_jet_decomp (box : BoxLit) (i r) : ... |Afree i r| ≤ AbLit box i r ∧ ∀ X, |Acoef i r X| ≤ AtLit box i r X
```
- Orders needed at levels 0, 1: `(i,r)`, `r ≤ 2`, plus `(1,2)`, `(2,2)`, `(0,2)` on the ramp in route J; 9 objects,
  at most 13 symbolic terms each [meas: `At_sym_terms`]. Faà di Bruno to order 2 is written out by hand
  (`(𝔞∘V)″ = 𝔞″V_s² + 𝔞′V_ss`); no general Bell-polynomial library. Level 2 needs order 3 (5 with the IBP route).
- `V_k = p^k U + z_k` for `k ≥ 2`, `|V_s| ≤ M₁`, `|U^{(k)}| ≤ p^k U_max` (`SA:94`; `weights_exact.build_At_sym` [read]).
- `A0^{(r)}`: differentiate under `∫₀¹ dθ` (two applications at `r ≤ 2`); the chain bounds it by `faa(FA[1:], q)`
  with the same box, valid because `U + θu` stays in the box (convexity). **Risk R-3** (§5).
- `AbLit`, `AtLit` are *derived* literals: Lean proves `formula(FaLit, M₁, p, U_max) ≤ literal` by `norm_num`.
  The only certified inputs are the 32 sups `Fa_k, Fb_k` (family F1 below).

### 2.4 Divergence form (unit U4) — sympy identity + `ring`

See §2.9 for the exact identity. Lean statements (per level `j`, per `i ∈ {0,1,2}`):

```lean
/-- pure algebra on jet values; generated; proof `by ring` -/
theorem divAlg_j_i (ε Ξ0 Ξ1 Ξ2 Ξ3 a0 … a_{j+2} z0 … z_{j+4} : ℝ) :
    Tjet_j_i … = (∑ pairs, Cjet_j_i a b … * z_a * z_b) + DFlux_j_i …
/-- analytic wrapper -/
theorem divForm_j {Ξ : Fin 4 → ℝ → ℝ} {A : Fin 3 → ℕ → ℝ → ℝ} {z : ℕ → ℝ → ℝ} {a b : ℝ} (Bk : Finset ℝ)
    (hΞ : jets of Ξ off Bk, Ξ0 Ξ1 Ξ2 continuous on [a,b], vanishing at a and b) (hA : …) (hz : …) :
    ∫ s in a..b, -2 * Ξ 0 s * z j s * dsPow j (fun s => exp (-(4*s)) * LG (calG A z) s) s
      = ∑ pairs, ∫ s in a..b, Cfun_j a b s * z a s * z b s
```
Break set `Bk = {ln 14, ln 28, ln 350, ln 700}`; FTC via the existing `K6.integral_eq_sub_off_finite` /
`K6.integral_eq_of_flux` [read]. The flux contains only `Ξ0, Ξ1, Ξ2` (continuous; all vanish at both ends, so the
junk values of `z_k` at `ln 14`, `ln 700` do not matter: use the limit form of FTC, flux → 0 because the jets are
bounded on the closed rectangle). `Ξ3` occurs only inside `C_{j,j+1}` (monomial `(3,2,0)`), never differentiated.

### 2.5 Base terms (units U5, U6)

```lean
/-- Step 1 (`SA:206`): transport, damping, inflow. -/
theorem transport_j : -2∫ Ξ z_j ∂_s^j(c u_s) ≤ -(cmin - (|1-2j|+1)·b̄/14)·E_j + c̄·∫_{ramp} ω (η_in²)′ z_j²
/-- Step 2 pointwise part: pairs, Young with δ = a_min/10, AM–GM. Generic in a `RegBox` record. -/
theorem base_pointwise_j (R : RegLit) : ∀ s ∈ region, base integrand
    ≤ -(2·𝔞 - used_R)·Θ z_n² + ∑_{k ≤ j+1} YC_R k · Θ z_k²  (+ L4 integrand at level 1)
/-- Lemma L(ii) with a C^{1,1} majorant (generic form exists: `SAProof.lemmaL_interp`). Instantiate. -/
theorem interp_inst_j : ∫ Θ Ỹ z_{j+1}² ≤ ∫ B_c 𝔞 Θ z_n² + ∫ Θ [Ỹ²/(4B_c a)+Ỹκ²/2+κ|Ỹ′|+|Ỹ″|/2] z_j² + ramp/O remainders
/-- Lemma L(iii), level 1 only: X² = ∫Θχ z₂⁴, X ≤ M₁(3‖√χ z₃‖ + ‖(κ√χ+q) z₂‖) + foot, on pieces P1, P2. -/
theorem l4_localised (χ : partition) : …
/-- Rate: on [28,700] the base rate is ≤ 28⁻⁴ Σ_k Ĝcore_{jk} ∫ ω η_A² z_k². -/
theorem base_rate_j : …   -- uses zone domination, see below
```
- **Core region: exact replay.** `Ĝ^core_{jj}`, `used`, `B_c`, `Y_c`, retained `≥ r_j a_c` are derived literals
  (rational arithmetic on the F1 literals; one irrational, `1/ln 2` in `etap` of the level-1 foot — R-5).
- **Other regions: Lean is free.** Only `sup_reg ε Ĝ^reg_{jk} ≤ ε(28) Ĝ^core_{jk}` is needed, and the chain has
  room ×3.7 (`[40,50]`) to ×2·10⁴ (`O`) [read: `SA:221`, `weights_t2.json` `transition*.worst.ratio`]. [design]
  Use closed-form bounds there: plateaus at their left end (`ε` decreasing; `norm_num`), transitions with
  `|S′| ≤ 15/8`, `|S″| ≤ 6` and a single `B_c` per zone (the minimum over the chain's cells). **Target: zero zone
  fields.** `d1_replay.py` evaluates this crude route first; if a zone fails, that zone gets a sup field
  (family F3, fallback only).
- The ramp `[14,28]` is not dominated; its share `Ĝ^ramp_{jk} Θ z_k²` goes into `𝔰_j` (table `q_k`, §2.6).

### 2.6 Inner ramp (units U7, U8)

```lean
/-- cutoff calculus: Ξ^{(m)} = (-1)^m Ξ + ω·rem_m, and (∂_s − 1)^q rem_m = Dfun m q (polynomial in t, 1/ln 2). -/
theorem rem_jets : …
/-- per-class pointwise bound on the ramp: |cutoff coefficient of class c| ≤ ε ω · prof_c(t). -/
theorem ramp_class_bound_j (c : RampClass j) : …
/-- Lemma A:lem:conv with chart and sliver, pointwise in τ. -/
theorem conv_ramp (k : Fin 4) (F : ℝ → ℝ) (tab : StirTab k) (htab : ∀ y ∈ Icc 14 28, ∀ m, F y * y^(2*m-1) / wW (y+yShift) ≤ tab m)
    (hc : RampChart D B τ) (hd : DProfFacts D) (η : ℝ) (hη : 0 < η) :
    ∫ s in log 14..log 28, F (exp s) * sDer k (B.vA τ) s ^ 2
      ≤ (1+η) * convW k tab (fun m => VSq (B.w D τ) m) + (1+η⁻¹) * convD k tab
```
- `convW` is the chain's `cvw`: `(1+ρ_meas)·(√C_k + Σ_i β_{ki}√C_i)²`, `C_k = (√b_k + Σ_i C(k,i) G_i √b_{k−i})²`
  (`assembly_rep.py:150–153`, `assembly_arb.convk` [read]); `convD` is `cvd`. Ingredients: Stirling
  `z_k = Σ_m S(k,m) y^m ∂_y^m` (k ≤ 3; four explicit identities), change of variables `y = Y(σ)` with the
  weight transfer of `RampChart`, `ChartIdAt`, Minkowski, the sliver factors `G_i = sup|D^i(1/ζ) − δ_{i0}|`
  on `[14, 16.25 − X₀]` (4 fields, F5), and `V₃` through `SAHyp.interp`.
- **This is the largest single proof** (≈ 600–900 lines [est]) and the place where `VSq` (which is
  `‖(ζw′)^{(m)}‖_W` on `[10.25, 60]` [read: `DefsEnergy.lean:142`]) meets (A)'s variable. Fidelity check FC-4.
- Routes at levels 0, 1 [read: `ramp_rep.py` `level_terms`, `SA:236–250`]: pairs `(a,b)`, `b ≤ j`: direct;
  `(a, j+1)`, `a < j`: one IBP (continuous coefficient; generic lemma, flux vanishes at both ramp ends because
  `rem_m` and its first derivative do for `m ≤ 2`); `(j, j+1)`, `m ≤ 2`: `−½c′z_j²`; `(j,j+1)`, `m = 3`:
  space–time Cauchy–Schwarz, no IBP; top pair: route J. The replay must **assert the m-pattern** that makes
  these IBPs legal (`SA:150` "Recommended: add the assertion"; not asserted by `ramp_rep.py`).
- Young users (class `(0,2)` at level 0, `(1,3)` at level 1) draw on the ramp slack; `Σδ ≤ slack` is a derived
  literal check.

### 2.7 Outer annulus and forcing (units U9, U10)

```lean
theorem outer_j (hO : SAHyp.box_out) (hN : SAHyp.outer) : outer cutoff + interpolation remainder + foot
    ≤ ohOf SAlit.kap N2 j  (+ reserve·a_o·∫_O Θ z_n², absorbed)
theorem forcing_j : |2∫ Ξ z_j ∂_s^j R| ≤ 2 * √(EA B j τ) * √(SAlit.F2 j)
```
- Outer, levels 0, 1: tools T1, T2 (and T3 for `(1,3)`), interpolation remainder by T2, outer foot at level 1
  (`SA:261–277`; `outer_L2.py`). `κᵒ` are `SAlit` outputs, so the class tables are exact-replay sup fields (F4).
  The AM–GM constants `μ` are the chain's float points (`mu_xy`), any positive value is admissible.
- Forcing (`SA:281–290`): the non-ε part is algebra + `SAHyp.alpha_mod`, `ab` (the R3 identity; sympy record
  `r3_symcheck.py`); the ε-part and `I_int` are closed statements about explicit functions of `(α, y)` (F6).

### 2.8 Time integration and assembly (unit U11)

```lean
def srcJ (j) (τ) : ℝ := (sum of the ramp densities at time τ; explicit integrals of |z_a z_b| against prof·εω)
theorem src_damped_j : ∀ τ ∈ Icc B.τ₁ τ', damped (SAlit.gp j) (srcJ j) B.τ₁ τ ≤ SAlit.Dsrc j
theorem src_window_j : ∀ τa T, Window .. → ∫ τ in τa..τa+T, srcJ j τ ≤ SAlit.Dsrc j + SAlit.Ds j * T
theorem SA_level_at_0 : SA_level_at SAlit 0      theorem SA_level_at_1 : SA_level_at SAlit 1
```
- H-J-W → `J^e_m(γ′)` by `Toolkit2.exp_window_le` [exists]; `J₃` by Cauchy–Schwarz in time on `SAHyp.interp`.
- The chain's `Tr` algebra (`trq`, `trp`; `assembly_rep.py:99–113` [read]) becomes three small generic lemmas:
  quadratic term with `η`, Cauchy–Schwarz product (damped: `√(X_d Y_d)`; window: AM–GM with `l`), sum. `trc`
  (cubic) is not needed before level 2.
- `srcJ` is continuous in `τ` (jets), hence integrable and `≥ 0` by construction. The existential `𝔰` of the
  statement is instantiated with it.
- Every `√` node gets a rational witness `r` with `r² ≥ arg` (`norm_num`); `η`, `l`, `μ` are rational points.

### 2.9 The identity sympy must supply, and its transfer

Jet symbols at one point: `ε` (rule `Dε = −4ε`), `Ξ_0..Ξ_3` (`DΞ_m = Ξ_{m+1}`), `a_{i,r}` = `A_i^{(r)}`
(`Da_{i,r} = a_{i,r+1}`), `z_k` (`Dz_k = z_{k+1}`). With `𝒢 = a_{2,0}z_2 + a_{1,0}z_1 + a_{0,0}z_0`,
`P = ε(D²𝒢 − 5D𝒢 + 6𝒢)`, `T_j = −2 Ξ_0 z_j D^jP`:

> **(Id-j)**  `T_j = Σ_{a ≤ b ≤ j+2} C^{(j)}_{ab} z_a z_b + D Φ_j`  as polynomials in the jet symbols,
> with `C^{(j)}_{ab} = ε Σ co_{ab}(m,i,r) Ξ_m a_{i,r}` (**signed** `co ∈ ℚ`) and `Φ_j` a polynomial in
> `ε, Ξ_0, Ξ_1, Ξ_2, a_{i,r} (r ≤ j+1), z_0..z_{j+3}`.

- The chain stores only `|co|` (`tables_exact.pkl`, 2.8 kB [read]) and proves existence of `Φ_j` by the Euler
  operator (residual 0), not `Φ_j` itself. So a **new tool** `tools/gen_divform.py` is needed: take the signed
  forms from `lemmaS_F1.div_form(j)` (as `a3_signs.py` does [read]), construct `Φ_j` (homotopy operator, or
  replay of the IBPs), check (Id-j) by exact expansion, check `|co|` against `tables_exact.pkl` entry by entry,
  check that `Ξ_3` is absent from `Φ_j` and from every `C_{ab}` except `(j, j+1)`, and emit Lean.
  Memory: run the base chain's sympy with `ulimit -v`; a previous agent's sympy run reached 2 GB (CLAUDE.md,
  Nov 20). Today's import of the same modules used 74 MB because the tables are cached [meas]; `div_form` is not
  cached, so measure first on `j = 0`.
- **Transfer.** (Id-j) is linear in `(A_0, A_1, A_2)`; emit three identities `divAlg_j_i`, each `by ring`.
  Size [est]: level 0 ≤ 30 monomials a side per `i`; level 1 ≤ 60; level 2 ≤ 150. If `ring` is slow at
  level 2, split further by pair with `linear_combination`. No `maxHeartbeats` (plan rule AT).
- **Analytic wrapper.** The generator also emits, monomial by monomial, the `HasDerivAt` term for `Φ_j`
  (`HasDerivAt.mul`/`.const_mul`/`.add` chains) and closes with `convert … using 1; ring`. Same pattern as K6
  ("flux identity via sympy + ring") [read: K6 report in CLAUDE.md].
- The same generator handles the three one-step IBPs of §2.6 and the Lemma L(ii) flux; they are 2–4 monomials.

---------------------------------------------------------------------------------------------------------------

## 3. Num hypotheses versus Lean proofs

### 3.1 Interface shape [design]

- **Sup-of-function fields, not cell tables.** A 1200-cell table in Lean would mean ≥ 20k literals and a `max`
  over cells inside the kernel. Instead each field is `∀ t ∈ Icc 0 1, f t ≤ lit` for an `f` defined in Lean; the
  cells stay in the certificate.
- **The Lean function must be the certified function.** `f` is a sum `Σ c_i |D[m_i,q_i](t)| · weight(t)` whose
  coefficients `c_i` are *Lean's derived literals* (rounded up ≤ 1e-13 from the F1 literals). The chain's
  `ramp_rep.json` certifies the sup for the chain's own arb coefficients, which are smaller by rounding, so it
  does not literally cover Lean's `f`. Therefore:
- **New export stage** `d1_export.py` (new files, e.g. `s1spec/step3nl_v4c_d1export/`; certified arb; imports the
  chain's `Cells`, `tenc`, `sup_tab` unmodified; reads the coefficient lists from the same `d1_tree.json` that
  generates the Lean file). Output `d1_export.json`, one key per field:
  `fab/<box>/<a|b>/<k>`, `ramp/<j>/<table>/<m>`, `outer/<j>/<class>/<part>`, `sliver/G/<i>`, `forc/<name>/<j>`,
  `uprof/<y>`, each `{raw, arb, comps_sha256}`. It also asserts, per key, `chain value ≤ raw ≤ chain value·(1+1e-11)`
  where the chain has the same table (regression = fidelity of the Lean tree). Runtime about that of
  `ramp_rep.py` + `outer_L2.py` (minutes), one process, < 800 MB [est]. **Needs Micah's OK** as a new certified
  stage, to be pinned in a later manifest stage (same status as the V-1 sliver stage).
- Tag format: the WP-13b format with `kind=c`, plus `comps=<sha256>` of the canonical coefficient list, so that
  `numerics_table.py --strict` can check literal ≥ raw and that the Lean list is the certified list.
- Lean side: one structure per family, fields generated:

```lean
structure NumFab : Prop where                       -- F1
  a_core_0 : ∀ p : ℝ, |p| ≤ 11/100 → |aD 0 p| ≤ FaLit.core 0   …
def RampTabLe (comps : List (ℝ × ℕ × ℕ)) (extra : ℝ → ℝ) (m : ℕ) (c : ℝ) : Prop :=
  ∀ t ∈ Icc (0:ℝ) 1, (profR comps t * epsOmR t + extra t) * yR t ^ (2*m - 1 : ℤ) / wW (yR t + yShift) ≤ c
structure NumRamp0 : Prop where                     -- F2, level 0
  q0_0 : RampTabLe comps_q_0_0 extra_q_0_0 0 lit_q_0_0   …
structure NumD1 : Prop where  fab : NumFab; ramp0 : NumRamp0; ramp1 : NumRamp1; outer0 … ; forc … ; sliver …
```
- Alternative considered and rejected as default: **no new stage**, Lean coefficients as *exact* formulas of the
  chain's exact dyadic `Fa.upper()` values, so that `ramp_rep.json` covers Lean's `f` verbatim. It needs the
  `Fa` values exported anyway (they are in no JSON [read]), 60-digit numerals throughout, and `norm_num` on
  200-bit dyadics through the whole tree. Keep as fallback if a new stage is refused.

### 3.2 Families and counts (levels 0, 1) [est unless marked]

| family | content | fields | certificate today | Lean proves from it |
|---|---|---|---|---|
| F1 `NumFab` | `sup_{|p|≤M₀}|𝔞^{(k)}|, |𝔟^{(k)}|`, `k ≤ 3`, boxes `M₀ ∈ {1/20, 11/100, 3/20, 1/2}` | 32 (prune unused) | computed in `weights_exact.sup_rat_arb`, **not exported** [read] | all `Ab`, `At`, `YC`, `used`, `B_c`, `Y_c`, `Ĝ^core`, `γ′`, class weights |
| F2 `NumRamp j` | ramp sups: `q_k` (per `m ∈ STIR[k]`), `topJ`, class `data`/`young` tables, `infl_tab`, `frm_tab` (level-1 foot), slack helper `S/t³ ≥ 1` (proved, not a field) | ≈ 15 (level 0) + ≈ 25 (level 1) | `C/out/ramp_rep.json` (chain coefficients); `infl_tab`, `frm_tab` only inside `assembly_arb.py` | `D^src_j`, `D^s_j` |
| F3 `NumZone` | transition-zone sups | **0** by design (§2.5); fallback ≤ 12 | `weights_t2.json` `transition*` | – |
| F4 `NumOuter j` | outer class sups (`sup_w`, `w²/Θ`), `e1, e2, θ_Q, θ″, ρ`, `HF` | ≈ 8 + ≈ 12 | `C/out/outer_L2.json`, `weights_t2.json` `outer_sups` | `κᵒ_{jk}` |
| F5 `NumSliver` | `G_i`, `i ≤ 3`, on `[14 − 2⁻¹⁹, 16.25 − X₀]` | 4 | `assembly_arb.sliver_G`, step-4 `f12_sliver` | `convW` |
| F6 `NumForc` | `F^ε_j` (j = 0, 1), `I_int`, `r₀′` inputs are already literals | 3 | `C/../r3/r3_forcing.json` `levels.j.Feps2`, `r0_new` | `F2_j` |
| F7 `NumUprof` | `U(α₁, 60) ≤ 1/20`, `U(α₁,350) ≤ 8/100`, `U(α₁,700) ≤ 162/1000` | 3 | asserts in `weights_t2.py:127` (no JSON key) [read] | box inclusions |
| existing | `DProfFacts`, `RampChart` constants, `Jm`, `sm`, `kappaJ`, `peak`, `abar`, `betabar` | 0 new | `SA/Consts.lean` (72 tags) | – |
| **total new** | | **≈ 110–125** | | |

What is **proved in Lean** (not hypothesised): the divergence identity; the equation for `u` and the forcing
identity; Faà di Bruno to the needed order and every coefficient box from F1; classification, Young, AM–GM,
Lemma L(i)–(iii); the cutoff calculus (`rem_m`, `D[m,q]` as explicit polynomials in `t`); the conversion lemma
from `RampChart`/`DProfFacts`/F5; all of T1–T3; the time integration; and the whole numeric tree from the
fields to the `SAlit` targets (generated `norm_num` lemmas, as `SAProof/LeafBox.lean` already does).

F7 could be proved in Lean (`350^1.0246`), but `U(350) ≤ 0.08` has 1 % room and needs `350^{0.0246} ≤ 1.167`,
i.e. an `exp`/`log` enclosure by hand; three fields are cheaper and are certified already (arb asserts).

### 3.3 Budget rule

`d1_replay.py` holds the tree; each node has `raw` (arb or exact) and `lit` (decimal, outward, relative
excess ≤ 1e-13; ≤ 1e-15 for nodes feeding a difference such as `2 − B_c − used/a`). Root check, exact
rationals: `γ′_j ≥ SAlit.gp j`, `F2`, `Ĝ^core`, `κᵒ`, `D^src`, `D^s` `≤` their `SAlit` literals (pad 1e-9).
If a root misses by < 1e-7: fall back to RC1 S-3's alternative, a record `K′` in a new `Consts2` + `Leaf2`
(the leaf has 9.3e-8 at `C1₂`, which belongs to level 2; at levels 0, 1 the thinnest `Ê` leaf margin is 6.6e-5
[read: RC1_FIX report]; the `C0`, `C1` leaf margins at `k = 0, 1` were not re-read). If it misses by more, stop and report: the Lean tree is not the chain's tree.

---------------------------------------------------------------------------------------------------------------

## 4. F-1: where to resolve it

**Recommendation: a lemma from (P1), no statement amendment.** [design]

- `SA_level_statement`'s hypotheses already contain (P1) (`SAHyp.smooth`, `alpha_smooth`). Continuity of
  `E^A_j` on `[τ₁, τ′]`, integrability at `τ₁` and the datum split follow from the jets package of §2.1
  (`EA_continuousOn`, `EA_datum_split`). The proof of (D1) needs that package anyway for
  `EA_hasDerivAt`, so the cost is marginal (≈ 150 lines on top of U1).
- Amending the statement (adding `ContinuousOn (EA B j) (Icc …)` to its conclusion) would touch an
  RC1-reviewed file or fork it into a v2 with a second review, and would still leave F-1 (ii) and F-2 to a
  separate lemma. Nothing is gained.
- Wiring: `SA_theorem_ab := fun … h => SA_theorem_ab_of_level … (EA_continuousOn h) (datum h hH2 hH2f)`.
  `SA_theorem_ab_of_level` stays as is; add the per-level variant (below).
- The caveat recorded in the 23a report (two-sided `sDer` is junk at `s = ln 14`) is handled by `Jets.eq` being
  stated on the open `s`-interval and `integral_congr_ae`; no dominated-convergence argument beyond the sup on
  the compact rectangle is needed.
- F-2 (Theorem (c)): `core_reg` in the same file; its verifier-chart part still needs `CoreChart` (not 23a).

Per-level statements [design]: new file `SAProof/D1/LevelAt.lean` with `SA_level_at K j` (the body of
`SA_level_statement` for one `j`), `SA_level_statement K ↔ ∀ j, SA_level_at K j`, and
`SA_theorem_ab_upto K k` (conclusions (a), (b) for levels `≤ k` from `SA_level_at K i`, `i ≤ k`). This lets
levels 0, 1 be closed and consumed (Lemma D at `k = 0, 1`, the Lemma U inputs) before 23b exists.

---------------------------------------------------------------------------------------------------------------

## 5. Risks

| # | risk | consequence | mitigation |
|---|---|---|---|
| R-1 | Lean tree ≠ chain tree somewhere (a split, a Young parameter, a sup-of-sum vs sum-of-sups) | root misses `SAlit` | the replay script is written and gated **before** any Lean (unit U0); per-node regression against `asm_design_N2ref4.json` `parts`/`info` |
| R-2 | conversion lemma: `VSq` is `‖(ζw′)^{(m)}‖_W` in `x`; (A) uses `z^A_k` in `s = ln y` through the chart, the sliver and `d` | largest proof; a wrong reading shifts every `D^src` | FC-4; write its statement first and have it reviewed alone |
| R-3 | `A0^{(r)}` via `∫₀¹ dθ` (differentiation under the integral, twice) | 300–500 lines of friction | isolate in one file; alternative: define `Δ𝔞` by the explicit polynomial quotient `(𝔞(V)−𝔞(U))/(V−U)` (rational in `U, V`, no singularity after cancellation) and bound its derivatives through the integral form only |
| R-4 | regularity package at the closed time ends (`τ₁`, `τ′`) and mixed partials | blocks U1 | reuse `LemmaO/Partials.lean`, `EnergyV0.lean`; only interior `τ` needs `HasDerivAt` |
| R-5 | `1/ln 2`: Mathlib has `Real.log_two_gt_d9`/`lt_d9` (width 5e-10, ≈ 7e-10 relative, the same order as the 1e-9 pad) | enters only through `etap` in the level-1 foot (a small share of `Ĝ₁₁` and of `D^src₁`), so [est] well below 1e-9 after weighting, but unmeasured; ramp tables hold `ln 2` inside certified fields | replay evaluates with the d9 enclosure; if short, prove a 15-digit enclosure of `log 2` (series; ≈ 100 lines) |
| R-6 | chain items the replay will expose: m-pattern not asserted on the inner ramp (`SA:150`); `bc` through a nearest-rounded float without an arb assert (`SA:215`, fix11 C-7) | possible 1-ulp deficits | the replay asserts both in exact arithmetic and picks its own rational `B_c`; report any deficit as a chain record item |
| R-7 | new certified stage (`d1_export`) needs approval and later pinning | schedule | fallback of §3.1 (exact dyadics, no new stage) |
| R-8 | `ring` size at level 2 | slow elaboration | split per `A_i`, then per pair; measured first at level 0 |
| R-9 | hypotheses that 23a inherits and does not discharge: `SAHyp.slope`, `RampChart` (RC1 §3.4 plan gap), `SAHyp.interp`, `hjw` | (A) stays conditional on them | unchanged by this design; say so in the report |
| R-10 | `SA_level_statement` demands (D1) at **every** `τ ∈ (τ₁, τ′)` and the damped bound on the closed interval | needs `srcJ` continuous and all pointwise steps valid at each `τ` | `srcJ` is built from jets; `RampChart` is given at every `τ ∈ Icc` |

---------------------------------------------------------------------------------------------------------------

## 6. Fidelity checks (to be run and recorded by the writer)

- FC-1 `gen_divform.py`: signed `co` vs `tables_exact.pkl` `|co|`, all entries, levels 0–2; `a3_signs.json` signs
  (`+4`, `+2`, `−2`) reproduced; m-pattern asserted.
- FC-2 replay vs chain, per node: `Ab`, `At` vs `arlib.at_eval`; `YC`, `used`, `B_c`, `Y_c`, `Ĝ` vs
  `weights_t2.json` `core.j`; ramp sups vs `ramp_rep.json`; `κᵒ` vs `outer_L2.json`; `parts`
  (`inflow`, `ramp_comm`, `top`, `cls`, `foot`, `outer`, `coupling`) and `info.D`, `D_window_const`,
  `D_window_slope` vs `asm_design_N2ref4.json`; relative difference ≤ 1e-11, sign: replay ≥ chain.
- FC-3 Lean functions vs replay functions: evaluate `profR`, `Dfun m q`, `Cfun_j a b` at 200 random points in
  floats from the generated Lean source (the WP-21-S method: "match to 6e-15 on 600 random states").
- FC-4 conversion: a float test on a synthetic `w` (explicit function), comparing `∫_ramp F z_k² ds` computed
  directly with the right side of `conv_ramp`; and a line-by-line table Lean ↔ `convk` ↔ `SA:176–180`.
- FC-5 `numerics_table.py --strict --require-pin` on `SAProof/D1/` once the export stage is pinned; until then
  `--strict` with the unpinned file listed as such.
- FC-6 statement prints (`pp.parens`) of `SA_level_at`, `conv_ramp`, `divForm_j`, `NumD1` for the review.
- FC-7 non-vacuity: `NumD1` and `SAHyp` are jointly satisfiable in principle (no field quantifies over a junk
  value; ramp fields are closed statements about explicit functions). Reviewer item.

---------------------------------------------------------------------------------------------------------------

## 7. Size, hours, order of work units

Rates: recent 1D-analysis packages ran at 1100–1400 lines/agent-h (WP-3, K6). Fidelity work is slower.

| unit | content | model | Lean lines [est] | agent-h [est] | gate |
|---|---|---|---|---|---|
| U0 | `d1_replay.py` (tree, budget, FC-2), `gen_divform.py` (FC-1), `d1_export.py` draft (not run as a stage until approved) | Opus | – (Python ≈ 900) | 6–9 | **G0: roots ≤ `SAlit` at levels 0, 1; zone crude route passes; else stop** |
| U1 | `Jets`, `EA_continuousOn`, `EA_datum_split`, `EA_hasDerivAt`, `core_reg`; `LevelAt.lean` | Opus | 700–1000 | 2–4 | F-1 closed; `SA_theorem_ab_upto` compiles |
| U2 | `u_equation`, forcing identity | Opus | 300–500 | 1–2 | |
| U3 | `aD`, `bD`, `dqA`, `A_jet_decomp` (orders ≤ 2), `NumFab` | Opus | 700–1100 | 3–5 | |
| U4 | `divAlg_0_i`, `divForm_0`; then level 1 | Opus (generated) | 400–600 + gen | 2–3 | `ring` time measured |
| U5 | cutoff calculus (`Ξ` jets, `rem_m`, `Dfun`), transport | Opus | 500–700 | 2–3 | |
| U6 | base level 0: pairs, Young, `interp_inst_0`, zone domination | Opus | 700–1000 | 3–4 | |
| U7 | `conv_ramp` (statement first, reviewed) | Opus | 700–1000 | 4–6 | **G1: Fable statement review of `conv_ramp`, `NumD1`, `SA_level_at`** (2 h) |
| U8 | ramp level 0: classes, IBP step, `srcJ 0` | Opus | 500–700 | 2–3 | |
| U9 | outer level 0 (T1, T2, remainder) | Opus | 300–500 | 1–2 | |
| U10 | forcing bound, `NumForc` | Opus | 300–500 | 1–2 | |
| U11 | time integration, `Tr` lemmas, generated literal tree, `SA_level_at_0` | Opus + generated | 600–900 + ≈ 800 gen | 3–4 | **G2: level 0 closed per-file; Fable review** (3 h) |
| U12 | level-1 increments: `l4_localised`, foot, Young pairs, ramp `(1,2)`, `(1,3)`, outer `(1,3)` T3 + foot | Opus | 1500–2300 | 5–8 | |
| U13 | `SA_level_at_1`, `SA_theorem_ab_upto 1`, records, `numerics_table`, lint | Opus | 300–500 + ≈ 1200 gen | 2–3 | G3: review (2 h) |
| | **total** | | **7–11k + ≈ 2k generated** | **30–50** (central 38) | |

Order: U0 → G0 → (U1, U2, U3, U4 in parallel) → U5 → U6 → U7 → G1 → (U8, U9, U10 in parallel) → U11 → G2 → U12 →
U13 → G3. Level 0 first, end to end, because it exercises every structural piece except `L⁴`.
Compile discipline as now: `lq.sh <file> 4000`, one at a time, 1 thread, no `maxHeartbeats`, snapshots + hashes.
Mechanical parts (generated literal files, tag migration) can go to Sonnet.

---------------------------------------------------------------------------------------------------------------

## 8. Level 2 (WP-23b) — what changes

- Divergence form: 63 monomials, `A` orders to 3 (5 on the ramp with route IBP); jets `z₄` and `z₂²` in
  `A1‴` [meas]. Faà di Bruno to order 3 by hand is still feasible; order 5 on the ramp wants a small generic
  lemma instead.
- New classes: `L4(2)`, `L4(3)`, S33 on the base side; ramp `(2,2,2)` (15 + 8 terms), `(2,2,3)` (`𝔞′`, `𝔟` top
  jets), `(2,4)` Young [meas]. Needs Lemma Φ (`SAProof.phi_le`, exists, not instantiated), `trc`, the
  `ibp223` step, and S33 with its foot.
- **Lemma P case (i)**: top pair `(3,3)` and the `m = 3` monomial of `(2,3)` are both integrated by parts across
  the jump of `Ξ‴` at `y = 28` and `y = 350`; the net point term `−g_c z₂(y*)²` is dropped by sign. In Lean:
  integrate on `[ln 14, ln 28]` and `[ln 28, …]` separately and add the one-sided limits; pointwise `z₂(28)` is
  available from the jets. This is the one place where the break points produce a term.
- Retained `r₂ = 1/1000` with **cell-dependent `B_c`** on zones and segments (`SA:215`): here a cell-indexed
  object may be unavoidable (a list of 64 rationals per transition), unless the crude single-`B_c` route of §2.5
  still passes (room at level 2 is ×4 on `[40,50]`, ×29 on `[175,350]` [read]). Decide in the replay.
- Outer: tools T4–T7 and the `(2,3)`/`(2,2,2)` chain carry 82 % of `κᵒ₂₂` (`SA:277`); the reserve allocation
  is optimised in floats and evaluated in arb, so the replay takes the chain's shares as rational points.
- Margins are thinner where it matters: the leaf has 9.3e-8 (`C1₂`) and 5.9e-7 (`C0₂`), so the 1e-13 rounding
  rule and the budget check are binding at level 2, and the G1 export (`r2_export`) must be replayed too.
- Estimate [est]: + ≈ 80 fields, + 5–8k Lean lines, 25–40 agent-h, reusing U1–U5, U7, U11 unchanged.

---------------------------------------------------------------------------------------------------------------

## 9. Decisions needed before U0 starts

1. (Micah) OK for a new certified export stage `d1_export` (new files; minutes of compute; pinned later), or the
   exact-dyadic fallback of §3.1.
2. (Main session) accept F-1 by lemma (§4) and the per-level `SA_level_at` file, i.e. no edit of `SA/Statement.lean`.
3. (Main session) accept that the non-core zones use Lean's own crude bounds if G0 confirms they pass.

## 10. Records

- `tools/count_d1.py` (census; read-only import of `C/rigor/arlib.py`, `ramp_rep.py`; no chain file written),
  `logs/count_d1.json`.
- Sources read: `SA:40–335`; `H/SA/{Defs,Hyp,Statement}.lean`; `H/SAProof/ThmAB.lean` (signature);
  `C/rigor/{ramp_rep,weights_t2,assembly_rep,arlib,a3_signs}.py`; `C/base_ibp/rigor/{weights_exact,assembly_arb}.py`
  (conversion, sliver, tables); `C/out/{ramp_rep,weights_t2,outer_L2}.json` (structure);
  `lean_wp/{WP23a,WP23S,RC1,RC1_FIX}` reports. `outer_L2.py` was read only at the level of its routes
  and outputs; the field count of F4 is an estimate.
- Not done: no Lean compiled; `d1_replay.py` not written; the claim "the crude zone route passes" and every
  budget statement are [est] until G0.
