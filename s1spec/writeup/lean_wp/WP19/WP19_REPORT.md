# WP-19 report: proofs of (P2′) and Theorem U-1 (a), (b); bridges to `EIReg` and `SAHypT`

28 Nov 2026, 17:15–18:40 PT (about 1.4 agent-hours). Writer: Opus. New files only, all in
`CWFlow/Hairclip/U1P/` of `/mnt/c/Users/micahw/agents/lean/CWFlow`. No committed file was edited (WP-19-S `U1/*`
untouched). No commit, no `lake build`. **Not reviewed.** Resumable log: `LOG.md`.

## Status

All 18 files compile (`lq.sh … 4000`, raw per-file, `-DautoImplicit=false`), rc=0, lint `heavy=[]`
(≤ 2.92 GB closure). Every `#guard_msgs` axiom guard is `[propext, Classical.choice, Quot.sound]`; 15 headline guards
are collected in `U1P/All.lean`. `int_lint.py`: 0 hits; `int_plus_lint.py`: 0 hits (18 files). Token scan
(sorry, axiom, native_decide, implemented_by, maxHeartbeats, admit, unsafe): clean. Snapshot `snap/` with
`SHA256SUMS`. 3,250 lines.

## Proved (WP-19-S statements, as written)

| Statement (WP-19-S file) | Lean theorem | File |
|---|---|---|
| `U1_statement` (Theorem U-1 (a), (b); `U1Statement.lean`) | `U1_holds` | `U1Main` |
| `modulation_a_statement` ((P2′)(a)) | `modulation_a_holds` | `ModA` |
| `modulation_b_statement` ((P2′)(b)) | `modulation_b_holds` | `ModB` |
| `modulation_c_statement` ((P2′)(c), continuation) | `modulation_c_holds` | `ModC` |
| `gsGap_open_statement` (GS with a gap is open) | `gsGap_open_holds` | `Graph2` |
| `graphLemma_statement`, first conjunct (𝒪_GS open) and the evenness/uniqueness content, locally | `OGS_open`, `local_GSo`, `gsU_even` | `Graph` |

## New statements (stronger, new files; with reason)

* `U1ConclX` / `U1X_statement` (`U1Main`): `U1Concl` plus `W_full : Icc τ₁ τ′ ×ˢ univ ⊆ W` and
  `ku : |k uC| < 1` on the rectangle. Reason: RC3 F-2 (EIReg wants `(−1, 61)`) and F-4. Proved: `U1X_holds`;
  `U1_holds` is its projection. The chart function is chosen as `φ_δ(x)·𝒰(τ, x)` (Mathlib `smoothTransition`
  bump, `= 1` on `|x| ≤ 60 + δ/3`), extended by `0`, `C^∞` on `T × ℝ` (`Chart.lean`). No congruence lemmas needed.
* `SlowData6` (`Misc`): `SlowData5 + f3_cont` (RC3 N-6/F-3), with `modulation_a/b/c_of6` without the loose hypothesis.

## Bridges

* **`eiReg_of_U1ConclX`**: every slice `w(τ, ·)`, `τ ∈ [τ₁, τ′]`, of a `U1ConclX` chart satisfies `EIS.EIReg
  D (BU1 S)` **exactly as stated** (all 7 fields, incl. `(−1, 61)`, `w⁽⁵⁾` bounds, `even`). Hence all `EIReg`
  hypotheses of the level-0/level-2 E_I theorems are discharged by U-1 (given its hypotheses).
* **`SAHypT`**: `sa_u_smooth_of_U1Concl` (field `u_smooth`), `sa_alpha_smooth_of_U1Concl` (`alpha_smooth`), and
  `sa_w_eq_of_U1Concl` (the `BSData` `w` is the U-1 `w`), for a `BSData` whose `u`, `alpha` are the U-1 ones on the
  rectangle. **Not** discharged: `SAHypT.smooth` (ray-chart slope `f(τ, e^s)` jointly `C^∞`, = U-1 (d), needs the ray
  half of `U:lem:graph`), `chart`/`dprof`/`tip` (numerical), and all box/energy fields.
* RC5 F-3 (C1J chains for `v_τ`): done inside `f_V2` (`q_chain`), `U1Concl.V2_deriv` is proved by instantiating
  WP-21c `EI2.energyV2_identity`.
* RC3 N-2: `mem_BmodSet_of`, `path_mem_BmodSet` (B1(b) `Λ ≤ L(τ)+2C′` ⇒ `Λ ≤ Λ̄` when `L(τ)+2C′ ≤ Λ̄`); the
  numerical `sup L + 2C′ < ∞` and the value of `Λ̄` stay a WP-22/28 obligation.

## How (short)

* U-1 (a): `exists_pathChart` = WP-15b `frame_path_extend` + WP-15 `frameCurve_smooth` + WP-15b `chart_family` +
  tube lemma. Jets via `pxk` (iterated `x`-partials) with Schwarz commutation (`Slice`); `ψ̂₃, ĥ₂` piecewise
  `C^∞` from `SlowData5` (`Slow`: point-in-piece search, mirror, uniform jet bounds, Lipschitz from bounded derivative
  off a finite set). Evenness by reflecting tip charts under `SymAbout` (`reflect_tipChart`) + `tipChart_unique`.
  `w`-equation from WP-16 `wEquation` via `chartAt_of_graph`, transported by `K5.wRHS_eq_of_local`.
* U-1 (b): WP-17 `energyV0_identity` for `A²`, `V₀²` and (with `ζ = 1`, `g = w̃″`) for `B²`, then one flux identity
  for `B²` (`B_flux`, exceptional set `{x_{χ0}, x_{χ1}}`, boundary terms by evenness at `0` and `χ = χ′ = 0` at
  `x_{χ1}`); WP-21c `energyV2_identity` for `V₂²`; `ibp0` one flux identity.
* (P2′)(a): `local_GSo` (window root of WP-15b `window_E`; the tip condition `θ(0) = θtip` at nearby points from the
  symmetry: `Γ_P(θtip)` real) ⇒ `OGS_open`; `c_j` smooth by a new parametric-integral lemma (`PInt`:
  `C^∞` integrand × continuous weight); `𝒜` by Cramer (`adjugate_fin_three`); `(c_j∘P)′ = 0` by `mᵀ𝒜 = −r`.
* (P2′)(b): generic `ode_maximal` (`ODE`: uniqueness by local Lipschitz + connectedness, Picard–Lindelöf, sup over
  existence times in `EReal`); `c_j ≡ 0` by `constant_of_has_deriv_right_zero`.
* (P2′)(c): `log λ` Lipschitz ⇒ `λ ∈ [ℓ₀, ℓ₁]`; `P` Lipschitz ⇒ Cauchy ⇒ limit `P*`; if `t* < T_end`, `P* ∈
  𝔅 ∩ slab` (closed by `ContSet.closed`), left derivative at `τ_m` by `hasDerivWithinAt_Iic_of_tendsto_deriv`, and
  WP-15b `ode_extend` continues the solution: contradiction.

## Not proved (remaining), plainly

1. **`Bmod_closed_statement`** (𝔅_mod closed on slabs). Needs (i) the GS-4 limit argument: (GS) at `P_n → P*` ⇒ (GS)
   at `P*` (text: Arzelà–Ascoli, `GS_lemma_v44.tex` Lemma GS:lem:boot "Closed"); a Lean route without Arzelà–Ascoli
   was designed (uniform window IVT: periodic lower bound `|Γ_θ| ≥ c₀`, `|θ_n′| ≤ 3/c₀`, `|⟨Γ_θ, T⟩| ≥ c₀/6`,
   uniform continuity on a compact set, IVT root in a window around `θ_N`, local IFT for regularity,
   `tipChart_unique` to identify limits) but not written; est. 600–900 lines; and (ii) continuity of `ValidityBox`
   and `LamOf` at `P* ∈ 𝒪_GS` via `local_GSo` (est. 200–300 lines). Consequence: `modulation_c_holds` is proved, but
   its `ContSet.closed` hypothesis for `𝔅 = 𝔅_mod` is still open (as are `ContSet.sub` = Neumann bound and
   `modBound`, which are WP-20 inputs by design).
2. **`graphLemma_statement`, global part**: one open `V ⊇ 𝒪_GS × [−60, 60]` and one `𝒰` `C^∞` on `V`. The local
   charts (`local_GSo`) agree on `[−60, 60]` but were not compared past `±60` (needs a local-uniqueness-of-roots
   clopen argument, est. 200–300 lines). Nothing downstream uses the global form: (P2′)(a) uses the local charts.
3. **U-1 (c), (d)** were not stated in WP-19-S (owners WP-24-S, WP-23-S) and are not proved here; (d) would
   discharge `SAHypT.smooth` (needs the ray-chart analogue of WP-15b's `chart_family` and a ray-chart uniqueness lemma).
4. **Hypotheses still on U-1**: `IsCDF I γ` (flow; Lean `cdf_exists` side), `SymAbout I γ θtip` (from
   `cdf_symmetric`, C-1), `SigmaTipBox S`, `SlowData5` (piecewise smoothness of `c4fun` data, fidelity checked by
   RC3 `rc3_breaks.py`), `𝒪, Aa, Ab, Aβ` smooth (now discharged by `modulation_a_holds` with `AMod` on `OMod`), the
   path ODE on `[τ₁, τ′]` (discharged by `modulation_b_holds`), and **(GS°) at every `P(τ)`** (the bootstrap's GS
   member, GS-1/GS-2 certificates + openness `gsGap_open_holds` + closedness = item 1).

## Findings

* F-1 (records): `gsU` at `⟨t, λ, ξ, α⟩` does not depend on `α` (curve independent of `α`); used freely.
* F-2 (text, U1:153): "`c_j` is `C^∞`" needs only `f_j` continuous (the parametric-integral lemma takes a continuous
  weight); the text's "`f_jρ` fixed" is enough. U1:157 "(GS) holds at `P` (the limit argument of GS-4)" is the one
  genuinely non-routine step left (item 1).
* F-3: `modulation_c_statement` is provable as stated (no maximality of `T_end` needed), confirming RC3 §2.
* F-4: the WP-15b remark "not proved: (GS°) persists near `P₀`" is now closed (`local_GSo`, under `SymAbout`).
* No statement was found unprovable; nothing weakened.

## Files

| File | Lines | sha256 (16) | Final log |
|---|---|---|---|
| `U1P/Slow.lean` | 230 | d21bd5fb47bbadd1 | `logs/raw_U1P_Slow_2.log` |
| `U1P/Chart.lean` | 254 | f78a30831194c083 | `logs/raw_U1P_Chart_2.log` |
| `U1P/Slice.lean` | 123 | 17161601e34bd3c9 | `logs/raw_U1P_Slice_2.log` |
| `U1P/U1A.lean` | 367 | e21d3f75f16443db | `logs/raw_U1P_U1A_5.log` |
| `U1P/U1W.lean` | 157 | 32562ca7eda7e1bb | `logs/raw_U1P_U1W_3.log` |
| `U1P/U1R.lean` | 126 | ec11412dbc6a4fe7 | `logs/raw_U1P_U1R_2.log` |
| `U1P/U1E.lean` | 326 | d1d141993fec2d91 | `logs/raw_U1P_U1E_4.log` |
| `U1P/U1B.lean` | 284 | fef31eb709a69c94 | `logs/raw_U1P_U1B_2.log` |
| `U1P/U1Main.lean` | 197 | 93123184a0251ef3 | `logs/raw_U1P_U1Main_3.log` |
| `U1P/Graph.lean` | 144 | 46f35fed98d161c8 | `logs/raw_U1P_Graph_2.log` |
| `U1P/Graph2.lean` | 103 | 80a61b12adcbfd62 | `logs/raw_U1P_Graph2_2.log` |
| `U1P/PInt.lean` | 108 | 1fad6fadef3214f1 | `logs/raw_U1P_PInt_3.log` |
| `U1P/ModA.lean` | 241 | 9b1581d5bfeb70a9 | `logs/raw_U1P_ModA_3.log` |
| `U1P/ODE.lean` | 154 | 7cc90f4098a29777 | `logs/raw_U1P_ODE_1.log` |
| `U1P/ModB.lean` | 56 | 3cd4aaf8ea623b7b | `logs/raw_U1P_ModB_1.log` |
| `U1P/ModC.lean` | 234 | 581943e17cca26da | `logs/raw_U1P_ModC_2.log` |
| `U1P/Misc.lean` | 86 | c7ef8ca2837ad345 | `logs/raw_U1P_Misc_1.log` |
| `U1P/All.lean` | 60 | 0a98044dfb62a698 | `logs/raw_U1P_All_2.log` |

Owed: independent review (statement `U1X_statement`/`U1ConclX` `#print` is in `raw_U1P_U1Main_3.log`); adding
`U1P/All` to an `All*.lean` aggregator and a `lake build` (Micah); commit (Micah). Step 3 is not closed.

## Continuation (28 Nov, 18:40–19:25 PT): Bmod_closed, glue (review R_WP19 F-2, F-3, N-2)

New files (all rc=0, guards standard, lints 0, no forbidden tokens; snapshot `snap2/`, `SHA256SUMS`):
`GS4A`, `GS4B`, `GS4C`, `GS4D`, `BmodC`, `Glue`, `All2` (≈1,150 lines). Snapshotted files of `snap/` unchanged.

* **`Bmod_closed_holds : Bmod_closed_statement`** (proved as stated). GS-4 without Arzelà–Ascoli:
  `gs_limit_curve` (one limit curve) and `gs_limit_frame` (frame points; `C¹` convergence uniform on `ℝ` from
  uniform continuity on `closedBall × [0, 2π]` + periodicity). The four points of F-3 are covered: `C¹` closeness via
  `uprime_eq` (`u′ = (1 − ku)⟨Γ_θ, ν⟩/⟨Γ_θ, T⟩`); the sign is taken per `x` (`hslope`, `s = ±1`), so no global
  constancy is needed; `λ_n` bounded via the compact `closedBall q* r`; `gsU`'s junk outside `[−60, 60]` handled by
  `shapeRhoSq_congr`, `Lam_congr`, `derivWithin_congr`, `iteratedDerivWithin_congr`. Non-strict limits: all window
  charts of the limit curve coincide by `tipChart_unique` (`hclose` in `gs_limit_curve`).
* **`Bmod_closed_zero`**: `𝔅_mod ∩ {c_j = 0}` is closed on slabs (for WP-20 if `|𝒜| ≤ c̄` uses `c_j = 0`).
* **Glue (F-2 (b))**: `U1_along_modulation`, `U1_along_maximal` (U-1 along the (P2′)(b) solution: `𝒪 = OMod`,
  `𝒜 = AMod`, path ODE, `t ∈ I`, `λ > 0`, **and (GS°) along the path** all discharged, the last because
  `OMod ⊆ 𝒪_GS`); `maximal_noExt` (non-extension hypothesis of (c) from maximality in (b)); `BmodSet_alpha`
  (`alphaBound = 5·10⁻⁴`).

**Remaining, named obligations (F-2)**: (a) `P₁ ∈ OMod` (Neumann bound, WP-20) and `c_j(P₁) = 0` ((S4.3), hand-off);
`ContSet.sub` (Neumann) and `ContSet.modBound` (WP-20). (c) the join identities `rhsV0 = 2·pair0`,
`rhsV2 = 2·pair2` and the `A², B²` right sides against E0/E2: not done (WP-28). (e) `IsCDF I γ` on an open `I ∋ t₁`
and `SymAbout I γ θtip` from Curve/N1 `cdf_symmetric` (by hand / C-1): not done. (f) `SlowData5`/`f₃ ∈ C³` for the real
data: hypothesis side.

**WP-28 design rule (F-2 (d))**: choose `B.u := uC` on all of `ℝ` (the cut-off chart of `U1ConclX`, `W_full`);
`EIReg` (`eiReg_of_U1ConclX`) holds for `wFun D α uC`, not for an arbitrary extension of the chart; `B` of `NumEIT`
must be `BU1 S`.

**Not done**: U-1 (c) and (d) (no statements written). (c) needs continuity in `τ` of `K₀^OR`, `K₂^OR` (`EIS/Defs`,
integrands with `orRest`, `N_low′`) and a Lean `φ₂`; (d) needs a ray-chart analogue of WP-15b `chart_family` plus a
ray-chart uniqueness lemma before `SAHypT.smooth` can be bridged. Global `graphLemma` part: skipped as instructed.

## Third round (28 Nov, 19:30–19:45 PT): join identities, hand-off obligations (`Join.lean`, snapshot `snap3/`)

* `rhsV0_eq_pair0`, `rhsV2_eq_pair2`: for every `U1Concl`, `rhsV0 = 2·EIS.pair0`, `rhsV2 = 2·EIS.pair2` at
  `(α, Aa, −Ab, Aβ)(P(τ))` (proved, from `w_eq_x`; `ζ(60) = 0` at the end point).
* `symAbout_of_conj`: `cdf_symmetric`'s conclusion `conj Φ(t, p⁻¹) = Φ(t, p)` on `[0, T]` ⇒ `SymAbout (Ioo 0 T) γ 0` for
  the lifted `γ(t, θ) = Φ(t, e^{iθ})` of `IsFlow.lift_isCDF` (which gives `IsCDF (Ioo 0 T) γ`, the open `I`). Owed:
  the heavy one-line instantiation `cdf_symmetric h hsym0` in `HairclipGlue/` (data: `IsFlow`, the symmetry of `Γ₀`).
* `HandOffObl` (new statement, review needed; `#print` in `logs/raw_U1P_Join_2.log`): `t₁ ∈ (0, T)`, `λ₁ > 0`,
  (GS) at `P₁` (GS-1 certificate), `det m(P₁) ≠ 0` (Neumann bound, WP-20), `c_j(P₁) = 0` ((S4.3)); `P1_mem_OMod`
  derives the (P2′)(b) hypothesis `P₁ ∈ 𝒪`. Data needed: C-1 (`t₁ > 0`, `t₁ < T_max`), step-4 hand-off frame (`λ₁`),
  GS-1 (`GS_tau1.json`), the Neumann bound at `P₁`, and the hand-off constraint solve.
* Not done: A²/B² right sides against the E0/E2 lemmas; **U-1 (c), (d), the ray-chart family and its uniqueness
  lemma, and the `SAHypT.smooth` bridge** (not started: the agent's context budget ran out; a fresh agent should take
  them, starting from WP-15b `Lift/TipLift.chart_family` with `rayY(Γ) − y` as the root equation).
