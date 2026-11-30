# WP-19d report: G-1/G-2/D-2 of REVIEW_WP19b; U-1 (d) regularity, ray-chart family and uniqueness; SAHypT.smooth bridge

28 Nov 2026, 22:50–23:25 PT. Writer: Opus. New files only (repo `/mnt/c/Users/micahw/agents/lean/CWFlow`):
`CWFlow/Hairclip/U1P/{ContSetMod,RayUnique,RayFamily,RayBase,U1D,U1DBridge}.lean` (1,209 lines, light, ≤ 2.90 GB
closure, `heavy=[]`) and `CWFlow/HairclipGlue/SymInst.lean` (heavy). No snapshotted WP-19 file edited, nothing in
`Cells/`, `E02S/` touched. No commit, no `lake build`. **Not reviewed.** Log: `LOG.md`; compile logs `logs/`;
snapshot `snap/` + `SHA256SUMS`.

## Status
All 6 light files rc=0 (`lq.sh … 4000`, raw per-file, `-DautoImplicit=false`); 14 axiom guards, all
`[propext, Classical.choice, Quot.sound]`; `int_lint` 0, `int_plus_lint` 0; no sorry/axiom/native_decide/
implemented_by/maxHeartbeats. SymInst (heavy) rc=0, guard standard.

## Review items (REVIEW_WP19b)
* **G-1** (`ContSetMod.lean`): `BmodI = 𝔅_mod ∩ {t ∈ I, λ > 0}`, `BmodIZ = BmodI ∩ {c_j = 0}`, `Iend t₀ T_end`;
  slab identities `BmodI_slab`, `BmodIZ_slab`; constructors `contSet_BmodI`, `contSet_BmodIZ`
  (`ContSet … cbar 5e-4`; `closed` from `Bmod_closed_holds` / `Bmod_closed_zero`, `alphaBound` from the validity box;
  `sub` (Neumann bound on the **whole** set) and `modBound` are WP-20 hypotheses).
* **G-2**: `modulation_bc` ((P2′)(b) maximal solution; if it stays in a `ContSet` and `τ_mod = τr < ∞`, then
  `T_end ≠ ⊤` and `t → T_end`).
* **D-2**: guard for `U1_along_modulation` (in `ContSetMod.lean`). (`push_neg` deprecation in GS4B not touched:
  snapshotted file.)
* **G-3 (WP-28 design item, recorded, not done):** `uC` of `U1_along_maximal` depends on `τ′` (cut-off radius `δ`);
  on `[−60, 60]` all equal `gsU`, past 60 they differ. WP-28 must run the bootstrap with one `BSData` per `τ′`, or
  build a `τ′`-independent chart (e.g. glue the `uC` on an exhaustion, or cut off at a fixed radius inside every
  tube). The same applies to the U-1 (d) chart `(Θr, H)` below (it is per `[τ₁, τ′]`; only its values on
  `[14, Y₁]` are canonical, by `U1dConcl.unique`).

## Proved (new statements; review needed — `#print` in `logs/raw_U1P_U1D_2.log`)
* `U1d_holds : U1d_statement` (`U1D.lean`), **U-1 (d), regularity part**. Hypotheses: `IsCDF I γ`;
  `3/2 ≤ S.k 0`, `‖S.Γ 0‖ ≤ 3` (certified `k(0) = 1.53982…`, `D = 2.50081…`; `Numerics.Tip` has them only as bare
  reals); `𝒪, Aa, Ab, Aβ` and the path ODE on `[τ₁, τ′]` exactly as `U1_statement`; `184 < Y₁`; at every `τ` a
  (G)-witness `GRayAt` = WP-9 `IsCharts` on `[14, Y₁]` + (GS°) bounds `|ku| < 1`, `|u′| < 2`. Conclusion `U1dConcl`:
  open `W ⊇ [τ₁, τ′] × [14, Y₁]`, `Θr, H` `C^∞` on `W`, `Γ_{P(τ)}(Θr) = rayPt(y, H)` on the rectangle, and **every**
  (G)-witness at every `τ` has `h = H(τ, ·)`, `ϑ = Θr(τ, ·)` on `[14, Y₁]`.
  Not in it (text U-1 (d) rest): `E^A_j ∈ C¹`, the `lemmaS_A §2` identities with Lemma P point terms, window-integral
  continuity.
* `rayChart_unique` (`RayUnique.lean`): two linked ray charts of the tip arc (WP-9 link + direction) on `[Y₀, Y₁]`
  coincide (`ϑ` and `h`) if `rayY < Y₁` on the arm. Order-theoretic (IVT only; no tube injectivity, `S₁`
  self-crosses). `arm_rayY_lt`: arm bound `rayY ≤ ‖S₁(0)‖ + 1 + 3x` from `|k(0)u(0)| < 1`, `|u′| ≤ 2`.
* `rayChart_family` (`RayFamily.lean`), ray analogue of WP-15b `chart_family`: root equation `rayY(Γ(τ, θ)) − y`,
  increasing ray charts with continuous base ⇒ one `C^∞` `(Θ, H)` on an open `W`, equal to `(ϑ, h)` on the rectangle
  (`local_ray` + `window_root`; `rayY(∂_θΓ) = 1/ϑ′ > 0`).
* `rayBase_cont` (`RayBase.lean`): the base `τ ↦ ϑ(τ, 14)` is continuous (and `ϑ(τ, ·)` increasing) when the ray
  charts are linked to (GS°)-tip charts with increasing `θ` and the arm bound holds. Link point = "last root":
  `r > Y₀` right of it (arm bound); upper semicontinuity by compactness, lower by `∂ₓr = rayY(Γ_θ)·θ′ > 0`.
  `rayFamily_of_tip` (`U1D.lean`) handles decreasing `θ` by reflecting the parameter.
* **Bridge** `sa_smooth_of_U1d` (`U1DBridge.lean`): from `U1dConcl … 700 …`, a `BSData` with `B.τ₁ = τ₁`,
  `B.P = path`, `700 ≤ Ymax(τ)` and members `MemGS ∧ MemG` on `[τ₁, τ′]`: `B.f τ y = ∂_y H(τ, y)` on `[14, 700]` and
  **`SAHypT.smooth` exactly** (`ContDiffOn ℝ ∞ (fun q => B.f q.1 (exp q.2)) (Icc B.τ₁ τ' ×ˢ Icc (log 14) (log 700))`).
  Helpers `isCharts_restrict` ([14, Ymax] → [14, 700]), `gRayAt_of_mem`.

## Task 4 (read only): `A²/B²` right sides of `U1Concl` vs `E02S`
`rhsA = 2⟨χ·∂_τw, w̃⟩_ρ`, `rhsB = 2⟨(ρw̃″)″/ρ, χ·∂_τw⟩_ρ`; `E02S.pairE0 = ⟨χ·wRHS1, w̃⟩_ρ`,
`pairE2 = ⟨χ·wRHS1, D_ρ w̃⟩_ρ`, `D_ρ g = g⁗ − 2φ′g‴ + (φ′² − φ″)g″`. They match, i.e. `rhsA = 2·pairE0`,
`rhsB = 2·pairE2` at `(α, a, b, β) = (α, Aa, −Ab, Aβ)(P(τ))`, given: (i) `w_eq` (`∂_τw = K5.wRHS` on `[−60, 60] ⊇
[0, xChi1]`) and `K5.wRHS τ = EIS.wRHS1 … w(τ)` via `uOf D α w = u` (as in `Join.rhsV0_eq_pair0`); (ii) the graph sign
`b = −Ab` (both use WP-16 `MAt`, graph convention); (iii) `ρ = e^{−φ}`, `dphi = φ′`, so `(ρg″)″/ρ = D_ρ g` where `g` is
`C⁴`; (iv) `w̃ = χw` is only `C³` at `σ = 29, 32` (χ₃₂ degree-7): the two fourth-order forms (`deriv (deriv (ρ·iteratedDeriv 2 ·))`
vs `iteratedDeriv 4`) agree off a finite set, so the integrals agree, but this needs an a.e.-congruence lemma.
`ipRho` argument order differs (symmetric). No mismatch found; the identities `rhsA_eq_pairE0`, `rhsB_eq_pairE2`
are not written (WP-28, ~60–120 lines with (iv)).

## Heavy glue
`HairclipGlue/SymInst.lean`: `symAbout_of_isFlow` (`cdf_symmetric` + `U1P.symAbout_of_conj`: `IsFlow` from a
symmetric initial curve ⇒ `SymAbout (Ioo 0 T) (lift) 0`). **Compiled** (`lq.sh … 6000`, rc=0, 295 s, guard standard; `logs/raw_HairclipGlue_SymInst_1.log`). The `IsFlow`/
`Φ₀`-symmetry data (C-1, hand-off curve) remain hypotheses.

## Not done / open
* U-1 (c) (statement not written: needs `τ`-continuity of `K₀^OR, K₂^OR` and a Lean `φ₂`).
* U-1 (d) energy part (`E^A_j ∈ C¹`, point terms, window integrals).
* WP-28: `rhsA/rhsB = 2·pairE0/2·pairE2` (Task 4), G-3, `700 ≤ Ymax(τ)` from `λ(τ) ≤ λ₁` (path ODE with `|a| < ¼`),
  `S.k 0`, `‖S.Γ 0‖` as `Shrinker` facts (`Numerics.Tip` TODO(WP-8)).
* Records: aggregator + `lake build` + commit (Micah); review.
