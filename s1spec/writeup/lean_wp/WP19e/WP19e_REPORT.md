# WP-19e report: O-2 glue, O-1 (U-1 (d) on the moving far region), U-1 (c)

28 Nov 2026, 23:30–23:58 PT. Writer: Opus. New files only (repo `/mnt/c/Users/micahw/agents/lean/CWFlow`):
`CWFlow/Hairclip/U1P/{U1DGlue,RayFamilyV,U1DVStatement,U1DV,U1CStatement,U1C}.lean` (1,168 lines, light,
closure <= 2.93 GB, `heavy=[]`). No snapshotted WP-19/WP-19d file edited (hashes checked), tracked `U1/`, `SAD1/HypT`,
`BSMembers` unmodified, nothing in `E02S/`, `ModM/` touched. No commit, no `lake build`. **Not reviewed.**
Log `LOG.md`; compile logs `logs/`; snapshot `snap/` + `SHA256SUMS`.

## Status
All 6 files rc=0 (`lq.sh ... 4000`, raw per-file, `-DautoImplicit=false`; final log of each: source hash at start = end
= snapshot). 12 axiom guards, all `[propext, Classical.choice, Quot.sound]`. `int_lint` 0, `int_plus_lint` 0 (6 files).
No sorry/axiom/native_decide/implemented_by/maxHeartbeats/notation/macro/attribute/instance/set_option (other than
`pp.parens` on the `#print`s of the two statement files). No warnings in the final logs.

## 1. O-2 glue and C-1 (`U1DGlue.lean`)
* C-1: `tipS_k0`, `tipS_D` (`3/2 <= k(0)`, `‖S₁(0)‖ <= 3` from `Num.TipS`: `k0_ge 1.5398`, `D_le 2.5009`, `S.D = ‖Γ 0‖`);
  `U1d_of_tipS` (U-1 (d) with `Num.TipS` in place of the two numbers).
* O-2 (iii): `Iend_zero_eq : Iend 0 ↑T = Ioo 0 T`.
* O-2 (ii): `ymax_ge_of_lam_le` (`0 < λ(τ) <= λ₁ ⇒ 700 <= Ymax τ`); `ymax_ge_of_modLaw` (literally from
  `M1.ModLaw.lam_antitoneOn`, `4ā < 1`, on `modDom`); `lam_le_of_path` (same argument on `[τ₁, τ′]` from the path ODE
  within `Icc`, `a <= 1/4`, via `M1.antitoneOn_of_hasDerivWithinAt`).
* O-2 (i): **`sa_smooth_of_modulation`**: `Num.TipS`, `IsCDF I γ`, `SymAbout`, `SigmaTipBox`, `SlowData6`, the (P2′)(b)
  path on `[τ₁, τ′]` (`P τ ∈ OMod`, `P′ = modField` within `Ici τ₁`, as `U1_along_modulation`), **`AMod(P τ)₀ <= 1/4`**
  along the path, a `BSData` with `B.τ₁ = τ₁`, `B.P τ = P τ` and `MemReg` on `[τ₁, τ′]` ⇒ the committed field
  `SAHypT.smooth` (conclusion typed literally as in `SAD1/HypT.lean:34`). The `a <= 1/4` hypothesis is the only new
  input; in the bootstrap it follows from `|a| <= ā = 10⁻⁶` (member F2 / `SAHypT.ab`; WP-28 must tie `B.a` to `AMod₀`).

## 2. O-1: U-1 (d) on `14 <= y <= Ymax(τ)` (`RayFamilyV`, `U1DVStatement`, `U1DV`)
* Generic (`RayFamilyV.lean`): `regionV ta tb Y₀ Yt = {(τ, y) : τ ∈ [ta, tb], Y₀ <= y <= Yt(τ)}` (compact for `Yt`
  continuous: `isCompact_regionV`); `local_rayV` (the window-root continuation of `local_ray`; the open tube around
  `{τ₀} × [Y₀, Yt(τ₀)]` contains `[Y₀, Yt(τ₀) + δ/2]`, continuity of `Yt` keeps `[Y₀, Yt(τ)]` inside);
  `rayChart_familyV` (one `C^∞` `(Θ, H)` on an open `W ⊇ regionV`, `= (ϑ, h)` on `regionV`; continuous extension of
  `ϑ|regionV` by clamping); `rayFamilyV_of_tip` (both orientations; base continuity from WP-19d `rayBase_cont` on the
  fixed `[Y₀, Y₁]`, `Y₁ <= Yt`, monotonicity extended to `[Y₀, Yt(τ)]` by `monotoneOn_extend`; helpers
  `rayChart_restrict`, `linkedRay_restrict`).
* **Statement for review** (`U1DVStatement.lean`; `#print` of `regionV`, `U1dVConcl`, `U1dV_statement` in
  `logs/raw_U1P_U1DVStatement_1.log`): hypotheses of `U1d_statement` with the fixed `Y₁` replaced by a top `Yt`
  continuous on `[τ₁, τ′]`, `184 < Yt`, and (G)-witnesses `GRayAt … (Yt τ)` at every `τ`; conclusion `U1dVConcl`:
  open `W ⊇ regionV τ₁ τ′ 14 Yt`, `Θr, H` `C^∞` on `W`, graph identity on `regionV`, and every witness on
  `[14, Yt(τ)]` equals `(H, Θr)(τ, ·)`. Strictly more general than `U1d_statement` (constant `Yt`).
* **Proved: `U1dV_holds : U1dV_statement`** (`U1DV.lean`); the arm bound is taken against `min_{[τ₁,τ′]} Yt > 184`.
  Also `U1dV_of_tipS`.
* Bridge: `ymax_continuousOn`; **`f_smoothV_of_U1dV`**: with `Yt = B.Ymax`, `B.P = path`, `MemGS ∧ MemG` on `[τ₁, τ′]`:
  `B.f τ y = ∂_yH(τ, y)` on all of `{14 <= y <= Ymax(τ)}` (the one-sided derivative at the moving top is `∂_yH`
  because `H` is differentiable on the open `W`), `(τ, y) ↦ B.f τ y` is `ContDiffOn ∞` on that region and
  `(τ, s) ↦ B.f τ (e^s)` on `{τ ∈ [τ₁, τ′], ln 14 <= s <= ln Ymax(τ)}`; **`f_smoothV_of_modulation`**: the same along a
  (P2′)(b) solution with all path hypotheses discharged (inputs as `sa_smooth_of_modulation`). This is the regularity
  input for the Lemma U window energies and zone-III energies of U1:173. Not done (as in WP-19d): the energy part of
  (d) (`E^A_j ∈ C¹`, Lemma P point terms, window-integral continuity).

## 3. U-1 (c) (`U1CStatement`, `U1C`)
* **Statements for review** (`#print` of `MOR`, `NOR`, `s2OR`, `phi2`, `U1cConcl`, `U1cKConcl`, `U1c_statement`,
  `U1cK_statement` in `logs/raw_U1P_U1CStatement_1.log`). Objects at one time for `w` (slice `wSl` of the U-1 chart),
  `∂ˡg = EIS.gj w l`: `M_l`, `N_l` (`flux2_lemma_v44.tex:68`), `s₂ = sSup |g″|` on `[57, 60]`, `φ₂` (`:107–110`) with
  its constants as a parameter structure `Phi2C` (`λ₁, λ₂, x₃, d₁₁₀, N̄₂, 𝔞₃`; the statement is for every choice).
  Form: for every U-1 chart (`U1ConclX`), `U1cConcl`. Reading of `K^OR` arguments: `(α, a, b) = (α, Aa, −Ab)(P(τ))`
  (as `Join.rhsV0_eq_pair0`).
* **Proved: `U1c_holds : U1c_statement`**: `w(τ, ·) ∈ C^∞([57, 60])`; `M_l`, `N_l` (every `l`), `s₂`, `φ₂` continuous on
  `[τ₁, τ′]`; `φ₂ >= 0` for `λ₁, λ₂ > 0`; `φ₂` interval integrable on `[τ₁, τ′]`; Agmon `s₂² <= ⅓M₂² + 2M₂M₃` at every
  `τ` (generic `agmon_Icc`: min point below the mean, FTC for `f²`, Cauchy–Schwarz `Toolkit.integral_W_abs_mul_le_of_ii`).
  Inputs: `U1ConclX.u_smooth`, `W_full`, `w_far`, `SlowData5.psi3/h2_contDiffAt_far`.
* **Open: `U1cK_statement`** (`K₀^OR`, `K₂^OR` continuous in `τ`). Not attempted. Needs (i) `ζ⁗` (junk at `57, 60`):
  replace `ζ` on `(57, 60)` by its polynomial `smooth7Poly((60 − x)/3)` (locally equal, so all `deriv`/`iteratedDeriv`
  agree on the open interval; integrals agree a.e.), and (ii) joint continuity on `[τ₁, τ′] × [57, 60]` of the
  `x`-derivatives `deriv (cAt …)`, `deriv (EAx …)`, `deriv (EBx …)`, `deriv (NlowAt …)` (chain rule through the jets of
  `w` and `u₀`, Shrinker functions `k, m, p, q, cos θ`, denominators `1 − ku` nonzero by `U1ConclX.ku`). Est. 600–1000
  lines. Not stated: "(F:eq:star) at every `τ`" (the Lean `E_I` lemma is already pointwise in `τ`), "`Λ` a.c."
  (U-1 (b) gives `C¹`).

## 4. N-1, N-2, records
* N-2 (recorded only; snapshotted files frozen): unused variables `ContSetMod.lean:42` (`P`), `RayFamily.lean:44` (`hU`);
  the three `#print` in `U1D.lean`; `s1_tight/README.md` (source of `k(0)`, `D`, now via `Num.TipS` tags) unpinned.
  The new files have no warnings; their only `#print`s are in the two statement files, deliberately (review).
* N-1 (optional) not done: a `contSet_BmodI` constructor taking only `det m ≠ 0` on `BmodI`.
* C-1 report correction for `WP19d_REPORT.md`: the `S₁` facts exist as `Num.TipS` (now used, `U1d_of_tipS`); G-3 is
  harmless for the ray chart (R_WP19d §4). WP19d records not edited.
* R-1 still open: no aggregator includes `U1P/*` (now 38 files) or `SymInst`; no `lake build`; uncommitted (Micah).

## Files
| File | Lines | sha256 (16) | Final log |
|---|---|---|---|
| `U1P/U1DGlue.lean` | 172 | 7d0c72067caf408b | `logs/raw_U1P_U1DGlue_2.log` |
| `U1P/RayFamilyV.lean` | 378 | 46b35d65bdf9fc74 | `logs/raw_U1P_RayFamilyV_2.log` |
| `U1P/U1DVStatement.lean` | 66 | 63360af314708a43 | `logs/raw_U1P_U1DVStatement_1.log` |
| `U1P/U1DV.lean` | 229 | 540331fd5cb9f5de | `logs/raw_U1P_U1DV_2.log` |
| `U1P/U1CStatement.lean` | 111 | ca53c3fac2cf2745 | `logs/raw_U1P_U1CStatement_1.log` |
| `U1P/U1C.lean` | 212 | 2c660849fcbf038f | `logs/raw_U1P_U1C_3.log` |

Step 3 is not closed by this package.
