# ZV2B report: Zone III statement round v2b and unit Z4a

Dec 9, 2026. Repo `/mnt/c/Users/micahw/hairclip`, untracked directory `lean/CWFlow/Hairclip/Zone3V2/`. Nothing was committed and no tracked file was edited.

- Copies of the files before the change are in `pre/` (hashes in `PRE_SHA256.txt`); copies after are in `post/` (`POST_SHA256.txt`).
- All 8 files were rebuilt in order with `lq_hc.sh`, each rc=0; logs are `final_*.log`.
- Token scan is clean: no sorry, admit, axiom, native_decide, implemented_by or maxHeartbeats.
- `decide +kernel` is used for 5 natural-number rpow certificates.
- New axiom guards: 3, all `[propext, Classical.choice, Quot.sound]`.

## (1) Statement round v2b (`Statements.lean`, `Assemble.lean`, `Print.lean`)

- **frameChange_statement** (F-A1, F-A2):
  - adds the premise `0 ≤ n`;
  - takes `g_c` as `ContDiffOn ℝ 3 gc (Icc p q)` and uses `derivWithin`/`iteratedDerivWithin … (Icc p q)` for `g_c` in all three conclusions;
  - keeps two-sided derivatives for `g_m`.
  - `StrictMonoOn xm` is kept. F-A3 says it is implied by the other premises; keeping it is conservative and the covering supplies it (Q3).
- **Z5 split** (G-2):
  - `h6GeomCone_v2_statement` and `h6GeomFar_v2_statement` replace `h6Geom_v2_statement`. The old definition is removed (this session's file).
  - Neither has a `Horizon`/`abar` binder. The docstrings say that `devC`/`devF` come from (F2) via `frame_bounds` → `horizon_shift` → the shifted families.
- **G-1 premise:** only the far part, and Z6, take `(hfar : B.ϑ₁ 700 ∈ farCentres B.ϑ₁ B.θend)`.
  - It is a separate, plainly named premise. Its docstring says "pending Micah's decision" and records the two options.
  - The cone part does not take it.
- **b4Open_v2_statement** (G-3, with G-2 and G-1):
  - `PathData S γ θ₀ B σ` only;
  - `∀ τ ∈ Icc σ ρ, 0 < B.lam τ ∧ FrameLaw B τ ∧ MemReg S γ θ₀ B τ`;
  - no `|a| ≤ abar` and no `abar ≤ 2.14039e-7`;
  - `hfar` added.
- **memB4_closure_v2** (proved):
  - hypotheses `hZ4`, `hZ5c`, `hZ5f`;
  - `ha` and `habar` removed, so the closure no longer needs a Horizon;
  - `hfar` is passed to the far part only;
  - the conclusion is unchanged.
  - `horizon_of_frameLaw'` is kept as a proved helper, now unused.
- `ufineStrip2_statement`, `mirror_statement`, `PathData`, `StripReg` and `AxisAngles` are unchanged.
- No dependants exist outside Zone3V2 (checked by grep).

## (2) Unit Z4a: `axisAngle_holds : axisAngle_statement` (PROVED, new file `Zone3V2/AxisAngle.lean`)

**Route** (R_ZS Q6). `|f| ≤ |v| + U(α₁, T)`, with `|U(α, y)| ≤ U(α₁, T)` by rpow monotonicity (`abs_Uprof_le`). `|v|` comes from `Toolkit2.abs_le_of_energy` on a window containing `y`, with the range top `T` as weight factor: `unw_le` gives unweighted energy ≤ (W/28)·shellE. So no sampling and no y-monotonicity argument is needed.

| range | window | weight W |
|---|---|---|
| [50, 300] | (H3), `y_w = 50` (y ≤ 75) or `y/1.5` | 300 |
| [300, 380], up to 379.6875 | (H3), `y_w = y/1.5` | 379.6875 |
| [300, 380], (379.6875, 380] | (H3) at 379.6875 plus the increment lemma `v_inc` | 380 |
| [380, 490], [490, 640], [640, 700] | (H2f) sub-window `[y/1.5, y] ⊆ [60, 700]` (`shellE_sub`) | 490, 640, 700 |

- `v_inc` uses FTC plus pointwise AM–GM `|x| ≤ (λx² + 1/λ)/2` with λ = 3.483, in place of Cauchy–Schwarz. It bounds `ln(y/379.6875) ≤ y/379.6875 − 1` and uses `∫(∂ₛv)² ≤ (380/28)·5e-6`.
- Smoothness of `v∘exp` comes from `Glue.vexp_τ₁_contDiffOn` (flow + hand-off only).

**Five rpow end-point lemmas** `U300_le` … `U700_le`. Each is `T^123·10^35000 ≤ n^5000` by `decide +kernel`, with:

| T | n |
|---|---|
| 300 | 11506340 |
| 380 | 11573446 |
| 490 | 11646055 |
| 640 | 11722819 |
| 700 | 11748690 |

The Sobolev constants come from `sob_le` with rational witnesses (ℓ = 0.40546 ≤ ln 1.5 by `ell1_ge`). The final sums are exact `norm_num` checks.

**Exact pre-check** `z4a_pre.py` (sha 796f29c4…, output `z4a_pre.json` a1ccd065…), all pass. Relative room:

| check | room (rel) |
|---|---|
| AX300 | 3.0e-5 |
| AXcone, H3 part | 2.6e-3 |
| AXcone, increment | 3.9e-5 |
| AX490 | 1.9e-4 |
| AX640 | 4.7e-4 |
| AX700 | 4.0e-4 |

**Bridge** `axisAngles_τ₁`: from `HandOffId B P₁ …`, `HandOffWith`, `IsCDF`, `P₁.t ∈ I` it gives `AxisAngles (B.f B.τ₁)` via `Glue.f_τ₁_of_handOff`. This is the `hax` premise of the closure, Z4, Z5 and Z6.

The generic lemmas `v_window`, `unw_le`, `shellE_sub`, `v_inc` and `abs_le_amgm` are reusable for Z4's window Sobolev steps.

## Open
- `hfar` (G-1) needs Micah's decision: a hand-off hypothesis, or a derivation.
- Proofs of frameChange (Z0), mirror (Z5b), Z4, Z5 cone/far and Z6 are still to do.
