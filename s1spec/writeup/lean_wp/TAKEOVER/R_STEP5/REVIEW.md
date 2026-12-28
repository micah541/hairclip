# R_STEP5: Independent Adversarial Review of `P1X`, `P2`, `P2K`, `P2B`, `P2T`, `P2A`, `Redux`, and `Main/Final` (Dec 25, 2026)

Reviewer: Antigravity (`Carbon High`).
Labels: `[Lean]` compiled & kernel-checked, `[cert]` outward-rounded `arb` / exact rational arithmetic, `[read]` line-by-line source audit.
Status reminder (`NEXT_STEPS.md`): **The proof is not finished; do not call it closed.** See §4 for all open items and cross-review requirements.

---

## 1. Provenance Split & Cross-Model Independence

To preserve strict author/reviewer separation (`NEXT_STEPS.md` Step 5.2, *"Independent adversarial review, by a model that did not write the files"*):

### Group A — Authored solely by Claude Code; independently reviewed here with zero edits by Antigravity (68 Lean files)
- **`L/P1X/` (8 files):** `Jets.lean`, `Level0.lean`, `Level5.lean`, `Step.lean`, `Time.lean`, `Chain.lean`, `Sol.lean`, `Main.lean`.
- **`L/P2K/` (22 files):** `Weight.lean`, `Outer.lean`, `Raw.lean`, `T00.lean`–`T11.lean`, `Pieces.lean`, `Defs.lean`, `Glue.lean`, `Main.lean`, `Spline.lean`, `Base.lean`, `Plug.lean`, `All.lean`.
- **`L/P2B/` (4 files):** `Family.lean`, `Time.lean`, `Slab.lean`, `Inst.lean`.
- **`L/P2T/` (10 files):** `Jets.lean`, `Tube.lean`, `Cyl.lean`, `FlowArc.lean`, `UJets.lean`, `Ray.lean`, `Frame.lean`, `Cert.lean`, `Assemble.lean`, `Norms.lean` (`P2T/Draft.lean` is untracked scratch and excluded from all imports and commits).
- **`L/Redux/` (15 files):** `All.lean`, `Taylor.lean`, `Multi.lean`, `StepFn.lean`, `Envelope.lean`, `ChiDeriv.lean`, `Quot.lean`, `Env.lean`, `WeightTail.lean`, `CellsSplit.lean`, `Fields.lean`, `CubicCore.lean`, `Cubic.lean`, `LamSmooth.lean`, `LamFields.lean` (plus `ExportRun.lean`, `ExportSurvey1.lean` meta survey files).
- **`L/P2/` (19 unedited files):** `Defs.lean`, `Energy.lean`, `Coer.lean`, `Level0.lean`, `Zone.lean`, `ZoneBound.lean`, `Fixed0.lean`, `Cutoff.lean`, `TimeDer.lean`, `Slab0.lean`, `Time4.lean`, `Sup.lean`, `Boot.lean`, `Close.lean`, `Close2.lean`, `Clock.lean`, `Feedback.lean`, `Assemble.lean`, `Final.lean`.
- **`L/P2A/` (1 unedited file):** `Gauge.lean`.

### Group B — Edited or created by Antigravity during Steps 1, 2, and 5 (**flagged for cross-model review by Claude Code**)
No file in Group B should be treated as having an independent review until Claude Code audits Antigravity's edits:
1. **Step 1 constant/form updates (5 files):**
   - `L/P2/{Arith4,FourPt,Slab4,BootAt}.lean`: moved two derivatives off `gx` (`gx' = ‖σ² z⁴ (x θ̃⁽⁵⁾ + 4 θ̃⁽⁴⁾)‖_w`, `α/2 + η4/2 ≤ m`, `Kf * kF + (g0 * gx')² / (2 * η4) ≤ Cc / 2`), plus 1-line elaboration fixes (`tot4 (T := C.m * N4 ^ 2)`, `add_le_add`, `show Qf (kOf th) x = ... from rfl`).
   - `L/P2A/BaseCert.lean` & `L/P2A/Assembly.lean`: updated frozen constants (`nA0 = 1.1e-12`, `nA4 = 1.4e-6`, `nW = 5e-5`, `nde = 3.5e-14`, `nCc = 4.8e10`, `nΦ4 = 7e-15`, `nY0 = 1.0302e-24`, `nD0 = 1e-27`, `nD4 = 2e-15`), `finWt` to `P2.WtN 1.61 2.29 5.4`, and `final_norms` end-interpolation parameter to `A4 = 1.35e-6`.
2. **Step 2 compile-only proof fixes (7 files, theorem statements unchanged except non-shadowing binder renames in `JointCert`):**
   - `L/P2/Flow.lean`, `L/P2/Window.lean`, `L/P2/Joint.lean`, `L/P2T/Link.lean`, `L/P2A/Rhs.lean`, `L/P2A/Start.lean`, `L/P2A/Run.lean` (recompiled unmodified against `BaseCert`).
3. **Meta/Aggregator/Top-level join files (3 files):**
   - `L/Redux/Export.lean` (meta command `#export_premise`: wrapped non-structure leaf fallback in `try ... catch`; never imported by proof modules).
   - `L/Main/Final.lean` (`hairclip_blowupF3SP`, `hairclip_blowup_finite`) and `L/All18.lean` (light aggregator).

---

## 2. Unit-by-Unit Mathematical & Statement Audit

### 2.1 `L/P1X/` — Early Phase (`enclosure_of_data : P1Data ... → Cert4Split.EnclosureCert`)
- **Conclusion fidelity `[read + Lean]`:** `P1X/Main.lean:88` proves the exact committed `Cert4Split.EnclosureCert` of `Cert4Split/Statements.lean` (no local redefinition). `P1Sol` is imported directly from `Cert4Split/Statements.lean`.
- **Finiteness of `P1Data` `[read]`:** Every clause quantifies only over finite indices `i < n`, compact space/time intervals `x ∈ [0, π]`, `σ ∈ [t_i, t_{i+1}]`, or `ℝ⁵` quadratic-form vectors `(y, v)` in `Rate.form`. No unknown flow trajectory or function space is quantified over in `P1Data`.
- **Key analytic steps verified `[read]`:**
  1. *Closing root localization (`Main.lean:103-110`):* Combines `|closureInt β| ≤ e`, `slope ≥ 3/2`, and `b2_hi_q - b2_lo_q ≤ 1/8` via `C1.b2_loc` to obtain `|b2 - β| ≤ e`, then transfers `u(0) - c_0(0)` at levels `0` and `5` using `‖a sin(2x)‖_{L²(0,π)} ≤ 2|a|` and `‖32 a cos(2x)‖_{L²(0,π)} ≤ 64|a|` (`nm_sin`, `th0_diff`, `th0_diff5`).
  2. *Level-0 identity & Riccati rate (`Level0.lean`):* Integration by parts (`level0_id`) uses oddness/periodicity (`PEnd z`, `KEnd k`) so boundary terms at `0` and `π` vanish rigorously. `lin_le` integrates `G(x) = ∫_0^x g + yᵀ P y` across cells `[t_c, t_{c+1}]` using `antitoneOn_of_deriv_nonpos` on open interiors `Ioo` plus `ContinuousOn G (Icc 0 π)`, discharging `Y_0(0) = Y_3(0) = 0` and `Y_0(π) = 0`, `Y_3(π) = ∫_0^π Z = 0` (`Zp_mean`).
  3. *Level-5 barrier (`Level5.lean`, `Step.lean`, `Chain.lean`):* Log-convexity on odd sine/cosine jets (`logconv`) + strict barrier inequalities `Q0 < Q1`, `L⁵ A1 < Q1`, `2 r3 < L² Q1` close via a first-touch contradiction argument on compact `[a, b]` without needing a level-5 Grönwall constant.
  4. *Symmetry extension & length formula (`Main.lean:168-265`):* Bounds proved on `[0, π]` extend to all `α ∈ ℝ` via `Periodic (2π)` and even/odd parity (`iD_red`). Length evolution `L(σ) = L0 * exp(-∫_0^σ mm)` comes from `Sol.L_formula` and is bracketed at `sigma96_q` by `mean`, `w2`, `dm`, `len_lo`, `len_hi`.
- **Division/junk audit `[read]`:** `ε = 1/1024 > 0` (`he`), `L > 0`, `Λ > 0`, `Q1 > 0`, `π > 0` are all guarded positive before division or `exp`/`log`. No junk-division loophole exists.

### 2.2 `L/P2K/` & `L/P2B/` — Concrete Base Splines, Time Regularity, and Coercivity (`CoerCert`)
- **Piece coverage & table checks `[Lean]`:** `P2K/Defs.lean` proves `tabs_ok`, `pieces_ok`, and `chain_ok` by `decide +kernel` (no `native_decide`), establishing `pieces_cover` for every slab `i ∈ {2..180}` and every `s ∈ [-1, 1]`.
- **Weight & outer Schur reduction `[read]`:** `P2K/Weight.lean` defines `rW, phW, ph1W` via hinge primitives, proving exact closed form `∫_0^{16} phW = -5222/640`, `rW(x)⁴ x⁵ = exp(-5222/320) * 16⁵` for `x ≥ 16`, and `w(x) x² √x ≤ 0.293` (`w_outer_le`) in pure Lean arithmetic. `P2K/Outer.lean` (`quad4`, `budA..budS`) and `P2K/Main.lean` reduce the `4 × 4` matrix PSD condition on `[35, X]` to the 5 scalar inequalities of `OutCert`.
- **Base regularity (`P2B/{Family,Time,Slab,Inst}.lean`) `[read]`:** `SlabData.treg` constructs `P2.BaseSlab` directly from finite polynomial/spline formulas (`P2K/Spline.lean`, `P2K/Base.lean`) whenever `tk 0 = 0`, `s ∈ SlabData.good D` (positive knot spacings), and `1.9 l(s) ≤ X ≤ 2 l(s)`. In particular, `thT` is defined via `deriv` in `s` scaled by `2 / dt0`, so `BaseSlab.der` is a theorem rather than an extra certificate premise, and `jet6` holds everywhere on `Ioo 0 X` as a right derivative (`HasDerivWithinAt ... (Ioi x) x`) across element knots.

### 2.3 `L/P2/` — Late-Phase Energy, Bootstrap, Scale-Clock ODE, and Slab Assembly
- **Operator & cut-off identities `[read]`:** `Defs.errEq` (`KC1`), `Energy.static_form` (`KC2`, using right derivatives of `W1` via `integral_eq_sub_of_hasDeriv_right_of_le`), `Coer.coer_of_tables` (`KC4`), `Coer.form_cut_point`, `Coer.moving_nonpos` (moving cut-off transport cancellation), and `Coer.feedback_split` (`K = 8 < K' = 10`, factor `K K' / (K' - K) = 40`) match the PDE `θ_τ = -θ⁗ - c x θ' - θ'² θ'' + θ' ∫_0^x θ''²` without omitted boundary terms (`u(0) = u''(0) = 0`, `z(X) = z'(X) = 0`).
- **Reflected zone & level-4 coupling `[read]`:** `ZoneBound.lean` bounds `[1.02 l, 1.9 l]` norms by reflected `[0.1 l, 0.98 l]` norms plus `Λ²` (`Λ = √w(l) (μ + 1000 d_e)`). At level 4 (`FourPt`, `Slab4`, `Time4`, `BootAt`), the `(x θ̃''')` transport derivative is integrated by parts twice so `gx'` requires `‖σ² z⁴ (x θ̃⁽⁵⁾ + 4 θ̃⁽⁴⁾)‖_w` (bounded by `C1`'s `qF ≤ 2.5`) and `η4 / 2` is absorbed into the damping reserve `α/2 + η4/2 = 0.04 + 0.05 = 0.09 ≤ m = 0.17`.
- **Piecewise Grönwall & ODE continuation `[read]`:** `Close.lean` and `Close2.lean` prove first-touch bootstrap closure across `n` slabs with jump allowances `2 A0 D0 + D0²` and `2 A4 D4 + D4²` (`Joint.lean`). `Clock.clock_slabs` uses `Mathlib.Analysis.ODE.PicardLindelof` on clamped boxes `[t0, T'] × [m, M]` together with the a priori log-scale bound `|log(λ/λ̃)| ≤ 1` to establish the exact dichotomy: either `(tc, lam)` reaches the final slab time with `tc < T`, or `tc` reaches every `T' < T` before the final slab time.

### 2.4 `L/P2T/` & `L/P2A/` — Hand-Off Transfer and Late-Phase Assembly (`cert4P2_of_base`)
- **Orientation & gauge bridge `[read]`:** `Flow.lean` uses `scJ γ π t λ` (tangent `+i` at `π`, `scJ 0 0 = 0`), whereas the base `SlabData` and `P2T` arm use the negated orientation `θ = -scJ` (`armJ γ t l j = -scJ γ π t l j - (if j = 0 then π/2 else 0)`). `P2A/Rhs.flowSlab_neg` and `P2T/Link.armJ_sub` verify that `angRHS` is odd (`-angRHS θ = angRHS (-θ)`) and `armJ j - ft j = (-scJ j) - th 1 j`, so the sign flip cancels identically with zero discrepancy.
- **Existence of charts & Banach frame (`P2T`) `[read]`:** `IsTipChart` (`Tube.lemmaT_sym`), `IsRayChart` (`Ray.ray_part`), cylindrical `OData`/`K4` arcs (`Cyl.cyl_part`), and the 3-parameter frame root `q ∈ B(q₀, R)` (`Frame.frame_exists` via `ContractingWith (1/2)`) are all **constructed** in Lean from `Near` + `TipCert`/`RayCert`/`CylCert`. The amended `L²` ray condition for `j = 3` (`Ray.shell_mink`, `Assemble.ray_h3`) cleanly produces the exact `H3` field required by `Step3`.
- **Dichotomy & second alternative (`P2A/Assembly.lean`) `[read + Lean]`:**
  - *Branch 1 (reaches `τ = tg 179`):* `run` delivers `N₀² ≤ nY0 ≤ nA0²` and `N₄² ≤ Z0_lean ≤ (1.35e-6)²`; `final_norms` re-applies `P2.sup_bounds` with `finWt` (`WtN 1.61 2.29 5.4`) to bound `‖u^{(a)}‖_{w σ^a} ≤ nF a` (`a = 0..4`); `scale_le` bounds `λ(tg 179) ≤ (D 180).lam 1 * (1 + 1e-9) ≤ lmaxF`; `P2T.cert4P2_of_energy` yields the first branch of `Cert4P2 S1Ex.S1 Main.DF3`.
  - *Branch 2 (blows up before `tg 179`):* For every `t ∈ [ts, T)`, `clock_le` bounds `t - ts ≤ 8.075e-6` (`≤ dtP2_q = 1e-4`), hence `T ≤ ts + dtP2_q`; and `energy_good` (`P2.energy_le` with `|θ'| ≤ 10`, `2 l ≤ 742000`, `λ ≥ 6e-5`) gives a uniform upper bound `C` on `bendingEnergy (γ t)` for all `t ∈ [ts, T)`, discharging the second branch of `Cert4P2` (which `Cert4Split` rules out by maximal-time blow-up of bending energy).

### 2.5 `L/Redux/` — Elimination of Hand Reductions in Step 3/4 Premises
- All 14 proof modules in `Redux/All.lean` were read line-by-line (`Taylor`, `Multi`, `StepFn`, `Envelope`, `ChiDeriv`, `Quot`, `Env`, `WeightTail`, `CellsSplit`, `Fields`, `CubicCore`, `Cubic`, `LamSmooth`, `LamFields`).
- Every theorem is sound, uses zero unproved assumptions, and handles measurability/integrability on `Ioc a b` off finite exceptional sets `Bad S B Bf` (`Finset.countable_toSet.ae_notMem`) without hidden smoothness assumptions at spline/cutoff knots.
- Note on wiring status: `Redux/All.lean` is currently a verified library of reduction theorems (`drift_of_max`, `alin_of_deriv`, `cdr_of_deriv`, `mstrip_of_deriv`, `ra2_of_quot`, `rb2_of_quot`, `c3s_of_partials`, `cf_of_partials`, `lin_of_cells`, `sl_of_cells`, `off_of_cells`, `ramp_chi_of_cells`, `remL1_of_cells`, `cellsCert_of_N`, `strip_of_num`, `int_W_em2s_of`, `qD_of`); `Main/Final.lean` still takes `Main.Cert1F`, `Main.Cert2FS`, `Main.Cert3_PointwiseTablesLM` as premises pending Step 6 (`cf_of_partials` cell-by-cell version and premise exporter).

---

## 3. Issues Caught & Fixed During Steps 1–4

1. **`BaseCert.finWt` weight slope `s3 = 3.2` was false for integer-cutoff `P2.WtN` (Critical — Fixed in Step 1):**
   `P2.WtN.s3` tests `|(w σ³ z⁴)'| ≤ s3 w σ^{5/2} z³`, whose true supremum on slab 180 (`s = 1`) is `5.3803` (`CERTS_v3` `3.2` was for fractional `Z^{2+3a/2}`). Fixed `BaseCert.finWt` to `P2.WtN 1.61 2.29 5.4` (certified by `P2CERT/out/w4.json`) and set `A4 = 1.35e-6` in `Assembly.final_norms` (`Z0_lean = 1.782213e-12 = (1.3350e-6)² ≤ (1.35e-6)²`), preserving `BaseCert.nF` unchanged.
2. **`c6err.py` / `c6cyl.py` mismatch with `BaseCert.nF` and `BaseCert.nW` (Important — Fixed in Step 3):**
   `c6err.py` previously computed `UU` from unrounded `best_r` balls (~`1e-6` smaller than the 6-digit rounded `BaseCert.nF`) and `c6cyl.py:42` tested `1e-7` instead of `BaseCert.nW = 5e-5`. Updated both to exact `BaseCert.nF` and `BaseCert.nW`, reran `c6tip`, `c6ray`, `c6cyl`, `c4l` twice byte-identically + negatives, and passed `check.py` (`bad = []`).
3. **`leaneval.py` recursion depth & `c1.py:113` NaN guard (Fixed in Step 3):**
   Raised recursion limit in `leaneval.py` so `lean_link.py` completed all 179 slabs `2..180` (`ok: true` on all 179 rows; `link_neg1..5` all rejected), and added `fin(v)` in `c1.py:113` (`R_P2CERT` F-2(b)).
4. **`P1X` non-finite ball holes, `closure` quadrature `N`, and slab-0 memory spike (Fixed in Step 4):**
   Added `fin()` checks across `P1X/scripts/{base,cert,core2}.py` (verified by 48-case `test_f1_nan.py`), updated `drive.py` `write_init_record` to `N = 32768, prec = 512` and initial `h = 5e-14`, and made `core2.residual3` evaluate Lobatto nodes row-by-row instead of materializing two `(n+1) × M` Python `arb` lists simultaneously.

---

## 4. Build, Axiom, Token-Equivalence & Hygiene Verification

@@BUILD_AND_SCANS@@

---

## 5. What Remains Open (Do NOT Call the Proof Closed)

1. **15–22 h `P1X` full integration run (`NEXT_STEPS.md` Step 4):** `P1X.P1Data` (`P1X.P1Cert`) has been tested on the gate slabs and on the true chain from `Γ₀`, and checked by `T/R_P1X/scripts/check_p1data.py`, **but the full 0 → `sigma96_q` dataset does not exist yet** and awaits Micah's explicit approval before starting.
2. **Cross-model review of Group B files (`NEXT_STEPS.md` Step 5.2):** The 15 files edited or created by Antigravity (listed in §1 Group B) must be reviewed by Claude Code so every Lean file has an independent non-author review.
3. **Step 6 smaller open items (`NEXT_STEPS.md` lines 62–67):**
   - `S1` Newton refinement step (`chain.py` mean-value ODE step outside Lean; recommended finer `S1Ex` run after 1 h Python test).
   - `S1` CAPD table hull-column widening (`+1e-7`) across the remaining 12 `H1` points, `h1dt`, `win`, `clam`, and `v33` programs in the next pinned Step 4 rerun.
   - Cell-by-cell version of `Redux.cf_of_partials` and full premise-field exporter wiring `Redux` into `Cert1F`/`Cert2FS`/`Cert3`.
   - Pinning post-v44 stages (`End96Data`, `e96`, `dtP2_q`, `P2CERT`, `P1X`), second-kernel replay, and paper/docstring sync.
