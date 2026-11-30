# V-1 sliver stage for fin13v4c (tag v4c_sliver), Nov 26, 2026

**Result: closed, with no literal changes.** On every sliver, every quantity that the Lean statements use is certified
at or below the value the statements use. That is 261 needed comparisons and 0 failures [cert]. The tightest margin is
×1.0000007 (c2 IR `d100_b` at x = 10.25). One absorption test fails (F1b psi3 level 0, see §3). The quantity still
closes through the additive bound, so it is information only.

The runs were done twice (`out/run_A`, `out/run_B`) and the outputs are byte-identical apart from timing
(`out/compare_runs.json`). Nothing outside this directory was written: a `find -newer` over `s1spec/`, `s1_tight/` and
`s1_cap/` shows only files written by other agents' Lean logs under `writeup/lean_wp/EI_L0`. No `__pycache__` was
created, because all runs used `-B` and `dont_write_bytecode`. No manifest, proof-tree file or Lean file was touched.

Labels: [cert] means python-flint arb with outward rounding. All numbers below are [cert] unless marked otherwise.

## 1. The mechanism and the sliver box

The σ-box certificates split the x-axis at breakpoints x0. The segment right of x0 starts at
`sa = sig_of_x(x0)`, the smallest double ≥ x0 + ST.hi, where ST = [−2.2490776515194, −2.2490776505755] is the tip
enclosure, of width 9.44e-10. Each box bounds the profile by `hstail.profile_bounds(sa)`, which is valid for σ ≥ sa.

For the true tip t, the points x ∈ [x0, sa − t) have σ < sa. So they are not certified by the right-hand segment. At an
interior breakpoint they are certified by the last box of the left-hand segment, but that box uses the left-hand
parameters (state box or table).

The **sliver box** is built in `sliver_common.sliver_box` as follows:
- It uses the certificate's own `make_box(slo, sa)`, with slo a double ≤ x0 + ST.lo (asserted in arb, and slo ≥ 8 = the tail base point).
- Its x-ball is then clipped to X = [x0, up(sa − ST)].
- Every true point x ∈ [x0, sa − t] has σ = x + t ∈ [slo, sa] and x ∈ X (asserted).
- The x-dependent parameters (state boxes e0, e1) are read at b.xa = x0. They are therefore the right-hand values.

On each sliver, the quantity is evaluated by the certificate's own per-box code:
- c2 and c3: an exec of the pinned script's prefix.
- int_garding, int_n3d and int_res3: an import of the pinned module.

Right ends are covered: for x1 = 16.25, 34.25 and 60, `sig_of_x(x1) − ST.hi ≥ x1` is asserted.

**Harness validation.**
- c2: the right-hand first box at every breakpoint and both α-levels was recomputed, and matches `c2_t3d_boxes.json` in A0, B0, B1, A1, EA1, EA0, kU, xa and xb, bit for bit (14 boxes).
- res3: the first box matches `v3_res_boxes_0.25.json[0]` bit for bit.

## 2. Which slivers matter

| certificate | consumer (Lean) | slivers needed | not needed, and why |
|---|---|---|---|
| `agent_int/v2/int_garding.py` → `v2_T4_P2_0.25.json` | MU1, MU2 (min over regions), E1, E0 (max) on [10.25, 60] | 10.25 | 16.25, 20, 30.25, 40: only the region tables change there; those slivers are inside the left box with the same parameters. Checked anyway (info): all OK |
| `v4cert/c2_t3d.py` → `c2_t3d.json` zone sups | `tables/0.00025/{IR,ZA,ZB}/sup/*` (also done at 1e-3) | IR@10.25, ZA@16.25, ZA@26 (\|w\| box 0.02 → 0.5), ZB@34.25 | ZA@20, ZA@30.25, ZB@40 are sub-tables only (info): all OK |
| `v4cert/c4_hardy.py` (per-box sups from `c2_t3d_boxes.json`) | hA0, HA0, hB0, HB0, hEA1, HEA1 on Z1 = [16.25, 57] | 16.25, 26 | 34.25: ZA and ZB are summed with the same box. C0Hb and Phi34 use x-boxes with σ ≥ x + TIPLO − 1e-9, so they are unaffected |
| `v4cert/c3_modx.py` → `c3_modx.json` | NP12, NAB, C0P, NP3, NH2 (ζ-norms on [10.25, 60]) | 10.25 | interior: the sum over boxes covers it |
| `agent_int/v3/int_n3d.py` → `int_constants_v3` R=60/F1a_* | F1a_C3W_deriv_zeta, F1a_C3W_level0_for_C4_functions | 10.25 | interior: covered |
| `agent_int/v3/int_res3.py` → `int_constants_v3` R=60/F1b_* | F1b_{psi3,h2}_residual_{level0,level1_zeta} | 10.25 | interior: covered |
| `c4switch/int_s2.py`, `int_s3.py` | psi/h2 r_half, C3 (half line, ρ) | none | the segments are in σ from σ = 8 exactly (`('s', 8.0)`, `sa = arb(ci)`). There is no x-breakpoint, so the mechanism does not occur |
| `c1_cut_sups.py`, `agent_coup/*`, `agent_sob/*`, `u3_strip_form.py` | — | none | they use x-boxes or analytic forms, not `make_segments` with x-breakpoints (R_K6, RC1; grep confirmed) |

**How an integral certificate covers its sliver.** Each term of the norm sum is len·W_up(x_lo)·ζ_sup²·v². The first box
has xa₁ ≤ x0 (asserted: 10.25, 16.249999999999996, 26.0). Its x-length therefore covers both the sliver and the box's
own true range. So the sliver is absorbed exactly when its integrand bound is at most the first box's:
- ζ_s·v_s ≤ ζ₁·v₁, or
- v_s ≤ v₁ when there is no ζ.

When absorption fails, the **additive** bound is used instead: N_new = up(√(N_stored² + L_s·W_up(x0)·ζ_s²·v_s²)), with
L_s ≤ 9.4397e-10 and W_up(10.25) = 8.8895e-5. N_new is then compared with the value used.

## 3. Results (worst key per row; all 261 needed rows are in `out/run_A/sliver_summary.json`)

| quantity | sliver | certified sliver bound | value used | margin |
|---|---|---|---|---|
| Gårding −μ1 (MU1) | x ∈ [10.25, 10.25+9.44e-10] | μ1 ≥ 0.1558759 | MU1 = 0.15552264661840653 | ×1.0023 |
| Gårding −μ2 (MU2) | same | μ2 ≥ 0.6558746 | 0.6555212977195294 | ×1.0005 |
| Gårding \|e1\| (E1) | same | 5.662692e-6 | 5.663177326198366e-6 | ×1.000086 |
| Gårding \|e0\| (E0) | same | 5.105730e-6 | 5.1067356920953e-6 | ×1.00020 |
| c2 2.5e-4 IR, 29 keys (worst `d100_b`) | 10.25, box 1e-3 | 1.69157124e-3 | 1.69157248e-3 | ×1.0000007 |
| c2 2.5e-4 ZA, 29 keys (worst `d100_b`) | 16.25, box 0.02/0.02 | 7.887302e-6 | 7.888224e-6 | ×1.00012 |
| c2 2.5e-4 ZA, 29 keys (worst `d300`) | 26, box 0.5/0.02 | 3.021857 | 3.026756 | ×1.0016 |
| c2 2.5e-4 ZB, 29 keys (worst `d100_b`) | 34.25, box 0.5/0.02 | 4.203469e-6 | 4.203762e-6 | ×1.00007 |
| c2 1e-3 IR / ZA@16.25 / ZA@26 / ZB (worst) | as above | — | — | ×1.000011 / ×1.00038 / ×1.013 / ×1.0003 |
| c4_hardy integrands A0, B0, EA1 (worst B0), 2.5e-4 | 16.25 | 9.002514e-9 | first ZA box 9.021056e-9 | ×1.0021 (absorbed) |
| same, 2.5e-4 | 26 (box 0.5) | 1.393303e-15 | box #390 1.395175e-15 | ×1.0013 (absorbed) |
| same, 1e-3 | 16.25 / 26 | — | — | ×1.0026 / ×1.0017 (absorbed) |
| c3_modx ζ·{psi1p, psi2p, psi3p, h2p, A1p, B1p, c0p} | 10.25 | ζ_s = 2.1e-38 | first box ζ₁ = 2.7e-10 | ≥ ×1.25e28 (absorbed) |
| F1a_C3W_level0_for_C4_functions (bestv) | 10.25 | 12.701567 | first box 12.711105 | ×1.00075 (absorbed) |
| F1a_C3W_deriv_zeta | 10.25 | 1.44e-37 | 1.14e-10 | ×7.9e26 (absorbed) |
| F1b_psi3_residual_level0 | 10.25 | N_new = 1.2427950103e-8 | 1.243e-8 (= Lean raw) | ×1.00016 (additive) |
| F1b_h2_residual_level0 | 10.25 | 4.0278459815e-8 | 4.028e-8 | ×1.000038 (additive) |
| F1b_psi3 / h2 residual_level1_zeta | 10.25 | 2.70085688e-8 / 1.15538296e-7 | 2.701e-8 / 1.156e-7 | ×1.000053 / ×1.00053 (additive; also absorbed) |

**The one absorption failure (information only).** For F1b psi3 at level 0, the sliver integrand 3.68233e-7 is larger
than the first box's 3.68021e-7. The bound at the box centre comes from the tail-state radius, which grows as σ
decreases. The additive row above closes it: the term is 1.14e-26 against N² = 1.5e-16, and the value used carries
collate_v3's 4-digit rounding.

**Lean literals.** Every comparison is made against the **raw** pinned value, or against the 4-digit `int_constants_v3`
value where the Lean tag gives that as raw. Literals tagged `dir=up` are ≥ raw, and MU1/MU2 (`dir=down`) are ≤ raw;
numerics_table shows 0 FAIL. So no Lean literal changes.

## 4. Files (sha256)

Code:
- `sliver_common.py` 619256b8…
- `sliver.py` 4d1ff130…
- `compare_runs.py` 1bcfc228…
- `run_all.sh` 65fd7d6f…

Outputs in `out/run_A/` (run_B is identical apart from timing; normalised hashes are in `out/compare_runs.json`):
- `garding.json` 00581f26…
- `c2.json` bd7583db…
- `c3.json` 08e49f0d…
- `n3d.json` 69bdfe66…
- `res3.json` fe22b15e…
- `sliver_summary.json` 80582460…

Logs are in `logs/`. Each child has an args block with argv, env, versions, the manifest_v38 hash (be909bbf…, asserted),
and the sha256 of every input and every loaded module from /home/claude.

**How inputs are pinned.** Each input was asserted against every pin found:
- manifest_v38 stage entries;
- `constants_v4.json` args.inputs (constants_v4 is pinned in manifest_v38, stage 21);
- the args.inputs of c2_t3d, c3_modx and c4_hardy;
- `SHA256SUMS_v4c`.

**Unpinned.** These five transitively imported modules have no pin anywhere I checked. The original certificates import
them too and also do not list them:
- `s1_cap/gen_input.py`
- `s1_tight/laplace.py`
- `s1_tight/tail2.py`
- `s1spec/cap/gen_evans.py`
- `step3/gen_hs2.py`

Their hashes are recorded in the args blocks. A future manifest stage should pin them.

Runtime per run is about 70 s, with peak RSS 214 MB (c2), nice 19, one process at a time.

## 5. Lines to add later (not done here)

**Manifest.** Add a future stage `v4c_sliver` to the next step-4 manifest (after v38):
- cwd `/home/claude/s1spec/step3nl_v4c_sliver`;
- cmd `./run_all.sh`;
- inputs: the four scripts plus the args.inputs of each child;
- outputs: `out/run_A/*.json` and `out/compare_runs.json`;
- check: `sliver_summary.json` `all_needed_ok == true` and `n_needed_fail == 0`;
- pin the five unpinned modules listed in §4 there too.

**Lean doc notes.** The V-1 notes (E-4) on NumW.MU1/MU2/E1/E0, CTables.IR/ZA/ZB, the EIS ZA_*/ZB_*/Hardy fields, and the
c3/F1a/F1b fields can be replaced by "slivers at the zone left ends certified by stage v4c_sliver
(`s1spec/step3nl_v4c_sliver/SLIVER_REPORT.md`)". No literal changes.

**Text** (ei_lemma / numbers_A, next text round): "The σ-box certificates start each segment at
σ = x0 + sup σ_tip. The slivers x ∈ [x0, x0 + 9.44·10⁻¹⁰) at x0 = 10.25, 16.25, 26, 34.25 (and the region left ends of
the Gårding table) are certified separately with the right-hand parameters (stage v4c_sliver). All values used are
unchanged."

**Records.**
- RECORDS_ERRATA: V-1 closed; reference R_K6 V-1 and RC1 §2.4.
- The sub-region tables of c2 and Gårding at 20, 30.25 and 40 are also covered (info rows), in case a later consumer reads them.
