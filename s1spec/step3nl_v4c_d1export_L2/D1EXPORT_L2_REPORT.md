# d1_export_L2 stage (tag v4c_d1export_L2): report

27 Nov 2026. Approved by Micah (relayed). Spec: `writeup/lean_wp/WP23b_DESIGN/DESIGN_L2.md` §1–§4. Everything is in this directory; nothing outside it was written (checked with `find -newer .t0`). No Lean file was touched. This does not close (D1) or step 3.

Labels: [cert] = arb (python-flint) with outward rounding; [est] = estimate.

## 0. Verdict

- **U0 gate (G0′): PASS.** The tree is Lean-shaped: the exported coefficient lists, 14-digit outward literals, a prec-45 tree, and Mathlib's d9 enclosure of ln 2. All 10 level-2 targets pass within the 1e-9 pad, and so do the level-2 checks and zones. No target and no `SAlit` value was changed.
- **E: 67 level-2 Num fields certified** [cert] in `out/d1_export_L2.json` (sha 752798be…).
  - The replay v4 (the same tree with every field read from the export) passes all targets.
  - Every run was done twice and is byte-identical.
  - All 67 `@cert` tags resolve with numerics_table's reader.
- **New chain finding (rigor, at level 2): see §4.1.** It touches no `SAlit` target.

## 1. U0: level-2 targets (room as a fraction of the 1e-9 pad)

| target | d9 ln 2 (export) | d16 ln 2 |
|---|---|---|
| gp2 ≥ | 0.9906 | 1.0058 |
| **Dsrc2 ≤** | **0.8121** | 0.9894 |
| Ds2 ≤ | 0.9918 | 0.9944 |
| F2_2 ≤ | 1.0013 | 1.0013 |
| G20 ≤ | 1.0027 | 1.0027 |
| G21 ≤ | 1.0073 | 1.0073 |
| kap20 ≤ | 1.0001 | 1.0001 |
| kap21 ≤ | 1.0020 | 1.0020 |
| kap22 ≤ | 1.0042 | 1.0042 |

- **Other checks:**
  - D_window_const2 ≤ Dsrc2, room 9.1e-4 (relative);
  - retained core fraction ≥ r₂ = 1/1000: lower end 0.001000999;
  - outer reserve used 0.2495639 ≤ 1/4;
  - Lean `dR2 + chiR2` ≥ the chain's `sup_ramp[2]`.
- **Levels 0 and 1** of the re-run assembly are identical to the base replay.
- **ln 2:**
  - Level-2 rounding (literals and coefficient lists) moves Dsrc2 from 0.8192 (design) to 0.8121. It still passes with d9.
  - The 16-digit enclosure d16 = [0.6931471805599453, 0.6931471805599454] restores the room to 0.9894.
  - d16 is provable from Mathlib `Real.abs_log_sub_add_sum_range_le` with x = 1/2 and **n = 55** (log 2 ∈ [S₅₅, S₅₅ + 2⁻⁵⁵], checked in exact rationals). n = 50 is not enough for d16. Mathlib's own d9/d10 proof uses n = 34.
  - Width 9e-13 (n = 40) would cost about 3e-4 of the pad [est, scaled linearly from d9].
  - The export uses d9: it passes, and Lean needs nothing new for it. d16 is optional extra room.

## 2. Fields (67): `out/d1_export_L2.json`

| family | n | content |
|---|---|---|
| F1 | 24 | sup\|dᵏa\|, sup\|dᵏb\| for k = 4, 5, 6 on the 4 boxes. Level 2 uses At orders up to 6 (Leibniz u ≤ 2). Orders ≤ 3 are the level-0/1 literals. |
| F2 ramp | 25 | `q` (0,0), (1,1), (2,1), (2,2); `topY` ×2; `top2` ×2; class (2,2) data ×2; (2,3) data ×5; (2,4) data ×2 and young ×2; (2,2,2) `sup_w` ×2 (pairs, top); (2,2,3) `sup_dw` ×4 (a1/b0 × pairs/top) |
| F2 aux | 3 | `infl_tab(2)` M = 1, 2; `C_eta` (enters S33d = W33·C_eta/3·Φ) |
| F3 | 1 | [250,350] z₃² coefficient on the segment route with the six halves. **5170.2821039294** on 512 cells; Ỹ_O = 8036.3070959966; room 0.554 |
| F4 outer | 13 | T2 `sup_w` ×3; T3 (2,4) `sup_w²/Θ`; (2,3) K; T6 K; T7 K′ ×2; sups e1, e²/θ*, θQ, θ″; HS |
| F6 | 1 | Feps2_2 |

- **Format** (as level 0/1):
  - each field has `function` text, its Lean `comps` list (merged per basis function, 14-digit outward), `comps_sha256`, `raw`, `lit` (14-digit ≥ raw), `arb_ball`, a regression against the chain and a `cert_tag`;
  - basis functions keep ln 2 and π symbolic (exact in arb).
- **F3 form:**
  - Y(t) = Σ_{s=a,b} (A_s + Af_s/ln2)χ_s + (B_s + Bf_s/ln2)√χ_s q + (C_s + Cf_s/ln2)q². Level 2 adds Bf and Cf, from the S33 ramp foot on side a.
  - It is checked against the direct cell function at 5 test points (decomposition) and at 201 points (relative difference 2e-14 to 5e-11, always ≥).
  - The maximum over 2001 points is 5085.03, so the 512-cell cover is about 1.7 % loose.
- **Regressions:**
  - ramp and outer: chain ≤ raw ≤ chain·(1 + 3e-13), except `q/2/1` and `q/2/2` at 1.3e-11 and 1.4e-11 (the d9 ln 2 enters through the foot);
  - same-code fields (F1, HS, C_eta, sups) match exactly; sup_thetaQ differs by 1.4e-17;
  - Feps2_2 matches to its 15-digit print.
- **Lean-mode choices** (all in `tree.model`):
  - B_c on O = 724999/500000. The chain's 29/20 equals the available fraction exactly, so the replay steps just below it.
  - B_c on the segment = the chain's 1523979/10⁶; core 1688999/10⁶; ramp 137/100.
  - The O-plateau μ's are exact rational points.
  - Outer T2 μ, T3 δ, and the chain μ = 94274/748845 and δ_T5 = 4807603/5·10¹¹ are the chain's own rationals.
  - Yc and plateau₁ are Lean's own values (1e-12 above), because the d9 foot widening exceeds the chain's points. plateau_O is the chain point.
- **True reading:** inherited from the base replay. That means RHO·(1 + 4.8e-12), the sliver G on the restricted Lean domain, and the ramp weight W(y + 2.2490776515), as at levels 0 and 1.

## 3. Zones at level 2 (Lean, one-cell crude routes, single rational B_c)

| zone | z₃² coefficient vs Ỹ | rate ratio (≤ 1) | B_c |
|---|---|---|---|
| [40,50] rise | ≤ Yc | 0.431 | 844499/500000 |
| [50,60] S33 rise | 792.28 ≤ 858.13 | 0.165 | 382897/250000 |
| [175,250] rise | ok | 0.095 | 761989/500000 |
| [250,350] segment + halves | crude 8070.74 **> 8036.31** → **F3 field** 5170.28 ✓ | 0.0243 | 276589/200000 (avail 1.38295; z₄ half ≤ 0.00195 a_s) |
| (60,175] plateau | ok | 0.127 | |
| O | Y_O/Ỹ_O = 0.864 | 0.0089 | |

So the [50,60] zone needs no field. The [250,350] zone needs exactly the one F3 field.

## 4. Findings

### 4.1 Chain bug: `weights_t2.alloc`, S33 products (level ≥ 2 only)

- **What happens** [cert, demonstrated]:
  - `prod(Q_(3,2), …)` and `prod(Q_(1,2), …)` multiply sympy Rationals by arb balls.
  - sympy returns a 15-digit sympy `Float` of the ball's **midpoint**. The radius is dropped.
  - arb then reads that `Float` as an exact decimal.
- **On point data** (core, seg and O plateaus, Ĝ_core, the O foot) the error is only a rounding of about 1e-16 relative, not outward [est].
- **On t-cell balls the zone values are not enclosures.** Chain mode, the chain's own 64 cells (`tools/diag_alloc_float.py`):
  - [250,350], chain route without halves: 8036.307 as coded, **8814.16 with arb**. That is above Ỹ_O. So the chain's level-2 certification of this zone is invalid on this count too, besides the halves of DESIGN_L2 §1.
  - [50,60]: 765.75 → 772.82, still ≤ plateau₁ 858.13.
- **Consequences:**
  - No `SAlit` value is affected: on the Lean route plateau_O stands through the certified F3 field.
  - Levels 0 and 1 are unaffected (S33 = 0).
  - WP23b `l2_kill.py` uses the same `alloc`, so its values are not full cell enclosures (512 cells: 5131.72 there vs 5170.28 certified here). Its conclusion, that the zone fits, is unchanged.
- **Fix here:** `alloc_arb`, the same code with the two constants as arb, used for all of level 2.
- **Chain fix** at the next touch: `A(Q_(3,2))`, `A(Q_(1,2))` in `weights_t2.py:114–115`, plus an assert on the arb type.

### 4.2 Side check: `outer_L2.py` (`tools/audit_outer_L2.py`)

- **No omission of the R_L1 F-2 kind.** Every class weight (the cutoff part, m ≥ 1) vanishes off O = [350,700]: rem_m of a constant is 0, checked symbolically. So do θ*, e, ρ, h_f and h_s. All are bounded with O data and the O box.
- T4 and T7 have no boundary term at 350 (asserted, D[m,q](0) = 0).
- **Point term at 350 [cert].** The Lemma P(i) term from the top-pair and (2,3) integrations by parts has \|coefficient\| ≤ **5.763e-9 per z₂(350)²**: 3.84e-9 from the top pair and 1.92e-9 from (2,3). These are jet-free |co| bounds; there are no jet monomials. The chain drops this term by its sign. That sign argument (design T-4 / risk 3) was not checked here.

## 5. Gaps / owed

- The six halves are a [hand] form (from DESIGN_L2 §1). S33Spec has to state them, and the review has to check them against the identities.
- Lean still has to prove, entry by entry, that the true coefficient ≤ the literal for every F2, F3 and F4 list (from F1 and Consts literals and d9). Not done here.
- The `lean_field` names (`NumRamp2.*`, `NumOuter2.*`, `NumFabL2.*`, `NumZone2.*`, `NumForc2.*`) are proposals.
- The level-0/1 export already holds F1 orders ≤ 3, HF, sup_rho, frm_tab, the sliver G and I_int; they are reused, not re-exported.
- **Pinning:**
  - 17 of the 42 inputs are pinned in manifest_v38 (be909bbf), each asserted equal to its pin. These are the chain outputs weights_t2/ramp_rep/outer_L2/asm_design/hjw/A_interface, arlib, assembly_rep, assembly_arb, r3_forcing.py, v36cfg, n1_chart, b0_dprof, f12_sliver(.json, _v38.py), lemmaS_F10p, cap_F10p.
  - Unpinned:
    - `ramp_rep.py`, `outer_L2.py`, `weights_t2.py`, `weights_rep.py`;
    - `weights_exact.py`/`.json`, `tables_exact.pkl`, `arbio.py`, the `base_ibp/lemmaS_*.py` set and `run_F1.py`;
    - `r3_forcing.json`;
    - the level-0/1 export and its replay;
    - `l2_kill.json`;
    - `SA/Consts.lean`, `SA/Defs.lean`, `SAD1/ChartTrue.lean`;
    - this stage.
  - The full list is in `out/d1_export_L2.json` under `pins`. Pinning is owed in a later manifest stage.

## 6. Run (one process, nice 19, peak 112 MB, about 11 s each)

```
cd /home/claude/s1spec/step3nl_v4c_d1export_L2
E="env PYTHONHASHSEED=0 PYTHONDONTWRITEBYTECODE=1 nice -n 19 python3 -B"; ulimit -v 800000
$E tools/l2tree.py --mode u0 [--ln2 d16]   # U0 gate -> out/u0/u0_<ln2>.json
$E tools/l2tree.py --mode export           # -> out/d1_export_L2.json (refuses unless every target, check and zone passes)
$E tools/l2tree.py --mode replay           # replay v4 from the export -> out/d1_tree_L2_v4.json
$E tools/audit_outer_L2.py; $E tools/diag_alloc_float.py; $E tools/tagcheck.py
```

- First-run copies are in `out/run1/`. The `logs/*_run{1,2}.log` pairs are identical apart from the maxrss line.
- `SHA256SUMS` covers the outputs and tools. `LOG.md` is the resumable log.
