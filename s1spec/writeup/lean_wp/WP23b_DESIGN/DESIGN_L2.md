# DESIGN_L2: Lean route for (D1) level 2 (`SA_level_atT SAlit 2`), WP-23b

27 Nov 2026. Design lead: Fable. No Lean compiled, no proof-tree or chain file edited; written only in
`lean_wp/WP23b_DESIGN/` (`tools/`, `out/`, `logs/`). Nothing here says (D1) or step 3 is closed.

Labels: [cert] = arb (python-flint, prec 200, outward), this unit's scripts; [replay] = chain tree rerun with Lean inputs
(prec 45 outward); [read] = read in the cited file; [hand] = my derivation, not machine-checked; [est] = estimate.
Paths: `C/` = `lemmaU/bulk/fix13_v37chain/t2_A/`; `H/` = `.../CWFlow/CWFlow/Hairclip/`; `X/` = `s1spec/step3nl_v4c_d1export/`.

## 0. Verdict

- **Kill check: PASS, on the segment-data route only.** The chain's own route (O data on side b of `[250,350]`) FAILS
  once the omitted halves are added. No `SAlit` number moves on the segment route. Design continues.
- Level-2 true-reading replay: all 10 level-2 targets pass; thinnest `Dsrc2` at 0.819 of the 1e-9 pad (d9 ln 2).
- `d1_export.json` has **no** level-2 field except shared ones. A new certified stage (~50 fields [est]) needs Micah's OK.
- Lean size [est]: 9–13k hand lines + ~2k generated, 30–45 agent-h incl. replay, export and reviews.

## 1. Kill check (R_L1 F-2 at level 2) — `tools/l2_kill.py`, `out/l2_kill.json`, `logs/l2_kill.log`

**Omission [read]:** `C/rigor/weights_t2.py:194–203` adds the base halves of the outer-foot splits of the P₂ identities to
`YCo` (O plateau) only; zone `[250,350]` (`:253`) uses `P2 = (dO, CO, None)`, so its cells have none of them. The norms
carry `φ₂ = χ_bΘ` on all of P₂ = [250,700]. At level 2 there are six such terms (level 1: one).

**Terms added on side b [hand]** (constants fixed at O, Lemma L(iii); `w`, `W_r`, `M₁` = data of the region used):
`Z₁/2·μ_r·χ·W_r²` → z_r² (r = 2, 3); `Z₁/4·μ_g((κ√χ+q)w)²` → z₃²; `(YC_O[3]+1)/2·χ·(M₁/Z₁)²` → z₃² (h_s);
`(YC_O[2]+1)/2·(√χ+q/κ)²(M₁/Z₁)²` → z₂² (h_s); `dl·χ·w²` → dissipation budget (z₄ half; on O paid by the reserve,
on `[250,350]` there is no reserve). Regression: at χ = 1, q = 0 with O data these reproduce the chain's `O.YC` and
`outer_foot_reserve` to < 1e-40 [cert].

**Result, level 2, z₃² coefficient on `[250,350]` vs Ỹ_O = 8036.3070960 (chain `plateau_O`) [cert, 4096 cells]:**

| side-b data | halves | sup coefficient | vs Ỹ_O |
|---|---|---|---|
| O (chain route) | no (as chain) | 7819.74 (64 cells: 8036.3071 = chain) | fits |
| **O (chain route)** | **yes** | **14687.55** (t ≈ 0.576) | **FAILS: ×1.828 above (+6651)** |
| segment (box_seg on [60,350]) | no | 3076.82 | fits |
| **segment (Lean route, as level 1)** | **yes** | **5090.87** (t ≈ 0.541) | **fits, room ×1.579** |

- 512 cells: segment+halves 5131.72 [cert]; 64 cells 5460.76 [cert]. Coarser single-cell bounds were not obtained
  (chain `alloc` returns NaN on very wide balls), so a crude no-field Lean bound is **unassessed** → plan one F3 field.
- Budget on the segment route [cert]: z₄ half ≤ 0.00196·a_s; min available fraction 1.523979 (= the chain's B_c there,
  attained at t = 0 where the half vanishes). Lean takes one rational B_c for the zone (e.g. 3/2).
- Rate check ε(y)Ĝ₂ₖ ≤ ε(28)Ĝᶜ₂ₖ with the halves, segment route [cert]: ratios ≤ 4.3e-4, 1.9e-4, 0.0220 (k = 0, 1, 2);
  z₂² coefficient sup 47436. Room ×45.
- Elsewhere: P₂ lives only on [250,700]; O plateau has the halves by construction (6945.06 ≤ Ỹ_O); `[175,250]` has
  χ_b = 0. No other zone is affected [read].
- Level 1 rerun with the same script [cert]: O+half 942.96 > 928.45 (R_L1: ≈ 941.6), segment+half 314.70 — agrees with R_L1.
- Consequence: Ỹ_O, `kap2k`, `G2k`, `gp2` **stand** via the segment route. The chain's certification of this zone at
  level 2 is invalid as coded (it would need Ỹ_O ≥ 14688, i.e. κᵒ₂₂ up by far more than the pad).
- Limits: (a) the form of the six halves is [hand]; the text (`lemmaS_A_v44.tex:265`) gives no formula on `[250,350]`.
  (b) Chain-data regression of the 64-cell zone sup agrees only to 7.4e-11 (wide-ball radius rounding; 512/4096-cell
  values unaffected). (c) Segment data on side b needs `box_seg` + U(350) ≤ 0.08, as at level 1.

## 2. Level-2 replay, true reading (R_CONV2 F-3) — `tools/l2_replay.py`, `out/l2_replay*.json`

Runs `X/d1_replay_v3.py` unmodified and reads level 2 of its `assemble()` result: Lean `Consts` literals, RHO =
(1+rhoR)(1+4.8e-12), restricted-domain sliver G (exported), exported infl/frm tables, **chain** level-2 weights and tables.

| target | room / 1e-9 pad, d9 ln 2 | d16 ln 2 | kapMix = 0 (diagnostic) |
|---|---|---|---|
| gp2 ≥ | 1.0062 | 1.0062 | 1.0062 |
| Dsrc2 ≤ | **0.8192** | 0.9896 | 0.8248 |
| Ds2 ≤ | 0.9939 | 0.9945 | 0.9988 |
| F2_2 ≤ | 1.0013 | 1.0013 | 1.0013 |
| G20, G21 (chain raw vs literal) | 1.0030, 1.0077 | | |
| kap20, kap21, kap22 (chain raw vs literal) | 1.0003, 1.0021, 1.0044 | | |
| D_window_const₂ ≤ Dsrc2 | 9.1e-4 (rel.) | | |

All PASS [replay]. The true-reading shift costs 5.6e-12 (Dsrc2), 4.9e-12 (Ds2). d9 ln 2 costs 1.7e-10 on Dsrc2
(through Φ and the foot). **Not modelled:** Lean coefficient lists and 14-digit literal rounding at level 2 (none exist
yet; at levels 0, 1 they cost ≤ 6e-12), the outer tree (κ rows are chain values), `sup_ramp[2]` as Lean `dR2+chiR2`.
A Lean-shaped replay is unit U0 below and remains the gate. Leaf pads `C0_2`/`C1_2` not re-read (inputs are SAlit).

## 3. Num fields

In `X/out/d1_export.json` and usable at level 2 [read]: F1 (a, b orders ≤ 3, 4 boxes), `frm_1..3`, sliver `G_0..3`,
`HF`, `sup_rho`, `I_int`, U-profile ×3. **Everything else is missing.** New stage `d1_export_L2` (needs Micah's OK):

| family | fields | n |
|---|---|---|
| F1 | 𝔞, 𝔟 order 4 on core/seg/O/ramp boxes (8); order 5 where the ramp IBP route needs it (≤ 4) | 8–12 [est] |
| F2 ramp (`ramp_rep.json res.2`) | `q` (0,0),(1,1),(2,1),(2,2); `topY` ×2; `top2` ×2; cls (2,2) data; (2,2,2) `sup_w` ×2 (pairs, top); (2,2,3) `sup_dw` ×4; (2,3) data ×2; (2,4) data + Young ×2 | 20 [read] |
| F2 aux | `infl_tab` level 2 | 1–2 |
| F3 zone | `[250,350]` z₃² coefficient, **segment data + halves** (≤ 8036.307…; cert 5131.72 at 512 cells); optional `[50,60]` S33-rise coefficient (chain 765.6 vs plateau₁ 858.13) if the crude bound fails | 1–2 |
| F4 outer (`outer_L2.json res.2`) | T2 `sup_w` ×3; T6 `K`; T7 `K′` ×2; envelope `K`; T3 `sup_w²/Θ`; `sups` e1, e2/θ, θQ, θ″; `HS` | 13 [read] |
| F6 | `Feps2/2` | 1 |

Total ≈ 45–50 [est] (DESIGN_D1 guessed ≈ 80). As before: Lean coefficient lists defined by the replay, `comps_sha256`,
ln 2 symbolic in field functions. The F3 field must be defined with the route of §1, not the chain's.

## 4. Units

Mirror of level 1 (`Asm1*` + `PW1*`, 27 files, 5354 lines). New files `SAD1/Asm2*`, `SAD1/PW2*`; no existing file edited.

| # | unit | content | lines [est] |
|---|---|---|---|
| U0 | replay (gate G0′) | `d1_replay_L2.py`: Lean-mode `W[2]` (own Y_c, plateau₁, single B_c per zone, segment route on `[250,350]`), ramp level-2 lists, Φ, outer tree with chain shares as rationals; all 10 targets + budget with 14-digit literals | script |
| E | `d1_export_L2` | §3; double run; replay v4 with exported values | script |
| S | `Asm2Stmt`, `PW2Spec` | `PW2`, `Src2`, `src2`; specs `SumSpec2, BaseSpec2, L4Spec2, S33Spec, CutRampSpec2, PhiSpec, CutOutSpec2`; **statement review (Fable) before forks** | 500 |
| A | `Asm2Forc/Time/Main/Src/Lit` | forcing F2_2; conversion k ≤ 3 (exists: `conv_true`); source tree incl. `trc` cubic split and Young δ (0.3236 top, 0.0019 class (2,4)) | 900 |
| B | `PW2Coef/Base/Sum` | A-jets to order 3 (z₄, z₂²), classification P / L4(2), L4(3) / S33, 63 monomials (`WP23a_U0/out/divAlg_L012.lean.txt`) | 1800 |
| C1 | `PW2L4*` | two L4 groups, reuse `PW1L4Gen` | 900 |
| C2 | `PW2S33*` | S33 identity localised (P₁/P₂), ramp foot (`foot3`, `foot4`), weight rise on [50,60], outer foot incl. the six halves and the z₄ half from the zone budget | 1600 |
| D1 | `PW2Cut*` | ramp q-tables, top pair by IBP with Lemma P(i): split at ln 28, point term −g_c z₂(28)² dropped by sign | 1500 |
| D2 | `PW2Phi*` | Lemma Φ instantiated (`SAProof.phi_le`), damped and window forms, (2,2,2), `ibp223`; **true reading** | 1200 |
| D3 | `PW2Out*` | outer T2, T3, T5–T7, (2,3)-chain, reserve allocation, point term at 350 | 1800 |
| M | `PW2Ytil/Split/Rate/Main/Final` | Ỹ₂, Lemma L(ii) on z₂, z₃, z₄, retained r₂ = 1/1000, `pw2_holds`, `SA_level_atT_2` | 1500 |

Order: U0 → (Micah OK) E → S → review → A, B, C1, C2, D1, D2, D3 in parallel → M → review → aggregator + lake build.
Pre-checks in exact rationals before any Lean, as `D1_L1/tools/pw1_*.py`.

**True-reading objects needed:** Φ inputs at c = −σ_tip: `J_F`, `J_G` with `Z_w = (1+β₂₂)D²w′` and its derivative
(`b22R`, `db22R`, `epsR` are already in `RampChartC c`, `ChartTrue.lean:105–109`), `F_max` from `lam_peak`,
d-part `sup|D²d|` from `DProfFactsC`; all conversions via `conv_true` at k = 2, 3. Target is `SAHypT` only.

**Risks:**
1. Dsrc2 has 0.82 of the pad left with d9 ln 2 before level-2 literal rounding → prove a 16-digit ln 2 enclosure
   (~100 lines) or keep ln 2 symbolic through Φ; decide in U0.
2. The halves of §1 are [hand]; S33Spec must state them and the review must check them against the identities.
3. Lemma P(i) point terms are the first place a break point produces a term; needs one-sided limits of z₂ at 28, 350.
4. Outer level 2 carries 82 % of κᵒ₂₂ (`SA:277`), pad 1.0044; `outer_L2.py` was **not** audited here for omissions of the F-2 kind.
5. Core budget is near-equality (B_c = 1688999/10⁶, retained ≈ 0.0010); exact rationals only.
6. `ring` size (≤ 15/57 terms per A_i [read U0]) and order-5 Faà di Bruno on the ramp IBP route.

## 5. Text / chain items

- T-1 `lemmaS_A_v44.tex:228, 265`: say P₂ = [250,700] and list the outer-foot base halves on `[250,350]`; state that side b
  there uses the segment box; add the z₄ half to the zone budget. Erratum line (levels 1 and 2).
- T-2 chain, at the next touch: `weights_t2.py` zone `[250,350]` = segment data + halves, with an assert; expected
  `plateau_O` unchanged or lower (level 2: max(6945.06, 5131.7) < 8036.31) [cert], so κᵒ would not rise.
- T-3 A-2 wording at level 2 (Ỹ on [14,40] = Lean literal), as R_PW0 F-3 / R_L1 F-4.
- T-4 `SA:241, 162`: Lemma P(i) at level 2 — state the one-sided limits used.
- T-5 records: pin `d1_export`, the new L2 stage and this unit's inputs in a later manifest stage.

## 6. Records

`tools/l2_kill.py` (78 MB, ~2 min, double run byte-identical: `out/l2_kill.json` = `out/l2_kill_run1.json`),
`tools/l2_replay.py` (81 MB; variants `--kapmix 0`, `--ln2 d16`), `logs/`, `SHA256SUMS`.
Run: `(ulimit -v 800000; PYTHONHASHSEED=0 PYTHONDONTWRITEBYTECODE=1 nice -n 19 python3 -B tools/l2_kill.py)`.
