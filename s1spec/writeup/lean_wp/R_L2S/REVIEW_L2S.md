# REVIEW_L2S: statement layer of Lemma S(A) (D1) level 2 (WP23b_S) — executive review

28 Nov 2026, Fable. Read-only on the repo, chain, export and texts; no Lean compiled; written only in `lean_wp/R_L2S/`.
Labels: [cert] arb, prec 200, outward (this unit's scripts); [read] read in the cited file; [hand] my derivation, not machine-checked;
[float] float sanity test, not a certificate; [est] estimate; [log] taken from the unit's logs.
Nothing here says (D1), Lemma S(A) or step 3 is closed.

## Verdict: GO WITH FIXES. No change to `SAlit`, no chain rerun, no decision on constants.

- **F-1 is real as a gap in the text/chain argument, but it closes inside the current `SAlit`** (route (a) below): `PW2` as stated is
  provable. One new Lean lemma (`CrossSpec2`, ~150–250 lines [est]) and one text paragraph + erratum line. `G21` does not move.
- **F-2:** take the side-b S33 weight continuous: `WsS` up to `t = 4/5`, then linear in `s` to `WsO` at 350. No point term.
  The F3 field must be re-exported with that definition: 5663.16 (512 cells) vs `Ỹ_O` 8036.31, room ×1.419 [cert].
- Statement layer: faithful and sufficient, with the fixes R-1..R-6 below. The six halves are correct [hand, re-derived].

## 1. F-1 — the `z₁²` half of the `c_ss` cross term

**Confirmed uncharged [read].** Energy identity (`SA:206`): `∂_s²(c z₁) = c z₃ + 2c_s z₂ + c_ss z₁`, so level 2 has
`−2∫Ξ c_ss z₁z₂`, `|c_ss| ≤ ā e^{−s}`. Chain: `assembly_rep.py:141` `gp = cmin − (|1−2j|+1)ā/14 − ε₂₈Ĝ_jj`; `:209`
`coup = Σ_{k<j} Ĝ_jk ε₂₈ E_k`; nothing else carries `E₁` at level 2. AM–GM gives `(ā/14)(E₂ + E₁)`; only the `E₂` half is in `γ′₂`.
Size [cert, `out/f1_cross.json`]: `ā/14 = 1.52885e-8`; charged to `coup₂` it would need `G21 + 0.0093972` (rel 7.927e-5 ≫ 1e-9 pad).
No reformulation removes an `E₁`-type term pointwise: `c_ss = −c_s` has no sign, IBP of `c_s(z₁²)′` gives `2ā/14·E₁`, and the pointwise
slacks (`1 − (28/y)⁴` in the rate, `1/14 − 1/y` in the transport) all vanish at `y = 28⁺`.

**Route (a): valid bound within current `SAlit` [hand; constants cert; float test 381 cases, max LHS/RHS 0.277].**
Slack used: on the ramp `[14, 28]` the whole base rate is paid by the ramp shares in `𝔰₂` (`ramp_rep.py:197` `Ghr[k]·C.G`; Lean
`Fq20/Fq21/Fq22` carry `Ĝ^ramp_2k εωS²`), so the ramp parts of `ε₂₈Ĝ22·E₂` and of `coup₂ = …+ G21ε₂₈E₁` on the RHS of `PW2`/(D1) are
unused. Level 1 drops exactly these terms by sign (`PW1Main2.lean:417–462`, `W1n`, `W0n`). They absorb the cross term after a Hardy step.

Let `J = [ln 14√2, ln 28]` (`t_in ∈ [½, 1]`), `ζ(s) = sstep(2 t_in(s) − 1)`, `h̃ = 28ā e^{−2s} ζ η_out²` (`= ā e^{−s} wA` on `[ln 28, ln 700]`).
Since `(e^{−2s})′ = −2e^{−2s}`, `ζ(ln 14√2) = 0 = η_out(ln 700)`, `(η_out²)′ ≤ 0`, `z₂ = ∂_s z₁`, one integration by parts and
`2|z₁z₂| ≤ z₁² + z₂²` give
`∫h̃ z₁² ≤ ∫_J 28ā e^{−2s} ζ′ z₁² + ∫h̃ z₂²` (Hardy).
Then, with AM–GM `2|z₁z₂| ≤ z₁² + z₂²` on both parts:
- `[28, 700]`: `2ā e^{−s} wA z₂²`, and `2e^{−s} ≤ 1/14` there (equality at 28): fits the `(ā/14)E₂` already in `PW2`.
- ramp: `ā e^{−s} wA (z₁² + z₂²) ≤ (ā/14) wA (z₁² + z₂²)`; plus the Hardy terms on `J`, where `η_in ≥ sstep(½) = ½`, so
  `28e^{−s} ≤ 4wA`, `e^{−s} ≤ 1/19`, `ζ′ ≤ (15/8)(2/ln 2)`.

**Statement to add (new file, e.g. `SAD1/PW2Cross.lean`; consumed by unit M):**

```
KX2 := 4·ā/19                       KX1 := ā·(1/14 + 15/(19·ln 2))      (or the rational 5ā/4)
CrossSpec2 : ∀ S D B τ' N2, SAHypT S D B τ' N2 → B.τ₁ < τ' → ∀ τ ∈ Icc B.τ₁ τ',
  xterm2 B τ' τ ≤ ā/14 · ∫_{lo}^{hi} wA z₂² + KX2 · ∫_{lo}^{l28} wA z₂² + KX1 · ∫_{lo}^{l28} wA z₁²
```
Unit M then needs `KX2 ≤ e28·Gh22` and `KX1 ≤ G21·e28` against the ramp pieces `IW[2,14,28]`, `IW[1,14,28]` (keep them instead of
dropping them). [cert]: `KX2 ≤ 4.5061e-8` vs `0.130453` (×2.9e6); `KX1 ≤ 2.5908e-7` vs `1.92875e-4` (×744).
`PW2`, `LevelBound2Spec`, `gp2_arith`, `SAlit` unchanged. Condition on unit M: the ramp parts of `e28·Gh22·EA 2` and `coup₂` must not be
spent elsewhere (they are not, in the chain's scheme and in the level-1 pattern).

**Text:** `lemmaS_A_v44.tex:206` "(the cross term by AM–GM)" is not a proof of the stated loss. Replace by the argument above
(4–5 lines) + erratum line; no number changes. Same sentence in the closed v3.1/v3.2 texts if present → erratum only.

**Route (b), not needed (for the record):** raise `G21` by ≥ 0.0093972 (or ≥ 0.0047 with the ramp half sent to `q₁`). Consequence:
`SAlit` and every (A) output move by ≤ 8e-5 rel [est] → rerun t2_A → t4 → zone3 → flux reassembly, step-4 stages 8, 9, 18, 19, 20, new
manifest, kits, Lean literals and both d1 exports. All v37 margins (thinnest ×1.184, ×1.239) would hold [est]. Do not take this route.

## 2. F-2 — side-b S33 weight on [250, 350]

**The point term cannot be dropped.** With `w = WsS` on side b and `WsO` on O the P₂ identity leaves
`−½(WsO − WsS)·Θ z₃ z₂|z₂|` at `y = 350` (`χ₂ = 1` there): indefinite sign, and no trace bound is available at the pad. The identity
needs `w` continuous and piecewise C¹ on P₂ (boundary terms of the sub-intervals cancel); C¹ is not required.

**Options, level 2, z₃² coefficient sup on [250, 350] vs `Ỹ_O = 8036.307`** (`tools/f2_rise.py`; segment data + O constants + six halves on
side b; `g = (κ√χ₂ + q)w + √χ₂ w′` in the S33 products **and** in (H3); (H4) and the `z₄` Young usages with `w(t)`; baseline reproduces the
export literal 5170.2821 to 8 digits) [cert]:

| side-b weight `w(t)`, `t = ln(y/250)/ln(7/5)` | sup, 512 cells | 2048 cells | vs `Ỹ_O` |
|---|---|---|---|
| jump at 350 (WP23b_S; invalid: point term) | 5170.28 | 5106.27 | — |
| `WsO` on all of side b | 11795.2 | | FAILS |
| linear `WsS → WsO` on `[t₀, 1]`, `t₀ = 0` / ½ / 7/10 | 9193.0 / 7421.2 / 6119.4 | | fail / ok / ok |
| **linear on `[4/5, 1]`** (`y ∈ [327.2, 350]`) | **5663.16** | **5610.30** | **room ×1.419 / ×1.432** |
| linear, `t₀ = 39/50`, `41/50`, `17/20`, `9/10` | | 5620.4, 5681.8, 6034.7; 8937 (512) | ok, ok, ok; fails |
| C¹ rise `S((t−t₀)/(1−t₀))`, best `t₀ = 7/10` | 7306.9 | | room ×1.100 |

**Choice:** `w_b(s) = WsS` for `t ≤ 4/5`, `WsS + (WsO − WsS)(5t − 4)` for `t ∈ [4/5, 1]`; `w_b′ = 5(WsO − WsS)/ln(7/5)` there, 0 before.
The class weight on `[250, 350]` is majorised by `χ₁WsS + χ₂w_b ≥ WsS`; `S33Spec` (weight `Wsf`) stays as stated and is proved through this
majorant. Cost: one more split point (`t = 4/5`) in C2/M; `w_b′` is discontinuous there, which only affects the coefficient function.
Fallback if a C¹ weight is wanted: the `S` rise from 7/10 (room ×1.10).

**Re-export: yes.** F3 = `sup_t` of: side a as now; side b = its `w`-independent quadratic form in `(√χ₂, q)` + `K_g·g(t)²` with
`g = (κ√χ₂ + q)w_b + √χ₂w_b′`, `K_g = 3/(4μ₃₃) + 1/(4μ₂₃) + Z₁μ_g/4` (O constants). Expected literal ≈ 5663.2 at 512 cells; room 2373
(×1.419). Also re-pick the zone's single `B_c`: `z₄` half ≤ 0.00669 `a_s` (was 0.00195) [cert] and the side-b Young usages grow with
`w_b²`, so the one-cell `avail` drops from 1.3829 to ≈ 1.28 [est]; cell-wise min `avail` stays 1.52398 [cert]; rate ratios unchanged
(≤ 0.0219, room ×45) [cert]. L⁴ groups, `Ỹ_O`, `kap2k`, `G2k`: not affected.
Lean: `PW2Spec.halfY3` and `halfU` must take `w_b`, `w_b′` (R-2). Limit: my run uses chain-mode region data; the Lean-mode export must
confirm the literal.

## 3. Statement review

Checked [read]: `snap/Asm2Stmt.lean`, `snap/PW2Spec.lean`, `logs/prints_*.txt`, chain `assembly_rep.py:123–228`, `weights_t2.py:84–262`,
`ramp_rep.py:179–197`, export `l2tree.py:180–412`, `PW1Main2.lean`, `PW1Rate.lean`.

- **Reduction.** `LevelBound2Spec + PW2 + gp2_arith ⇒` (D1) at level 2 with `SAlit` [log: compiled, axioms clean]. Arithmetic re-done:
  `(¼ − ā − ā/14) − 4ā/14 − e28·Gh22 − gp2 ≥ 1.1846e-10` [cert]. Not weaker than the assembly needs; `SAlit` untouched.
- **`LevelBound2Spec`** matches the identity: damping `c ≥ ¼ − ā − ā/14`, transport `3|c_s| ≤ 3ā/14`, inflow `c̄·ω·rem₁` on the ramp, outflow
  dropped, cross term kept as `xterm2`, forcing by Cauchy–Schwarz with `Ξ ≤ ω`. F-4 (restating `transport_le` for `|k| = 3`) is fine.
- **`PW2`** is true (route (a)) and faithful; handing `(ā/14)E₂` to `PW2` with `xterm2` on the LHS is the right split.
- **`src2`** = chain level-2 parts [read; fc_l2 239/0 log]. Lean `Fq20/Fq21` literals are one ulp above the tree nodes (safe side).
- **Specs.** `SumSpec2`, `BaseSpec2`, `L4Spec2`, `S33Spec`, `CutRampSpec2`, `PhiSpec`, `CutOutSpec2`: same shape as the reviewed level-1
  specs, parameters for derived constants; no vacuity found (hypothesis `SAHypT` as at level 1). They are not weaker than unit M needs,
  **except** that no spec covers `xterm2` (R-1).
- **Six halves (H1)–(H6): correct** [hand]. Re-derived from `X₂ := ‖√χ₂ z₂²‖_Θ ≤ ‖M₁(3√χ₂z₃ + (κ√χ₂+q)z₂)‖_Θ + Z₁‖h_f z₂‖`
  (L⁴ identity on P₂ with the outer foot), `I₂ ≤ ½X₂(‖g z₃‖_Θ + ‖√χ₂wz₄‖_Θ) + (w_O/6)‖h_s z₂‖X₂` (second IBP of the foot needs `w`
  constant on O and `(η_o²)′ = 0` at 350, 700: true), `q ≤ 2|θ′|`. All six base halves and the three data terms follow; none is missing.
  Two corrections to the LOG wording: (i) `X₂` is the weighted L⁴ quantity, not a sup; (ii) the remark that (H1)–(H4) could be skipped by
  taking Cauchy–Schwarz over O only is not justified (`X₂` restricted to side b has no identity of its own); keep the halves.
  With F-2, (H3) must use the full `g` (incl. `√χ₂w_b′`) and (H3), (H4) the weight `w_b`.

### Fixes

- **R-1 (must, before unit M):** add `CrossSpec2` (§1) and its proof unit; unit M uses the ramp pieces instead of dropping them.
- **R-2 (must, before fork C2):** side-b weight `w_b` (§2): new defs `wB`, `wB1`; `halfY3`, `halfU` with them; rerun `d1_export_L2`
  with the new F3 definition and zone `B_c`, regenerate `NumD1L2*`, rerun `fc_l2.py` and the replay.
- **R-3 (text):** `SA:206` cross-term paragraph + erratum (§1); `SA:228, 265` state the side-b weight, its rise and the six halves
  (extends DESIGN_L2 T-1); chain `weights_t2.py` zone `[250,350]` at the next touch.
- **R-4 (wording):** LOG "six halves" notes (i), (ii) above.
- **R-5 (records):** export stage, generators and this unit's inputs are unpinned; `SA_level_atT 2` stays conditional on them. Export
  cert tags lack the `s1spec/` prefix (F-3).
- **R-6 (note for D3/D1):** the Lemma P(i) point terms at 28 and 350 are still "dropped by sign" on the unit's word; the sign proof is owed
  in the forks (DESIGN_L2 risk 3). Not reviewed here.

## 4. Limits

- Route (a) and the halves are hand derivations; the Hardy bound has a float test only. The Lean proof of `CrossSpec2` is the check.
- §2 numbers: chain-mode data, cell covers 512/2048; double run of the 2048 scan byte-identical. The Lean-mode F3 literal is not computed here.
- I did not recompile or re-run `fc_l2.py`, the generators or the replay; compile status is from the unit's logs.
- `outer_L2.py` (82 % of `κᵒ₂₂`) was not audited for omissions (DESIGN_L2 risk 4 stands).

## 5. For Micah

No decision on constants is needed. The term the statement unit flagged (a small cross term at the top level of Lemma S(A)) really is
unaccounted for in the written proof, but it can be absorbed by slack that the proof already has and never used, so no certified number
changes and nothing is rerun; the text needs a corrected paragraph and an erratum line. The second issue (a weight that jumped at
y = 350) is fixed by letting the weight rise linearly just before 350; this needs the one zone number of the unpinned level-2 export to be
recomputed (expected 5663 against a limit of 8036). The only thing to approve is that rerun of the level-2 export stage with the
changed definition.

## 6. Records

`tools/f1_cross.py` → `out/f1_cross.json`; `tools/f1_float_test.py`; `tools/f2_rise.py <N> [tag t0-list]` → `out/f2_rise_N512.json`,
`out/f2_rise_N2048_fine.json` (= `_run1`), logs in `logs/`; `SHA256SUMS`. Run:
`(ulimit -v 800000; PYTHONHASHSEED=0 PYTHONDONTWRITEBYTECODE=1 nice -n 19 python3 -B tools/f2_rise.py 512)`; 78 MB, about 1 min.
