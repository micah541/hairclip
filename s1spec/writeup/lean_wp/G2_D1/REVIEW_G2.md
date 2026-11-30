# Gate G2 of the (D1) Lean proof: review of `SAD1/Asm0*.lean` and of the open statement `PW0`

27 Nov 2026. Independent reviewer (Fable). Read-only except this directory. **No Lean was compiled.**
Nothing here says step 3 or (D1) is closed: `SA_level_atT SAlit 0` is proved only modulo `PW0`.

Labels: [cert] = arb/exact, from pinned or exported certified objects; [lean] = stated in a Lean file whose compile
log (rc=0) I read, not recompiled; [read] = read in the cited file; [hand] = my hand argument; [exact] = my exact
rational arithmetic (`fractions`); [est] = estimate or float sampling, not a proof.

Paths: `H/` = `/mnt/c/Users/micahw/agents/lean/CWFlow/CWFlow/Hairclip/`; `SA:` = `lemmaU/bulk/fix27_texts_v44/lemmaS_A_v44.tex`;
`C/` = `lemmaU/bulk/fix13_v37chain/t2_A/`; `X/` = `s1spec/step3nl_v4c_d1export/`; `A/` = `lean_wp/D1_ASM/`.

## Verdict: GO WITH FIXES for proving PW0

`PW0` is the right statement: it is what the chain proves pointwise at level 0, with safe-side differences only,
it has the correct sign, it is not vacuous, and the route to it exists in the replay (all level-0 checks pass, crude
zones included). No finding blocks the statement. Two things must be handled inside the proof unit (F-1, F-2), and
F-3 is a free weakening I recommend before the proof starts.

## 1. What I checked

| item | result |
|---|---|
| `PW0` (H/SAD1/Asm0Main.lean:47) against Steps 2–5 (SA:205–277), `C/rigor/{weights_t2,ramp_rep,outer_L2,assembly_rep}.py`, `X/d1_replay_v3.py`, `X/out/d1_tree_v3.json` | same inequality; differences all safe-side (§2) |
| sign of every term of `PW0` and of its use in `d1_level0` (Asm0Main.lean:70–96) | correct [hand]; A-1 is fixed |
| `CZ_0_0/1/2` (H/SAD1/DivAlg.lean:45,107,176) against `tables_exact.pkl` level 0 | all 26 monomials match in `(m,i,r)` and `|co|` [read, `tools/probe1.py`] |
| `src0` weights `Finf, Fq, Ftop, F01, Fy` (Asm0Src.lean:87–104, 306) against the chain's level-0 data terms | five terms = the chain's five (`assembly_rep.py:142–206`); coefficient lists = `d1_export.json` `comps` (§3) |
| basis polynomials `DR_1_0, DR_1_1, DR_2_0, DR_3_0, rhoR, dS2` (NumD1Basis.lean) | re-derived by hand from `S = t³(10−15t+6t²)`: correct [hand] |
| trace point values `e0p, e1p, l01`, `δ = 0.3034`, `ρ0` | equal to the trace; none is trusted (§3) |
| target of `SA_level_atT_0_of_PW0` (Asm0Lit.lean:258) | `SA_level_atT SAlit 0` of `LevelAtT.lean`, sha `a9e65282…` = `CONV_FIX2/snap` [exact hash] |
| hashes | 5 Asm0 files = `A/snap` = `snap/SHA256SUMS`; 40/40 pre-existing SAD1+SA files verify; only the 5 Asm0 files are newer than `A/.t0` |
| guards / junk | 25 `#guard_msgs`, all `[propext, Classical.choice, Quot.sound]`; no `sorry/axiom/native_decide/maxHeartbeats/admit` in the 5 files; final logs rc=0 |
| kill-type sanity test of `PW0` itself | 42 float test functions, no violation [est] (§5) |

## 2. PW0 versus the chain (question 1)

`PW0`: for `τ ∈ (τ₁, τ′)`,
`c̄·∫_ramp ω rem₁ z₀² + Σ_i ∫ CZ_{0,i} ≤ 28⁻⁴·Gh00·E^A_0 − r₀ a_c X₀ + 𝔰(τ) + Σ_k κᵒ_{0k} N2_k`.

Term by term [read + hand]:

- **Inflow.** On `[ln 14, ln 28]`, `om·rem1 = ω (S²)′/ln 2 = Finf(e^s)` (it is ≥ 0, so the absolute value in `Finf`
  costs nothing). The inflow on the left equals the first term of `src0` exactly; it cancels.
- **Pairs.** Level 0 has the pairs (0,0), (0,1), (1,1), (2,2). Pair (0,0) has `m = 0` only (so there is no (0,0)
  cutoff class, on the ramp or on `O`); `m = 3` occurs once, monomial (3,2,0) of pair (0,1).
- **Core `[28,60]`.** Two Young products at `a_c/10` (P(0,2) from `A₀″`, P(1,2) from `A₁′`), `B_c = 11/20`,
  retained `2 − 1/5 − 11/20 = 5/4 ≥ rExp 0 = 1249/1000`. Rate `Ĝ₀₀ = YC₀ + Ỹ(Ỹ/(4B_c a_c) + 25/2)`, node 4347.6556357949.
- **Zones and segments.** The crude one-cell route passes at level 0 on every zone, with no zone field
  (`d1_tree_v3.json` `zones.0`): ratios 0.263 (`[40,50]`), 0.102, 0.052, 1.7e-3, 4.1e-4, 5.0e-5 (`O`) [cert, replay].
- **Ramp.** Budget in units `a_r = a_min(0.05)`: `3/2` (interpolation) + `used/a_r = 0.19622` + `δ = 0.3034 ≤ 2`;
  slack node 0.30377609758002 [cert]. The five ramp densities are the five terms of `src0`.
- **Outer.** Classes (0,1) and (1,1) by T2, plus `Ỹ_O·sup_ρ`. With the exported sups, `μ` = the chain's float and
  `Ỹ_O = 121.01244111945`: `κ₀₀ = 5.8425105578659e-9`, `κ₀₁ = 1.7028235148281e-9`, rooms 1.0003e-9 and 1.0053e-9
  against `SAlit.kap` [exact].

Differences from the chain, all in the safe direction [read]:

| difference | effect |
|---|---|
| rate term multiplies the whole `E^A_0` (ramp included); the chain needs only `[28,700]` | weaker `PW0` |
| `rExp 0 = 1.249` against the chain's 1.25 | weaker |
| transport loss `ā/14` (Lean, proved in `level_bound_0T`) against `2ā/14` | gives `gp0_arith` room 1.55e-8 absolute (6.4e-8 relative) [exact] |
| rate of `𝔰` is `SAlit.gp 0`, not the chain's point (A-4) | absorbed by `tot0_lit` [lean] |
| class (0,2): Young route fixed (the chain takes the cheaper of Young and data; its choice is Young, `δ = 0.3034`) | same |
| `Ỹ` on `[14,40]` (A-2) | F-2 |

**Not vacuous.** `PW0` is a plain inequality about `B, τ′, N2`. For zero jets both sides are 0 and `≥ 0`. The
hypothesis of `SA_level_atT_0_of_PW0` is `∀ SAHypT instance, PW0 … (src0 B)`; with `hN : NumD1` in scope the future
lemma `pw0 (hN) (h : SAHypT …) : PW0 B τ′ N2 (src0 B)` plugs in directly.

**Provable from `SAHypT` + `NumD1`.** What the proof consumes: `box_ramp/core/seg/out`, `alpha_le`, `outer`,
the jets; `NumFab` (4 boxes), `NumUprof`, `NumOuter.sup_rho`, `NumOuter0`. It does **not** consume the ramp
tables (`NumRamp0`, `NumRampAux`): those serve `Src0` only, which is proved. The chain's ramp cutoff box is
`(1/20, 9/10)`; `box_ramp` gives `M₁ = 0.52`, which is stronger.

## 3. `src0` and the trace values (question 2)

| `src0` term | chain (`assembly_rep.py`) | table literal = export field | check |
|---|---|---|---|
| `cbar0·rampG Finf 0` | `cv(0, INFL[0]).sc(cbar)` | 7.1027276489258e4 | ✓ |
| `rampG Fq 0` | `cv(0, q₀)` | 4.7288617550925e2, comps 4 entries, `Ĝ^ramp` 2258.9502367863, `YC` 83.704656982539 | ✓ (F-2, F-5) |
| `rampG Ftop 1` | `cv(1, topJ)`, `a₀ = a₁/196` (`assembly_arb.convk` l.82) | 5.8566419238058e3 | ✓ |
| `rampCS F01` | `trp(cv(0,·), cv(1,·))`, monomial (3,2,0), coefficient `2·Fa0(ramp)` | 3.7634520440921e1, 2.7625915216545e4 | ✓ |
| `Ky·rampG Fy 0` | `cv(0, young).sc(1/(4 AMIN_R))/δ` | 4.2517811177559e-2 | ✓ |

- Float sups of the six Lean field functions on 200 001 points are 0.3–3 % below the literals [est]; the fields
  are plausible as stated.
- `e0p = 0.02846984244738`, `e1p = 0.0024212326178`, `l01 = 31.70980987593` equal the trace (records 2, 19, 20,
  34). They are free parameters: Lean needs only positivity (`cv0_tr`, `cv1_tr`, `Time.tr_prod`), and the end
  values are proved by `norm_num` in `tot0_lit`. Nothing rests on the trace.
- `ρ0 = 5.500933918e-7 ≥` chain `rho_w = 5.50093391781e-7`; the two inequalities Lean needs are proved
  (`hs0_rho0`, `hs1_rho0`, Asm0Lit.lean:242).
- `δ = 0.3034 = rat_floor(0.999·slack)` with one Young user (trace `deltas`). It is the one trace value that
  enters `PW0`: the proof must show `(3/2 + δ)·a_r + used ≤ 2 a_r` with Lean's exact `used`; room 1.2e-3 [cert node].
- Trace tables differ from the literals in the 14th–15th digit (472.886175509251188 against 472.88617550925): this
  is `tabs()` taking `.upper()` at precision 45, not an extra term [read, `assembly_rep.py:116`].

## 4. Findings

**F-1 (provability; do first in the PW0 unit).** `H/SAProof/LemmaL.lean:24` `lemmaL_interp` takes **one constant**
`c = B_c a` on the whole interval. `PW0` needs a region-dependent `c(s)`: `3/2·a_r` on the ramp, `11/20·a_c` on
the core, the zone and segment values, `B_c^O a_o` on `O`. With a single constant the proof cannot close [exact]:
the smallest available value is the segment's `0.5014`, which puts the core rate at 4579.08 against
`Gh00 = 4347.66` (`gp0_arith` has room for +0.0095 only), and with the core value the ramp share would be 4347.66
against the 2258.95 that sits inside the certified field `q_0_0` (H/SAD1/NumD1.lean:187). A version with a
piecewise-constant `c` is needed (same flux identity, Young pointwise per region; 80–150 lines [est]).
`A/LOG.md` "Owed 1" and `DESIGN_D1.md` §2.5 ("generic form exists") do not say this.

**F-2 (= A-2; chain and text, size 1e-12; Lean fix as the agent proposed).**
- Fact [read + exact]: `C/rigor/weights_t2.py:184` sets `Y_c = float(YC_{j+1}.upper)·(1+1e-12)` and uses it for
  `Ĝ^core`, `Ĝ^ramp` (l.185, 269) and for the `[40,50]` rise (l.250). `C/rigor/ramp_rep.py:197` puts
  `YCr[j+1]`, not `Y_c`, in the interpolation remainder. `Y_c/YC₁ − 1 = 1.0001e-12` at level 0. The text
  (SA:213, 227(b), 236) says `Ỹ = Y_c`.
- Does the chain's choice hold? Yes, with `Ỹ|[14,40] := YC_{j+1}` (its upper end) [hand]: (i) `Ĝ` is
  nondecreasing in `Ỹ`, so the values computed with `Y_c` are upper bounds; (ii) on `[40,50]` the rise from
  `YC₁` lies below the chain's rise, and its `|Ỹ′|, |Ỹ″|` are larger by the factor `1 + 4.35e-11` [exact],
  against a certified zone ratio 0.2411; (iii) `Ỹ ≥` coefficient holds with equality on `[14,40]`.
  No chain script asserts (ii). As literally written (`Ỹ = Y_c` in the remainder) the q-tables are low by
  ≤ 1e-12 on that term (≤ 1.7e-14 of `D^src_0` [est]).
- Text fix: at SA:236 replace "with `Ỹ = Y_c`" by "with `Ỹ = YC_{j+1}` on `[14,40]` (the value in the ramp table,
  `ramp_rep.py:197`); `Y_c = YC_{j+1}(1+10⁻¹²)` is used as an upper bound in `Ĝ` and in the `[40,50]` check, which
  changes the rise amplitude by ≤ 4.4·10⁻¹¹"; same wording at SA:213 and 227(b); one erratum/records line; add the
  assert at the next chain touch.
- Lean fix: take `Ỹ = 83.704656982539` on `[14,40]` (the literal inside `q_0_0`), and prove
  `YC_core[1] ≤ 83.704656982539`, `Ĝ^core(Ỹ) ≤ Gh00`, `Ĝ^ramp(Ỹ) ≤ 2258.9502367863`, and the `[40,50]` zone with
  `Ya` = this literal (the tree's crude zone used `Ya` = the `Yc` node 83.704656982606; ratio 0.2628, unaffected
  at 1e-10 [est]). The first inequality has about 3.6e-15 relative room (Lean-literal value 83.70465698253872
  [cert, replay fine cells]): it holds only if Lean's `YC₁` is the chain's formula term for term
  (`Reg.level`: Young `wt²/(4·a_c/10)`, AM–GM `wt/2 + wt/2`; `weights_t2.py:63–65`).
  The replay cannot confirm it in ball arithmetic (its crude `Ycoef_sup` 83.70465698253975 is prec-45 noise above
  the literal); Lean's exact arithmetic can.
- The same pattern exists at level 1 (`Y_c` "lean (ln2 widening)" against `YC₂` in `q_1_1`).

**F-3 (statement, optional, recommended before the proof).** `Gh00` can be raised for free. `gp0_arith`
(Asm0Main.lean:41) holds with `Gh00 = 4347.66` (room 8.4e-9; it fails at 4347.67) [exact]. That gives the core
and zone parts of `PW0` 1e-6 relative slack instead of 1e-13, at no cost to `SAlit`. Only `Gh00`, its docstring
and the fidelity table change; `PW0` is not yet consumed by any proof. The ramp-side literals cannot be relaxed
(they are inside the certified field).

**F-4 (records).** The route constants the PW0 proof needs are not all in `A/`:
- outer AM–GM point `μ = 6369051672525773·2⁻⁵² = 1.4142135623730951` (`C/out/outer_L2.json` `res.0.classes[0].mu`);
  with the 1e-9 pad on `κ`, `μ` must lie in about `[√2 − 1.8e-9, √2 + 3.0e-9]` [exact];
- `Ỹ` plateaus 85.630858328634 and 121.01244111945, `B_c` values (core 11/20, ramp 3/2, segment 262089/500000,
  `O` 774999/500000) are in `d1_tree_v3.json` (`nodes`, `bc_lean_mode`) but not in the trace or `LOG.md`.
Add them to the owed list or the trace.

**F-5 (records, last digit).** `Fq` uses `Ĝ^ramp = 2.2589502367863e3` (Asm0Src.lean:92), which is the export's
`extra_coefs.Ghat` of `F2/ramp/0/q/0/0`; the tree node `w/0/Ghat_ramp/0` is `…862e3`. Lean has the larger, certified
one. `LOG.md`'s fidelity table should cite the export field, not the node.

**F-6 (simplification, level 0 only).** No partition `χ` is needed on `[250,350]`: level 0 has no localised
identity, and `box_seg` covers `[60,350]`, so the segment data alone bound the coefficients there
(`YC₁ ≤ 85.63 ≤ 121.01`; rate ratio about 3e-4 [est]). This removes `π`, `cos²`, `sin²` from the level-0 proof.

**F-7 (records, minor).**
- `#print PW0`, `#print Src0`, `#check` (Asm0Main.lean:108–113, Asm0Lit.lean:264–265) are unguarded info output;
  this is the project's statement-record pattern, fine.
- All 18 compile logs report `time=20s` (poll granularity); they carry no timing information.
- Three `NumRamp0` fields (`cls02_data_*`) are not used by the Lean route (Young is fixed); harmless.
- `asm0_trace.json`, the d1_export stage and its helpers are unpinned (`numerics_table`: 79 files not pinned);
  already owed (LOG "Owed 4").
- `cvU1` has an unused argument `_T` (Asm0Lit.lean:52).

**F-8 (tightness list for the proof unit; no action on the statement).** Rooms the proof has to respect:
`YC₁ ≤` literal 3.6e-15 (F-2); `Ĝ^ramp` literal about 1e-13 by construction; `δ` 1.2e-3; retained 8e-4;
`κ₀₀`, `κ₀₁` 1.0e-9; `gp0` 6.4e-8; crude zones ≥ ×3.8. So coefficients must be the chain's formulas exactly
(DESIGN §0.2), and every literal comparison must be `norm_num` on exact rationals.

## 5. Sampling test of PW0 (not a proof)

`tools/pw0_num.py` (float64, 120 001 grid points, 160 MB, nice 19; log `logs/pw0_num.log`) evaluates both sides of
`PW0` as stated in Lean (the `CZ_0_i` of `DivAlg.lean`, `Ξ_m` by region, the true `A_i^{(r)}` by sympy, `src0`
with the Lean literals, `N2_k = ∫_O z_k²`) for 14 test slopes × `α ∈ {α₁, 0, −α₁}`: constants, modulated bumps
on the ramp, at `y = 14`, across 28, in the core, on the segments, across 350, on `O`, and a wide slow wave.
**42/42 satisfy `PW0`** [est]; 39 respect the boxes (the three "O k=1" cases exceed `|V_s| ≤ 1` and pass anyway).
The test would have caught A-1: with the wrong sign of the rate the segment cases fail by 1.6e-6.
On the ramp the two sides agree to about 6 % because the inflow term is the same on both sides.

## 6. Answers to the five questions

1. `PW0` is true as far as the chain's argument goes, provable from `SAHypT` + `NumD1`, not vacuous, and it is the
   chain's level-0 inequality with safe-side differences only. Needs F-1 (new lemma) and F-2 inside the proof.
2. `src0` weights and tables match the chain and the export. `e0p, e1p, l01, ρ0` carry no trust; `δ = 0.3034`
   matches and must be re-proved against the ramp slack in `PW0`.
3. Yes: `SA_level_atT_0_of_PW0 : NumD1 → (∀ …, SAHypT → PW0 … (src0 B)) → SA_level_atT SAlit 0`, target file
   unchanged.
4. The chain's choice holds after re-reading `Ỹ|[14,40] = YC_{j+1}` (hand argument, 1e-12 effect); text and Lean
   fixes in F-2.
5. Hashes = snap, pre-existing files unchanged, 25 standard guards, no junk beyond F-7.

## 7. Limits of this review

- No compile. The Lean proofs in the five files are taken from their rc=0 logs.
- I did not re-derive the coefficient lists (`comps`) from the F1 literals; I compared Lean with the export and
  read the chain's enumerators. Proving "true coefficient ≤ literal" is part of the PW0 unit.
- `NumD1`'s function forms against the export `function` texts were spot-checked (basis polynomials, six level-0
  ramp fields by float), not audited field by field.
- The regularity side of `PW0` (jets of `A₀` through the difference quotient, IBPs on the ramp) was read at the
  level of the design, not proved.

Files: `REVIEW_G2.md`, `tools/{pw0_num.py, probe1.py, probe2.py}`, `logs/pw0_num.log`, `SHA256SUMS`.
