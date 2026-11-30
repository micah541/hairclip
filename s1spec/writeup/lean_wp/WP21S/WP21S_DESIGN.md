# WP-21-S design: statement of the E_I lemma, `Num.EI`, derived sups

25 Nov 2026. Writer: Opus (WP-21-S of `lean_plan/PLAN_CORE_v2.md`). Statement files only; **no WP-21 proof is
started before RC1**. Labels: [Lean] compiled; [float] float check, not a proof; [read] read in the file; [hand].
Short names: `ei` = `writeup/lemmaU/bulk/fix27_texts_v44/ei_lemma_v4c_v44.tex`; `V/` = `s1spec/step3nl_v4c/`;
`rhs` = `V/verifier/rhs_iv.py` (sha256 `725faa16…`); `C4` = `V/v4cert/out/constants_v4.json` (sha256 `590102ee…`,
pinned in `step4/p2/out_v38/FINAL_manifest_v38.json`).

## 1. Files (repo `CWFlow/Hairclip/EIS/`, all new, all light)

| File | Content | Hand / generated |
|---|---|---|
| `Defs.lean` | pointwise objects: `Dtot`, `dU1`, the coefficient functions `cC, d010C … d300C, FlowC, A0C, A1C, B0C, B1C`, T₁₂ objects `dQf, dCf, DdQ, DdC, EAf, EBf, DEA, DEB`, box evaluators `atB, atBa, atBb, atB0, atB1, atKU, atDQ0, atDQ1, atEA0, atEA1`, boxes `BoxIR, BoxF`; Gårding level 2 `mu2Hair, e1Hair, e0Hair2`; `commCoef`; state objects `wRHS1, vtau, D2v, pair0, pair2, K3, K4, commG, Qu, Cu, EAx, EBx, orRest, K0OR, K2OR`; `EINorms`, `normsOf` | hand |
| `ConstS.lean`, `ConstT.lean` | `structure EICs`, `EICt`: 163 real fields, **each with its `@cert` tag** | generated (`tools/gen_eis.py`) |
| `Const.lean` | `structure EIC extends EICs, EICt`; `def eiC : EIC` (the verifier's literals) | generated |
| `NumW.lean` | `structure NumEIW (S) (C) : Prop`, 43 fields (weight, cutoff, Gårding, transport, Sobolev) | generated |
| `NumT.lean` | `structure NumEIT (S) (D) (B) (C) : Prop`, 85 fields (73 zone-table fields, 3 Hardy pairs, `C0Hb`, `C0P`, `NP3`, `NH2`, `NP12`, `NAB`, `FN`, `FNW`, `FNWd`) | generated |
| `Expr.lean` | `EISup`; `sZ sOR sg1 sG S1z S2z DV cbar C1 RQ C0W Fn FnW FnWd Qs ABs BTs ABx BTx ABc BTc AB np3 EAt I0 L0 SigmaZ R5 I2 L2` | hand |
| `Hyp.lean` | `EIReg`, `SupHyp`, `EIBox` ((B-a)–(B-d), (B-f)), `BeBox` (B-e), `KUBox`, `ModBounds`, `E0Box`, `E2Box`, `H8Box`, `I3p`, `EIArith` | hand |
| `DerivedSups.lean` | tier-2 formulas `sset0/1/2, sI1V, sI2V, supv2V, S0sV, supsV`; WP-21d targets `interp_statement`, `derivedSups_statement` | hand |
| `EIStatement.lean` | `NumEI`, `EI_level0_statement`, `EI_level2_statement`, `EI_statement`, `EI_hair_statement`; `#print` with `pp.parens` | hand |
| `Print.lean` | `#print` (pp.parens) of every definition the statement uses, for the reviewer | hand |

Lint: every file `heavy=[]`, ≤ 2,890 MB; `int_lint` 0 hits; token scan 0. Compile logs `logs/raw_<File>_<run>.log`.

## 2. Architecture (the decisions the RC1 reviewer should check)

**D1. Pairing form.** The text states `½ d/dτ V₀² ≤ …`. The statement here is the pairing at one time:
`pair0 = ⟨v, ζ∂ₓ(Lw + Φ_F + N(w) + M)⟩_W ≤ −MU1·V₀² − ½V₂² + I₀ + L₀ + K₀^OR` and
`pair2 = ⟨D₂v, same⟩_W ≤ −½V₄² − MU2·V₂² + I₂ + L₂ + K₂^OR`. `pair0` is literally the right side of WP-15b's
`k5_join_v2_statement` (`2·pairRHS` is the derivative of `V₀²`), so the `d/dτ` form at level 0 is the composition with
that compiled statement; the level-2 identity is WP-21c. `θ = 0` as in `ei:93` (the verifier's `THETA = 0.05` moves a
fraction of NEG to the left side; not part of the lemma).

**D2. One constant record, three layers.** `EIC` (values as parameters) — `NumEI*` (what each value bounds) —
`Expr` (`I₀ … L₂` as real expressions in `C : EIC`). The lemma is stated for every `C` satisfying `NumEIW S C`,
`NumEIT S D B C`, `EIArith C`; `eiC` is the verifier's instance (`EI_hair_statement`, `NumEI` = parts W, T at `eiC`).
So every literal occurs exactly once (in `eiC`), the expressions are exact (no rounded display constant, `R_K6` F4),
and `numerics_table`-style checks only need `Const*.lean`.

**D3. Literals.** `eiC.X` = the double `C4.constants.X.value` (raw rounded one ulp outward by `c5_constants.py`), written
as Python `repr` (shortest round-trip decimal). The generator and `tools/check_tags.py` check **in exact rationals**
that the decimal literal is on the safe side of `raw` (up: ≥; down (MU1, MU2): ≤; inputs: equal). All 163 PASS.
`KR16 = e^{φ(16.25)}` is exact (`Defs.lean`), as the verifier uses the arb value, not a literal (`constants.py:96`).
`Φ(34.25)` enters as `min(PHI34, PHI34_c4)` (`constants.py:99`).

**D4. Field meanings** (`NumW`, `NumT`; one field, one inequality, one certificate):
* pointwise sups over the zone: `∀ x ∈ zone, expr(x) ≤ C.X` with the explicit profile `S.k, S.m, S.p, S.q`,
  `cosTh, sinTh`, the weight `wW, rho, dpsi, psiP2, dphi`, and `zj j = iteratedDeriv j zeta` (on IR this equals the
  polynomial `zeta_in` of `c1_cut_sups.py` inside; at the 4 kinks of `ζ⁗` the junk value 0 satisfies any bound);
* zone tables: `∀ x ∈ zone, ∀ α ω₀ ω₁, Box → |expr(x; α, ω₀, ω₁)| ≤ C.Z_key` with `U₀ = u₀ + ω₀`, `U₁ = u₀′ + ω₁`,
  `aⱼ = u₀^{(j)}` (`c2_t3d.py:92–95`). `X^a := Dtot X` (total derivative with the profile ODE and `U₁′ = a₂`,
  `c2_t3d.py:43`, `g′ = 0`), `X^b := ∂X/∂U₁`; both via `deriv` of the explicit WP-16 coefficient in one slot.
  `A₀, A₁` = `|∂_{U₀}Flow − c₀|`, `|∂_{U₁}Flow + (5km+q/4)|` (`pb_nlin.py:20–21`); `B₀, B₁` = `∂_{U₀,U₁}` of
  `H = Dtot Flow` minus `c₀′`, resp. `− c₀ + (5km+q/4)′` (`c2_t3d.py:52–60`); these two use `u₀^{(5)}`, so their fields
  quantify over `x ∉ B` (breakpoints of the piecewise-`C⁵` `ψ̂₃, ĥ₂`). `kU, DQ0, DQ1, EA0, EA1` as `c2_t3d.py:108–126`
  (Euclidean pairs; the script's `|cos|, |sin| ≤ 1` ball is weakened to the actual `cos θ, sin θ`).
  Box: IR `|α| ≤ 2.5e-4`, `|ω₀|, |ω₁| ≤ 1e-3`; ZA/ZB `|ω₁| ≤ 0.02`, `|ω₀| ≤ 0.02` for `x < 26`, `≤ ½` from 26.
* norms (`NP3, NH2, NP12, NAB, C0P`, `c3_modx.py`): `‖ζ f‖_W` on `[10.25, 60]`; `NAB` as `≤ NAB·|α|`, `|α| ≤ 10⁻³`.
* Hardy pairs (`c4_hardy.py`): `∃ f` (the per-box sup step function) with the pointwise box bound on Z1, integrability,
  `∫_{Z1} W f² ≤ h²`, `∫_{Z1} W f² Φ ≤ H²`; `C0Hb` directly.
* forcing: `‖χΦ_F‖_ρ ≤ FN0|α| + FN1α² + C3|α|³`, `‖Φ_F‖_{W,[10.25,60]} ≤ FNW…`, `‖ζΦ_F′‖_W ≤ FNWd…`, for
  `|α| ≤ 2.5e-4` (certificates are valid to `10⁻³`), with `Φ_F = GraphOp.PhiF S D α` (uses `D.lamt`).
* Sobolev (`kind = sob`, `SOB_NOTES.md`): pointwise weight facts that WP-21d needs (`KW`: `1/W ≤ KW` on
  `[16.25, 34.25]`; `PSI1W`; `C1W`: `ψ′² − ψ″ ≤ 2C1W`; `c1`, `PHX`, `K12`, `KREG*`: `1/ρ ≤ K` on the region).

**D5. Base sups as parameters (tier 1) + formulas (tier 2).** The lemma takes `P : EISup` (`S0r, S1r, S2r, sI1r, sI2r,
sw16, S0s, supv2, Sall34`) with `SupHyp w P` (their meaning). `sZ, sOR, sg1, sG, S1z, S2z` are formulas of `P` and the
norms inside `Expr` (`ei:42`, `rhs:130–139`). The verifier's formulas in the free variables are `supsV`
(`DerivedSups.lean`); WP-21d proves `derivedSups_statement` (`SupHyp w (supsV C N)`) and `interp_statement`
(`W₁ ≤ (A(B+c₁A))^{1/2}` …, `rhs:241–242`). Because every quantity enters with a nonnegative coefficient, the verifier
form follows by monotonicity (WP-22). The norms in the lemma are the **true** norms `normsOf S w`.

**D6. Modulation interface.** `ModBounds C α a b β N P := √(a²+b²) ≤ AB ∧ |β| ≤ BT_x + BT_c` (`ei:89, 137`). Its 20
constants (`CAB0, CAB0_dlead, MAB, QAB, PHIAB, BETA0, BETA0_dlead, BETA1, QB, BETAF, SF_*`) are `kind = lemma`: tagged
in `ConstS.lean`, no `NumEI` field; their certificate is the modulation lemma (WP-19/20, `Num.Mod`). The verifier adds
`dlead` to `lead` (`constants.py:130–131`); so does `ABx`/`BTx`.

**D7. Boxes.** `EIBox` = (B-a)–(B-d) pointwise, (B-f) = WP-9 `ValidityBox`. `BeBox` = (B-e) with the input constants
`S0V = 0.0153`, `S1V = 0.6` (production env, recorded in `runs/P/rate_table_fin13v4c_a0.00015.json` `args/env`, pinned
in manifest_v38). `KUBox`: `|k u| < 1` on `[10.25, 60]` — the stated non-vanishing of `1 − ku` (`R_WP15_16` F2, `R_K6`
F5; it is part of (GS)). (E0), (E2), (H8), (I3′) are defined (`Hyp.lean`) but are hypotheses of the E/E2 blocks and
the verifier-form corollary, not of the lemma (`ei:122–124, 143`). WP-9's `B1cBox` implies `EIBox`, `E0Box`, `E2Box`
(proof owed in 21d; `B1cBox` uses `derivWithin` on `[−60, 60]`).

**D8. Regularity.** `EIReg D B w` is this package's minimal U-1: `w ∈ C⁴` on `(−1, 61)`, `C⁵` off the finite `B` with
bounded `w⁽⁵⁾`; same for `ψ̂₃, ĥ₂` (piecewise `C⁵`; `SlowData` has only `C⁴`); `{10.25, 16.25, 57, 60} ⊆ B`; even
boundary values `w′(0) = w‴(0) = 0`. To be replaced by WP-19-S's class. The open neighbourhood `(−1, 61)` goes beyond
the chart `|x| ≤ 60`: either WP-19-S restates on `[0, 60]` with one-sided jets, or WP-28 extends `w` (nothing in the
statement depends on `w` outside `[0, 60]`; `ζ(60) = 0`). **RC1 to decide.**

**D9. Tip enclosure.** `−2.25 ≤ σ_tip ≤ −2.249` is a hypothesis (certified `[−2.2490776515195, −2.2490776505754]`,
`c1_cut_sups.py:21`); a `Num.Tip`-type field is not yet in the tree.

**D10. Code conventions kept:** `two_PSI1` (outward `2·PSI1`) wherever the text has `2Ψ₁`, including `𝒟_V`; `F(X) =
max(X^{ZA}, X^{ZB})`, `G(X) = max(F(X), X^{IR})`; `κ` in `L₀` is `KAP` (max of the three); `QUF` multiplies `T_{C0}`,
`T_{C2}`.

**D11. Entries deliberately left out** (not consumed by `_ei_v4`/`L_list`; PLAN §4 rule 4 "unused fields are a lint
failure"): zone ZA/ZB `A0, B0, EA1` (the Hardy integrals replace them), ZA/ZB `kU`, `KAP_OR`, `Z1i`, `Z1o`, `K2`
(E2 block), `DS0–3`, `SA, SB, IA`, `STRIP_*`, `K_rho_16.25` (exact `KR16` used), all `0.001`-level tables.

**D12. Tag grammar.** `@cert file=<abs path> key=<json path> raw=<raw> lit=<literal> dir=<up|down|exact> kind=<c|a|sob|lemma|input|derived>`;
values containing a space are double-quoted; a slash followed by a minus sign is written `/%2D` (Lean would open a
nested comment). `file` is the `source` recorded in `C4` (the `step3nl_v4/` copies, pinned by sha256 in `C4.args.inputs`;
the `step3nl_v4c/` copies are byte-identical, `R_K6` §1). Special keys (recomputed by `check_tags.py` as `c5` does):
`sup/*/-mu1 (…)`, `sup/*/|e1|` (min/max over the five Gårding regions), `1/(1 - tables/0.00025/IR/sup/kU)` (QUF).

## 3. Fidelity checks done (writer side)

* **Expressions [float]:** `tools/fidelity_eval.py` translates the `pp.parens` prints of `Expr.lean`
  (`logs/raw_Print_*.log`) into Python and compares with the verifier's own `_ei_v4` (I0, I2) and `L_list` (L0, L2),
  called read-only in the production environment of `run_v4c.sh`. Mode 1: `eiC` constants, 300 random states in the
  verifier's range: worst relative difference ≤ 6e-15. Mode 2: **every constant randomised in [0.1, 10]** (both sides)
  and O(1) states, 300 trials, so any dropped, duplicated or misplaced term would show at ≥ 1e-3: worst ≤ 4e-15.
  `logs/fidelity_eval.log`. This checks `I₀, I₂, L₀, L₂, Σ_Z, R₅, R_Q, AB, BT, E_{At}, s_Z … S_{2z}` against the code
  term by term; it does not check the code against the text (that is `ei:100–118`, read: same terms).
* **Tags [exact]:** `tools/check_tags.py`: 163 `EIC` tags + 137 `Num` tags; raw re-read from each source file at its key;
  literal safe side in exact rationals; literal = `eiC`; every source pinned (via `C4.args.inputs`, or directly in
  manifest_v38 for the run record); each `Num` tag identical to the `EIC` tag of the same entry. PASS.
* **Closed forms [sym]:** `tools/check_sym.py`: `c̃₁, c̃₁′, c̃₀, e₁, e₀` of `int_garding.py`, `a₂″`, `c₀′`, `(5km+q/4)′`
  typed in `Defs.lean`: residual 0.
* Not checked by a tool: the `Num` field meanings against the certification scripts (read only, §4 table and §5);
  `K0OR`, `K2OR` against `ei:79–80` (read); `supsV` against `rhs:241–252` (read).

## 4. Field ↔ certificate table

All 163 `EIC` entries: `logs/FIELD_TABLE.md` (generated by `tools/gen_table.py` from the same source as the Lean files):
field | where its meaning lives | kind | file | key | raw | lit | dir. Summary: 137 entries have a `NumEI` field
(`c`: 125, `sob`: 12); 20 `lemma` (in `ModBounds`), 4 `input` (`S0V, S1V` in `BeBox`; `FLUX0, FLUX2` in `I3p`),
`two_PSI1` (`a`) and `QUF` (`derived`) in `EIArith`.

Fidelity table "Lean term ↔ text ↔ verifier ↔ keys" (level 0; level 2 likewise in the docstrings of `Expr.lean`):

| Lean (`Expr.lean`) | text | verifier | keys |
|---|---|---|---|
| `AF·W₁² + BF·B²` | `ei:100`, T₂ IR | `rhs:158` | AF, BF |
| `cbar·V₂² + (C1 + two_PSI1·cbar)V₁V₂ + (PSI1·C1 + PSI2·cbar)V₀V₂` | `ei:100`, T₃ | `rhs:159` | TQ c, c_a, c_b (G); PSI1, two_PSI1, PSI2 |
| `V₀·RQ` | `ei:100,110`, T₄ | `rhs:160,145` | TQ IR c, c_a, c_b; k4_*, k3_* |
| `(V₁+KAP_Z1·V₀)(F d010·V₂ + … + hA0·sw16 + HA0·V₀)` | `ei:101`, T₅ Z₁ | `rhs:161–162` | TQ F d*, A1; HD hA0, HA0; KAP_Z1 |
| `(V₁+KAP_IR·V₀)·RWR·(IR d010·W₃ + …)` | `ei:102`, T₅ IR | `rhs:163–164` | TQ IR d*, A1, A0; RWR, KAP_IR |
| `V₀·C0W` | `ei:102`, T₆ | `rhs:165` | C0P, C0Hb |
| `AB·T0·V₀² + AB·TC0·QUF·W₁² + ABx|α|NAB·V₀ + BTx·np3·V₀ + ABx·NP12·V₀` | `ei:103`, T₈–T₁₁ | `rhs:166–167` | T0, TC0, QUF, NAB, NP3, NH2, NP12, modulation |
| `AB(G DQ0·V₀V₁ + G DQ1·V₀²) + AB·V₀·EAt` | `ei:103`, T₁₂ | `rhs:168` | TQ DQ0, DQ1, EA0 (G), IR EA1; HD hEA1, HEA1; RWR |
| `L₀ = FnW(V₁+KAP·V₀) + ABc|α|NAB·V₀ + BTc·np3·V₀ + ABc·NP12·V₀` | `ei:104` | `rhs:107–113` (÷μ) | FNW*, KAP, FN*, C3, PHIAB, BETAF |

## 5. Open points for RC1 (writer's list; none blocks compilation)

1. **V-1** (`R_K6` §5): the σ-box certificates (Gårding MU1, MU2, E1, E0; zone IR tables) leave `x ∈ [10.25, 10.25 + 9.4e-10)`
   uncovered for the profile variables. The fields are stated on all of IR with a doc note. Micah's decision pending.
2. **Forcing fields are composites** (`FN`: S2 `r_half` of the `ψ̃₃` and `h̃₂` residuals on `[0, ∞)` without `χ`, plus S3
   `C3`; `FNW`, `FNWd`: `int_constants_v3.json`). The identity `Φ_F = αR_ψ + α²R_h + (N₀(u₀) − α²Q₂(ψ̃₃))` is [hand];
   it fixes `D.lamt` to the `λ̃` of the residual scripts (`resid_sym.py`, `LAM = lamt`). Reviewer: confirm the norm
   domains (`[0, xChi1]` here, `[0, ∞)` certified — weaker, fine) and the λ̃.
3. Hardy fields use `∃ f` (per-box sup step function). Alternative: an explicit `sSup` function. Reviewer's choice.
4. `KAP_Z1` is certified as `sup ψ′` on Z1; the field states `|ζ′| + ψ′ζ` (equal on Z1 since `ζ = 1`).
5. `c^a`, `c^b` use the generic `Dtot`/`dU1`; K6 used hand partials `cA`, `cU1` (reviewed). An equality lemma (or
   reuse) is owed in 21a; `K6.NumK6.CTables` is superseded by `NumEIT` IR/ZA/ZB `c*` fields.
6. `EIReg` neighbourhood `(−1, 61)` vs chart `[−60, 60]` (D8); evenness assumption for the interpolations.
7. `KUBox` is an extra stated hypothesis (true under (GS)); alternatively derived from the `kU` tables and the boxes.
8. `T0, T2, Q2B` were certified with global profile bounds (`KB, MB, PB, QS` for σ ≥ 8); the fields state the actual
   profile — weaker, fine. `C1W` certified on `[6, 60]`, stated on `[10.25, 60]`.
9. `BoxF` at `x = 26`: the `½` box (the certificate's box starting at 26). `ZA` = `[16.25, 34.25]`, `ZB` = `[34.25, 60]`.
10. The lemma's hypotheses include `NumEIW`, `NumEIT`, `EIArith` for a generic `C`; `EIArith eiC` is closed arithmetic
    to be proved by `norm_num` (21a), so `NumEI` omits it.
11. Not stated here: the verifier-form corollary (`ei:122–124`; needs the E/E2 blocks, WP-20, and the flux lemma, WP-24),
    the level-2 energy identity (21c), the D-4 density route (RC3).

## 6. Hours, lines

About 1.7 agent-hours (07:30–09:15). Lean: Defs 340, ConstS 276, ConstT 267, Const 197, NumW 158, NumT 306, Expr 180,
Hyp 120, DerivedSups 100, EIStatement 100, Print 60 lines (≈ 2,100, of which ≈ 1,200 generated). Plan: 500–900 lines,
5–8 h; the generated constant layer is the difference.
