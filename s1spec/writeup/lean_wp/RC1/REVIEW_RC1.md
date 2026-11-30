# Review checkpoint RC1: statements of WP-21-S (E_I lemma) and WP-23-S (Lemma S(A))

25 Nov 2026. Reviewer: Fable, not a writer of either package. Read-only; no Lean compiled; nothing written outside
`lean_wp/RC1/`. Peak memory 45 MB (one read-only rerun of the float fidelity script).

**Verdicts**

| package | verdict | statement fixes required before proofs |
|---|---|---|
| WP-21-S | **GO WITH FIXES** | E-1, E-2 (§2.3) |
| WP-23-S | **GO WITH FIXES** | S-1, S-2, S-3 (§3.3) |

No finding changes a certified number, and nothing found is vacuous. Step 3 is not closed by any of this.
Two items are outside Lean and need Micah's decision: the V-1 sliver is wider than recorded in `R_K6` (§2.4), and
two hypotheses of (A) have no package that discharges them (§3.4).

Labels: [read] read in the file today; [meas] recomputed today; [hand] my argument, not machine-checked; [est].
Short names: `H/` = `/mnt/c/Users/micahw/agents/lean/CWFlow/CWFlow/Hairclip/`; `V/` = `s1spec/step3nl_v4c/`;
`C/` = `writeup/lemmaU/bulk/fix13_v37chain/`; `v44/` = `writeup/lemmaU/bulk/fix27_texts_v44/`;
`ei` = `v44/ei_lemma_v4c_v44.tex`; `SA:` = `v44/lemmaS_A_v44.tex`.

## 0. What was reviewed

- Lean, read in full: `H/EIS/{Defs, Expr, Hyp, DerivedSups, EIStatement, NumW, NumT}.lean`, the head of
  `Const*.lean`; `H/SA/{Defs, Hyp, Statement}.lean`, `Consts.lean` (tags and vectors). Upstream definitions read
  where a statement depends on them: `DefsCutoff`, `DefsEnergy`, `GraphOpDefs`, `Defs2Far`, `BSMembers`,
  `K5JoinStatement`, `K5JoinV2Statement`.
- [meas] All 11 `EIS/` files and all 5 `SA/` files are byte-identical to `WP21S/snap/`, `WP23S/snap/`. Token scan:
  no `sorry`, `axiom`, `native_decide`.
- Texts: `ei:28–150`; `SA:84–139, 176–200`; `v44/chart_lemma_body_v44.tex:17–50`.
- Verifier and certificates: `V/verifier/rhs_iv.py:90–300`, `constants.py`; `V/v4cert/{c1_cut_sups, c2_t3d, c3_modx,
  c4_hardy}.py`, `out/constants_v4.json`, `out/c2_t3d_boxes.json`; `agent_int/v2/int_common.py:114–138`;
  `agent_int/{c4switch/int_s2.py, int_s3.py, v3/int_res3.py, v3/int_constants_v3.json}`; `step3nl/n3_forcing.py`;
  `C/t2_A/rigor/assembly_rep.py:205–240`, `C/t2_A/out/A_interface.json`, `C/n1/out/n1_chart_fin13v4c.json`,
  `step4/p2/out_v33/b0_dprof.json`.
- Not checked: `pb_nlin.box_vals` (base tables; as in `R_K6`); the 20 modulation constants (`kind=lemma`) against
  the modulation lemma; `n1_chart.py` beyond its treatment of the tip; proof feasibility in hours.

## 1. Tools and numbers [meas]

### 1.1 `numerics_table.py --strict --require-pin`

Exit status 1. `SUMMARY: 420 cert rows (411 tags), 101 OK, 287 FAIL, 32 UNREADABLE, 47 legacy, 0 file(s) not pinned`.
Log: `RC1/numerics_table_strict.log`.

| file | OK | FAIL | UNREADABLE |
|---|---|---|---|
| `SA/Consts.lean` | 72 | 0 | 0 |
| `EIS/ConstS.lean` | 0 | 75 | 9 |
| `EIS/ConstT.lean` | 0 | 79 | 2 |
| `EIS/NumW.lean` | 0 | 39 | 5 |
| `EIS/NumT.lean` | 0 | 94 | 0 |
| `K6/NumericsK6*.lean` | 20 | 0 | 4 |
| `Numerics.lean`, `M1Tip.lean` | 9 | 0 | 12 |

- All 287 failures are in `EIS/` and are one message: "lit does not occur in the Lean declaration". This is the
  layout of design D2 (the tag sits on a structure field, the literal is in `eiC`), not a wrong value. The 16
  unreadable `EIS` rows are the special keys (`sup/*/-mu1`, `|e1|`, `QUF`) and the four inputs.
- So the acceptance test of PLAN §1 (AT-core) is not met for WP-21-S by the central tool. The writer's stand-in
  `WP21S/tools/check_tags.py` passes. Fix E-3 below.
- The other 16 unreadable rows and the 47 legacy rows predate these packages (WP-13b migration).

### 1.2 Independent constant checks

Scripts `RC1/tools/spot_eis.py`, `spot_sa.py`; logs `RC1/spot_*.log`. Exact rationals; raw values re-read from the
pinned `step3nl_v4c/` tree, not from the `step3nl_v4/` copies the tags cite.

**EIS.** All 163 `eiC` literals. 159 have a certificate entry: each is strictly on the safe side of `raw`; 158 raws
re-read from the source file at its key (QUF is derived). Each `Num` field named `X` bounds by `C.X` and nothing
else. The 4 inputs equal the production environment. Sample:

| field | dir | raw (source) | literal |
|---|---|---|---|
| `MU1` | down | 0.15552264661840653 | 0.1555226466184065 |
| `MU2` | down | 0.6555212977195294 | 0.6555212977195293 |
| `E1` | up | 5.663177326198366e-06 | 5.663177326198367e-6 |
| `KAP_Z1` | up | 1.282739631948379 | 1.2827396319483793 |
| `T0` | up | 37.184487283229835 | 37.18448728322984 |
| `TC2` | up | 1.2708883534390445 | 1.2708883534390447 |
| `Q2B` | up | 0.00021019013107088645 | 0.00021019013107088648 |
| `PHI34` | up | 9854657.569177367 | 9854657.569177369 |
| `KW` | up | 2323000.0 | 2323000.0000000005 |
| `c1` | up | 0.5804 | 0.5804000000000001 |
| `K12` | up | 992.4 | 992.4000000000001 |
| `IR_c` | up | 6.921919145952417e-05 | 6.921919145952418e-5 |
| `IR_B0` | up | 7.506342186047733e-06 | 7.506342186047734e-6 |
| `IR_kU` | up | 1.9793555914304765e-06 | 1.979355591430477e-6 |
| `ZA_d110_b` | up | 10.0893632870866 | 10.089363287086602 |
| `ZB_B1` | up | 1.1424148909852662e-10 | 1.1424148909852663e-10 |
| `hA0` | up | 1.2148151381215209e-11 | 1.214815138121521e-11 |
| `HEA1` | up | 1.3028030344604403e-09 | 1.3028030344604405e-9 |
| `C0Hb` | up | 1.9000017287466433e-42 | 1.9000017287466436e-42 |
| `NAB` | up | 0.2734670762116986 | 0.27346707621169863 |
| `NP12` | up | 1.71683424471761e-07 | 1.7168342447176103e-7 |
| `FN0` | up | 7.9325012815966e-07 | 7.932501281596601e-7 |
| `C3` | up | 12.104385241866112 | 12.104385241866114 |
| `FNWd2` | up | 0.002603 | 0.0026030000000000003 |
| `CAB0` | up | 3.708257098467069 | 3.7082570984670693 |
| `SF_beta_3` | up | 1.977836984896118e-10 | 1.9778369848961181e-10 |

- The Sobolev-type constants carry 4 digits. Recomputed in 30-digit floats [meas, float]: `e^{φ(1,2,4,8,12)}` =
  1.48713, 2.07717, 5.22196, 56.9150, 992.321 (fields 1.488, 2.078, 5.222, 56.92, 992.4); `φ′(34.25)` = 1.08220
  (1.083); `c₁` sup 0.580307 (0.5804); `e^{ψ(34.25)}` = 2322472.7 (2323000); `c_{1W}` sup 0.847671 (0.8477);
  sup `ψ′` 1.304835 (1.305); `Φ(34.25)` = 9854656.46 (9854657.57). All covered.
- `EIArith eiC` holds in exact rationals: `2·PSI1 = two_PSI1` exactly; `(1 − IR_kU)⁻¹ ≤ QUF` with 6.1e-16 to spare.
- Not exact: "`eiC` = the verifier's values". The literal is the shortest decimal of the verifier's double. As an
  exact real, 75 of the 157 upper-bound literals lie below that double and 82 above (by less than half an ulp).
  Every one is still above `raw`, so `Num.EI` is sound. It matters only if WP-22 states the cell certificates
  on the Lean expression: see N-3.

**SA.** All 72 tagged literals against the arb endpoints or JSON doubles: none is on the wrong side by more than an
ulp, but **12 are below the certificate's double by a fraction of an ulp** (fix S-2). 60 of 72 have relative slack
below 1e-12 (fix S-3).

**Leaf arithmetic of (A)** recomputed in 60-digit floats from the Lean literals [meas, float]:

| check | margin |
|---|---|
| `Ê ≤ (1.2004e-6, 1.0442e-4, 0.056789)` | ×1.0000795, ×1.0000664, ×1.0000123 |
| `C0₀,₁`, `C1₀,₁` against the display values | ×1.0000504, ×1.0000528, ×1.0000310, ×1.0000111 |
| `C0₂ ≤ 116.3593`, `C1₂ ≤ 0.2605999` at `4N₂^ref` | ×1.00000059, ×1.000000094 |
| B2′: 0.0153, 0.6, 0.11, 0.52 | ×2.1225, ×5.7850, ×5.4558, ×4.4465 |
| Lemma z1 `S1(2Ê) < 0.148` | ×1.00985 |
| ramp box: `f`, `z₀`, `z₁`, `y f_y` | ×7.0205, ×17.093, ×1.2011, ×1.1845 |

These agree with the writer's values.

### 1.3 The verifier-agreement claim (`I₀, I₂, L₀, L₂` to 6e-15)

Inspected `WP21S/tools/fidelity_eval.py` and reran it read-only (1.3 s, 45 MB; nothing written under `V/`).

- It parses the `pp.parens` prints of the compiled Lean definitions, so it tests what was compiled.
- It calls the production `_ei_v4` and `L_list` in the environment of `run_v4c.sh`.
- Mode 1 (literals of `eiC`, 300 states): worst relative difference 4.0e-15 (`I₀`), 5.8e-15 (`I₂`), 2.4e-15 (`L₀`),
  2.8e-15 (`L₂`). Mode 2 (every constant random in [0.1, 10] on both sides, 300 trials): 3.0e-15, 3.7e-15, 2.0e-15,
  2.1e-15. Same numbers as the writer's log. **The claim holds** [meas, float].
- Limits: it is a float check. It tests the expressions `Expr.lean`, not the meaning of any `Num` field, and not
  `K0OR`, `K2OR`, `supsV`. `P.S0r` is set to 0 in the test because no expression reads it.

## 2. WP-21-S

### 2.1 Statement against text and verifier [read]

| item | Lean | text / code | result |
|---|---|---|---|
| direction and negative terms | `pair0 ≤ −MU1·V₀² − ½V₂² + I₀ + L₀ + K₀^OR`; level 2 likewise | `ei:95–96` | same |
| `v_τ` | `ζ · ∂ₓ(Lw + Φ_F + N(w) + M)` | `ei:63, 77` | same; equals `K5.pairRHS` after `u₀ + w = u` |
| `D₂v` | `v⁗ − 2ψ′v‴ + (ψ′² − ψ″)v″` | `ei:73` | same |
| `K₀^OR`, `K₂^OR` | `Defs.lean:293–305` | `ei:79–80` | same terms, same signs |
| `I₀, L₀, I₂, L₂, Σ_Z, R₅, R_Q, AB, BT, E_At` | `Expr.lean` | `ei:100–118`; `rhs_iv.py:130–192, 104–117` | term by term the same; §1.3 |
| derived sups `s_Z … S_2z` | `Expr.lean:44–56` | `ei:42`; `rhs_iv.py:130–142` | same; each is a true bound under (B-e) [hand] |
| norms | `normsOf`: `‖(χw)^{(j)}‖_ρ` on `[0, 32 − σ_tip]`, `‖v^{(j)}‖_W` on `[10.25, 60]` | `ei:40` | same |
| zone boxes | `BoxIR`, `BoxF` (split at 26, `½` from 26) | `c2_t3d.py:144–148`; boxes file | same; box 390 starts at exactly 26.0 [meas] |
| `X^a`, `X^b`, `B₀`, `B₁`, `DQ`, `EA` | `Dtot`, `dU1`, `B0C`, `B1C`, `DdQ … DEB` | `c2_t3d.py:43–66, 92–126` | same rules; `cos, sin` weakened from the ball `[−1, 1]` to the true values |
| transport `T₀, T₂, T_C0, T_C2, Q_2B` | `NumW.lean` | `c1_cut_sups.py:101–116` | same; the certificate bounds a superset (profile tail bounds) |
| norms `NP3, NH2, NP12, NAB, C0P` | `∫_{10.25}^{60} W(ζf)²` | `c3_modx.py` | same domain, same `ζ`; `ψ₁ = p`, `|ψ₂′| ≤ |k|` |
| Hardy pairs | `∃ f ≥ |·|` with `∫Wf² ≤ h²`, `∫Wf²Φ ≤ H²` on `[16.25, 57]` | `c4_hardy.py` | same; see E-1 |
| tier-2 sups `supsV`, `interp_statement` | `DerivedSups.lean` | `rhs_iv.py:241–265`; `constants.py:99–102` | same regions and constants; each inequality is true under the stated fields [hand] |

Vacuity and junk values:

- Nothing is vacuous. Every hypothesis is satisfiable by a smooth small `w`, and the `Num` fields are certified facts
  (modulo §2.4).
- Integrals: under `EIReg` the integrands are bounded and piecewise continuous, so no integral is a junk 0. The
  junk values of `ζ⁗` and of fifth derivatives at the finite set `B` have measure zero.
- `√`: every square root has a nonnegative argument. No `rpow` occurs.
- Division: `1 − ku` is covered by `KUBox`. **`1 − ku₀` is not covered on `[16.25, 60]`**: fix E-2.

### 2.2 The open points

| # | point | decision |
|---|---|---|
| 1 | V-1 sliver on the IR and Gårding fields | **Keep the fields on the full zones.** The lemma needs them there, and shrinking a zone would move a sliver into every proof. The certificate gap is wider than recorded: §2.4. The proofs may start; `Num.EI` must not be called certified until a sliver stage exists (Micah's go). |
| 2 | forcing fields rest on a hand identity for `λ̃` | **Keep the fields.** They are statements about Lean's `Φ_F`, which is what the lemma needs. `λ̃` is not an issue: `D.lamt` is a free field and `β` is defined by it; the fields are true for the `D` whose `lamt` is the scripts' `LAMT = −0.2561532224577463` (`step3/gen_hs3.py:19`), exactly. The norm domains are right (`[0, ∞)` certified, `[0, 32 − σ_tip]` stated). **The identity is not written in the v44 texts and one link is only a float print**: §2.4, V-2. |
| 3 | `EIReg` on `(−1, 61)`, chart on `[−60, 60]` | **Keep the open neighbourhood.** Every object of the statement depends on `w` only through `[0, 60]`, apart from the two-sided derivatives at the single point `x = 60` in `EIBox.Bc` and `BeBox`. Owed, and to be listed in WP-19-S / RC3: (i) an extension lemma (degree-4 Taylor extension beyond 60; `60 ∈ B`), (ii) a congruence lemma "the statement for the extension gives the statement for `w`". The K5 join's `u` is arbitrary outside `[−60, 60]`, so (ii) is needed for the `d/dτ` form. |
| 4a | `|ku| < 1` as a hypothesis | **Replace by table fields** (E-2). With `ZA_kU`, `ZB_kU` added, `KUBox` follows from `EIBox` and can be dropped. |
| 4b | `σ_tip ∈ [−2.25, −2.249]` as a hypothesis | **Accept.** It is a step-1 fact about `S`; WP-28 discharges it from the tip field. The doc should cite the step-1 certificate, not `c1_cut_sups.py:21` (a script line). The interval is used correctly: `≥ −2.25` gives `supp χ ⊂ [0, 34.25]`, `≤ −2.249` gives `χ = 1` on IR. |
| 5 | pairing at one time instead of `d/dτ` | **Accept.** It is the modular form. Level 0 composes with the compiled `k5_join_v2_statement` (after point 3 (ii)); the level-2 identity is WP-21c and stays owed. |
| – | Hardy fields as `∃ f` | accept, with E-1 |
| – | `KAP_Z1` stated as `|ζ′| + ψ′ζ` | accept (equal on Z1) |
| – | `c^a`, `c^b` through generic `Dtot` | accept; the equality with K6's `cA`, `cU1` is owed in 21a |

### 2.3 Fixes

**Required before WP-21 proofs.**

- **E-1. Sign of the six Hardy constants.** `hd_A0`, `hd_B0`, `hd_EA1` bound `∫Wf² ≤ C.hA0²` and so on. For a
  generic `C` this does not give `0 ≤ C.hA0`. Take `C = eiC` with `hA0` replaced by `−hA0`: all hypotheses of
  `EI_level0_statement` hold and the right side loses `2hA0·s_{w16}(V₁ + κ_{Z1}V₀)`. So `EI_statement` as written
  (for all `C`) is not provable and probably false. `EI_hair_statement` is unaffected. Fix: add
  `0 ≤ C.hA0 ∧ 0 ≤ C.HA0` (and the `B0`, `EA1` pairs) to the three fields, or state them as
  `√(∫Wf²) ≤ C.hA0`. All other constants are forced nonnegative by their own fields or enter only through
  `AB`, `BT_x + BT_c` [hand, checked constant by constant].
- **E-2. Non-vanishing of `1 − ku₀` on `[16.25, 60]`.** `E_A`, `E_B`, `A₁(u₀)`, `B₁(u₀)` divide by `1 − ku₀`. On IR
  the field `IR_kU` (box contains `ω₀ = 0`) gives it. On ZA, ZB the `kU` rows were left out (design D11), and
  `KUBox` speaks of `u`, not `u₀`. Without it the identity `A₁(u) − A₁(u₀) = −w + Q_u w′ + E_A w` behind T₁₀, T₁₂
  cannot be proved on Z₁ ∪ OR. Fix: add fields `ZA_kU`, `ZB_kU` (`constants_v4.json` `TQ[0.00025][ZA|ZB][kU]`,
  values 1.7038567223792715e-09, 1.9516484546724287e-22) and `ZA_kU < 1 ∧ ZB_kU < 1` to `EIArith`. This is the
  recipe of `R_K6` F5.

**Required before WP-21a is accepted (not before proofs start).**

- **E-3.** Make `numerics_table.py` read the `EIS` layout (tag on the field, literal in `eiC`, the three special
  keys), or move the tags to `eiC`. Until then `check_tags.py` is the recorded stand-in.
- **E-4.** Extend the V-1 doc note to the fields listed in §2.4.

**Notes (no action before proofs).**

- N-1. `EISup.S0r` is read by no expression; `NumEIT.FN` is consumed only by the modulation lemma (`ModBounds`),
  not by WP-21. PLAN §4 rule 4 calls unused fields a lint failure: move `FN` to `Num.Mod`, drop or justify `S0r`.
- N-2. `ModBounds` and its 20 constants are an interface with no certificate in this package. Until WP-19/20
  deliver it, `EI_hair_statement` is conditional on it; say so wherever the lemma is quoted.
- N-3. For WP-22: `eiC` is not literally the verifier's doubles (§1.2). If cell certificates become hypotheses on
  Lean expressions, either write the literals as outward 17-digit decimals of the doubles or prove the comparison.
- N-4. The tags cite `step3nl_v4/…` copies; the pinned tree is `step3nl_v4c/`. The raws agree [meas]. Same
  records item as `R_K6` F2(b).

### 2.4 Certificate side (outside Lean; Micah's decision)

- **V-1, extended [read, meas; effect est. negligible].** `R_K6` recorded one sliver at `x = 10.25`. The same
  mechanism (`sig_of_x` uses the upper end of the tip enclosure; a σ-box covers only `σ ≥ sa`) acts at every
  breakpoint where the *box* or the *table* changes:
  - `x = 10.25`: uncovered for the profile variables. Affects the Gårding fields, all `IR_*` fields, and the
    profile-dependent integrals of `c3_modx.py` (`NP12`, `NAB`, `C0P`; there `ζ ≤ 10⁻³⁶` on the sliver).
  - `x = 16.25`: the points `[16.25, 16.25 + δ)` are covered only by the last IR box, whose state box is `10⁻³`.
    The `ZA_*` fields claim the box `0.02` there. Same for the three Hardy pairs.
  - `x = 26`: box 389 (`[25.975, 26.000000000944]`) uses `|ω₀| ≤ 0.02`, box 390 starts at 26.0 with `½`
    (`c2_t3d_boxes.json`). The points `[26, 26 + δ)` have only the `0.02` box; `BoxF` claims `½`.
  - `x = 34.25`: covered by the last ZA box, so the separate `ZB_*` fields are formally uncovered on the sliver.
    Harmless for the lemma, which only uses `max(ZA, ZB)`.
  - `δ ≤ 9.4e-10`. `x = 60` is covered.
  The sliver stage proposed in `R_K6` (option (a)) should therefore cover four left ends with the *right-hand*
  box, plus the left ends of `c3_modx` and `c4_hardy`. Seconds of compute; new files; needs Micah's go.
- **V-2, forcing identity [read].** The three forcing fields combine three certificates through
  `Φ_F = αR_ψ + α²R_h + (N₀(u₀) − α²Q₂(ψ̂₃))`. This is exact algebra provided the `Q₂` of `resid_sym.py`
  (`q2_derivs.pkl`) is the `α²` Taylor coefficient that `n3_forcing.py` removes. The only check of that is
  `n3_forcing.check_Q2`, a float print with no assertion. The identity itself is not stated in `v44/`.
  Owed: one exact sympy identity and one sentence in the text round. No Lean change.

## 3. WP-23-S

### 3.1 Statement against text and chain [read]

| item | Lean | text / chain | result |
|---|---|---|---|
| (D1) | `E′ + γ′E + r a_c X ≤ 𝔰 + 2√E·√F2 + coup(τ) + oh` | `SA:117–126` | same; `a_c` exact, the chain's `amin_c` is its lower bound, so Lean's `C0`, `C1` are not larger |
| rule (R-sup) | `rsup`, `EhVec` | `SA:304`; `assembly_rep.py:210–218` | same, recursion in `j` the same |
| `C0`, `C1` | `(Ê + D^src)/(r a_c)`, `(2F²/γ′ + ĉ + oh + D^s)/(r a_c)` | `assembly_rep.py:235–236` | same: T-1 as the writer settled it |
| `D^c ≤ D^src` | – | `assembly_rep.py:237` (assert) | present in the chain |
| slope equation | `V_τ = −cV_s − e^{−4s}(∂_s² − 5∂_s + 6)G`, `G = 𝔞(V_ss − V_s) + 𝔟V_s²` | `SA:88–92` | re-derived by hand from `V_t = −∂_r²(𝔞V_rr + 𝔟V_r²)`: same, including the sign of the drift [hand] |
| boxes | `SAHyp.box_*` | `SA:97–102` | same numbers |
| H-J-W | windows, `J_m(1 + κ_J) + s_m T`, `m ∈ {0,1,2,4}` | `SA:183` | same |
| datum | `shell(14,60) + shell(60,700)`, thresholds `(1e-8,1e-6,1e-3)`, `(1e-6,5e-6,1e-5)` | `SA:312`; `AI` `IC` | same |
| core Sobolev | `S0core`, `S1core` | `SA:108`; `assembly_rep.py:226–227` | same |
| `SA_int_statement`, `SA_lemmaD_statement` | generic | – | both true as stated; hypotheses sufficient (`E ≥ 0`, `Ĝ ≥ 0`, `ĉ + oh ≥ 0`; `D^src ≥ 0` follows from the window of length 0) [hand] |
| `SA_F1_statement` | (BΦ) from (b) | `flux2_lemma_v44.tex:200` | immediate |

Vacuity and junk values:

- The junk-value audit of design D-13 is right: `ChartIdAt` only where `Y(σ) > 14`, `CoreChart` only where
  `σ + yShift < 60`, the slope equation only in the open rectangle. With these guards the hypotheses are
  satisfiable by the true flow.
- `SA_level_statement` is not vacuous: the `∃ 𝔰` is tied to (D1), the damped bound and (D2) together.
- `rpow`: only `60^p`, `28^p`, `y^p` with positive base. `√` arguments are nonnegative.
- `SAHyp` does not state `700 ≤ Ymax(τ)`. Not a soundness issue (all hypotheses are about `B.f` as defined), but
  the true flow satisfies `smooth` only because `λ` decreases. `SA_rampBox_statement` has it explicitly.

### 3.2 The open points

| # | point | decision |
|---|---|---|
| 1 | (D2) with `D^src` as window constant | **Accept.** It is what `C0` consumes; it is implied by the text's `D^c` form and by the chain's assert. |
| 2 | ramp source `𝔰` existential | **Accept**, for the reason in §3.1. |
| 3 | slope equation and chart identification as hypotheses | **Accept for the WP-23 proofs.** The equation is the right one. But no package of `PLAN_CORE_v2` discharges either: §3.4. |
| 4 | part (e) only (BΦ) | **Accept**, on condition that WP-24's statement file states the shell norms `N̄_l, M̄_l` and RC for WP-24 checks them against `SA:137`. |
| 5 | ramp and outer tables deferred to WP-23a | **Accept**, with S-3: the tables become 23a's own fields, and the target constants need room. |
| – | `∃ λ̃` with `|λ̃ + p/4| ≤ D_L` | accept; `λ̃ = −0.2561532224577463` meets it with equality (`0.2561532224577463 − 0.25615 = 3.2224577463e-6`) [meas] |
| – | `∃ c_θ` constant, `|c_θ| ≤ 1` | accept; the ray direction is fixed (inherited justification, `SA:348`) |
| – | smoothness on the closed rectangle; (D1) at every interior `τ` | accept |

### 3.3 Fixes required before WP-23 proofs

- **S-1. `DProfFacts` stops at `[14, 28]`; the ramp chart lives on `σ ∈ [14 − 2⁻¹⁹, 28 + 2⁻¹⁹]`.** For `y ∈ [14, 28]`
  the chart point can have `σ < 14` or `σ > 28` (`Y′ > 0`, `|Y − σ| ≤ 4.4e-10`), and there `d` is unbounded by the
  hypotheses. `SA_rampBox_statement` is then not provable, and the conversion lemma of 23a lacks the `d`-norms on
  the slivers. The chain has them: `assembly_rep.py:82, 88` adds `N1` `dB0_slivers.W` to the `W`-norms and takes
  the max with `dB0_slivers.sup`. Fix: state `ramp` on `Icc (14 − ws19) (28 + ws19)` (same four literals: the
  sliver sups 9.0710e-6, 1.82087e-5, 3.68553e-5, 7.49569e-5 are below `dR0..3` [meas]; add the second tag clause),
  and state `wnorm` on the same interval with `dW_m +` the sliver values 3.2821366389934516e-22,
  3.759771677011874e-24, 1.6050000447307436e-26, 9.723853581648512e-31 (rounded up), as `AI` `B0.W_ramp` does.
- **S-2. Twelve literals are below their certificate.** Where the JSON stores a plain double, `gen_consts.py`
  copies its shortest decimal text. As an exact real that text can be below the double. It is for `abar`,
  `betabar`, `chiR2`, `XR1`, `XR2`, `b32R`, `db22R`, `epsR`, `dR0`, `dR2`, `dC3`, `dW3` (relative 3e-19 to 7e-17).
  The certified statement is "≤ the double". Fix: write the outward decimal (next digit up). `extract_sa.py`
  (`parse_float=str`) and `numerics_table.py` compare against the text and so report these as OK; both should
  compare against the exact binary value. The `EIS` generator already does.
- **S-3. The target constants `SAlit` have no room.** `γ′, F², Ĝ, κᵒ, D^src, D^s` are outputs that 23a/23b must
  *prove* from their own table fields (design D-2). Their literals sit within 1e-15 (relative) of the chain's arb
  endpoint. A Lean derivation that sums table literals, each rounded outward, overshoots such a target. Fix:
  round the 24 output literals of `SAlit` (`gp`, `F2`, `Dsrc`, `Ds`: 3 each; `Ĝ`: 3; `κᵒ`: 9) outward at relative 1e-9 and rerun the leaf check. The thinnest leaf
  margins are 9.4e-8 (`C1₂`) and 5.9e-7 (`C0₂`), so 1e-9 fits [est: sensitivities are of order 1]. The input
  literals (hypotheses) stay as they are, apart from S-2. Alternative: 23a proves (D1) for a record `K` given by
  explicit formulas of its fields, and the leaf is restated at that `K`. Either way this must be decided before
  23a starts, because `SA_leaf_statement` is tied to `SAlit`.

Notes:

- N-5. `BSConsts` doc (`BSMembers.lean:64`) quotes `C0₁ ≤ 1.6635e-4`, `C1₁ ≤ 7.6840e-8`; the leaf has `1.6626e-4`,
  `5.5258e-8`. Different data points, presumably; the doc should say which.
- N-6. Text items T-1 to T-4 and chain record F-1 of the writer are confirmed as described [read]; they go to the
  text round.

### 3.4 Plan gap (Micah's decision)

- `SAHyp.slope` (the far-field slope equation in the ray chart) and the exact identity inside `RampChart` /
  `CoreChart` (Lemma C:lem:id) are hypotheses, and `PLAN_CORE_v2` §2 has no package that proves them. WP-16 did
  the tip chart only. Unless two packages are added (ray-chart equation; chart identification), the assembled
  theorem keeps them as hypotheses.
- The certified part of the chart (C:lem:bd, `n1_chart`) holds under the verifier's sups of `|w|, |w′|, |w″|`;
  `RampChart` hides that dependence. Whoever discharges it needs those sups as inputs.
- `ChartIdAt` uses `σ_L = x − 2.2490776515` (fixed decimal) in `D = σ d/dσ`, `U(σ)` and `d`; the chart lemma's `σ`
  is the arclength `x + σ_tip`. They differ by up to 9.5e-10, and the chart literals have no slack. `n1_chart.py:46`
  takes the hull of both shifts, so the certificate may already cover the Lean reading; this has to be checked
  line by line when the discharging package is written. Not checked here.

## 4. Summary of actions

| who | action | blocks |
|---|---|---|
| WP-21-S writer | E-1 (Hardy signs), E-2 (`ZA_kU`, `ZB_kU`, `EIArith`) | start of 21a/21b/21d |
| WP-23-S writer | S-1 (`DProfFacts` domain and sliver norms), S-2 (12 literals), S-3 (pad `SAlit` or restate the leaf) | start of 23a |
| WP-13b | `numerics_table.py`: `EIS` layout, special keys, exact binary comparison of JSON doubles (E-3, S-2) | acceptance of 21a, 23a |
| WP-19-S / RC3 | extension and congruence lemmas for `EIReg` (point 3) | 21c, WP-28 |
| Micah | sliver stage for V-1 at 10.25, 16.25, 26, 34.25 and the integral stages; V-2 sympy identity and sentence | calling `Num.EI` certified |
| Micah | packages for the ray-chart slope equation and for Lemma C:lem:id (§3.4) | unconditional (A) |

After E-1, E-2 and S-1 to S-3 the statement files need only a recompile and a re-run of the writers' own checks;
a second full review is not needed. A diff check of the five changed declarations is enough.
