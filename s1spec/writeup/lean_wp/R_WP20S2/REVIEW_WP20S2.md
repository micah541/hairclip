# REVIEW_WP20S2: independent statement review of WP-20-S2 (E0/E2 blocks, second round)

28 Nov 2026. Reviewer: Fable (independent; wrote only in this directory). No Lean was compiled. Python only (nice 19,
under 800 MB). Labels: [cert] my own exact-rational or sympy-exact recheck on certified inputs; [float] mpmath, not
outward; [read] read off code or a certificate; [hand] hand argument; [est] estimate. Nothing here says step 3 is closed.

Target: `CWFlow/Hairclip/E02S/`, 17 files. All 17 equal `WP20S2/snap/` (`sha256sum -c`, `cmp`) [cert].
Tools and logs: `tools/recheck_literals.py`, `recheck_sym.py`, `recheck_strip.py`, `qbl_route.py`,
`mod_replay_mini.py` (each with a `.log`).

## 0. Verdict

**GO WITH FIXES** for the nl/comm proof round. The S2 fields are faithful to their certificates in form and in
literals, with three defects to fix first (F-1, F-2, F-3). None changes a number. `E0_mod` / `E2_mod` stay interface
statements until unit M (design: `DESIGN_NUMMOD.md`).

## 1. Items

| id | when | item | fix |
|---|---|---|---|
| **F-1** | before nl/comm proofs | Three fields are stated on `x ∈ [0, 34.25]` but certified only for `σ ≤ 32`, i.e. `x ≤ x_χ₁ = 32 − σ_tip ≤ 34.24908`: `NumE0T.drift`, `NumGard.gard`, `NumE02T.far` (`[12, 34.25]`). All three scripts loop `ci in range(8, 32)` in `σ` (`e0_strip_drift.py` stage B, `garding_cert.py:61`, `e2_nlin_regions.py:93`); `e0_strip_drift.json` records `strip_x_hi = 34.24907765` [read]. The sliver `(x_χ₁, 34.25]` (9.2e-4 wide) is uncovered. It is never needed: every consumer carries a factor `χ`, zero from `x_χ₁`. The round-1 review's "regions cover `[0, 34.25]`" was read off the region label | replace `34.25` by `S.xChi1` in the three fields (`Icc 0 S.xChi1`, `Icc 12 S.xChi1`). State boxes (`E0Box`, `H8Box`) stay as they are |
| **F-2** | before nl/comm proofs | The piece statements quantify over all `CE : EIC`, `C : E02C`, and are not provable in that generality. (a) `E0_comm_statement` uses `CE.PHX` (in `stripE0`), whose meaning `φ′ ≤ PHX` is a field of `NumEIW`, absent from the hypotheses; same for `E0_block_statement` and `E02_hair_statement`. (b) `E0_nl` needs `0 ≤ CF_r_abc` (140) and `0 ≤ C3S_abc` (9) to replace a factor by its sup; a field of the form `|R₃| ≤ ½ΣC|h|…` does not give the sign of single coefficients. The other table constants are nonnegative as a consequence of their own fields (`SB, SA, IA, DS*, M_STRIP_*, ALIN_*, CD*, CA*, CB0, C_DR, ND*, NF*`) [hand] | add `NumEIW S CE` to `E0_comm`, `E0_block`, `E02_hair` (as `regSups` already does); add the 149 sign conjuncts to `E02Arith` (a `norm_num` fact at `e02C`), or state the eight pieces at `(eiC, e02C)` only, as `EI_hair_statement` does. `E0_block_of_pieces` then follows unchanged |
| **F-3** | before WP-28; small | `LAMTabs := 0.2561532224577463` is not the certificate double. Exact double `= 576805778605229·2⁻⁵¹`; literal − double `= 9.43e-19`; `Cells.lamtRes` is the exact double; `−LAMTabs ≠ lamtRes` [cert]. `NumSpectral.lamt : D.lamt = −LAMTabs` and the Cells link `D.lamt = lamtRes` cannot both hold. The S2 report's "consistent with `Cells/BSBridge`" is wrong at 1e-18. `numerics_table` passed the tag because it compares `dir=exact` rows as floats | one convention, the exact double (`DESIGN_NUMMOD.md` §8): `LAMTabs := 0.256153222457746299056680072681047022342681884765625`; `numerics_table` must compare `exact` rows as rationals |
| **N-1** | note | `cf` in remainder form is honest. The certificate bounds `T₂(u₀+th)[h,h;h]` for `t ∈ [0,1]`; Lean `R3` is `g(1) − g(0) − g′(0)` for `g(e) = T_c(u₀+eh)[h]`, so `R3 = ∫₀¹(1−t)g″` and `|R3| ≤ ½ sup|g″|`. Checked: `X = 1` coefficients equal `nlin_E0.pkl` `Tc`; `d²/de² Tc(U+eH)[W]` equals the pickled `T2` to 25 digits at 5 random points [float]; `T2` is quadratic in `H`, linear in `W`, and of degree ≤ 2 in `U₂` (`∂³T2/∂U₂³ = 0`) [cert], so the script's expansion `d = 0,1,2` is complete and `h₂` needs no box, as the Lean field has it. The Taylor step is [hand] until the nl round proves it (it needs `1 − kU₀ ≠ 0` on the segment; the box gives it) | none |
| **N-2** | note | `strip`: all four facts are profile-free and true with room [float]: `sup ρ/W` on the strip is 0.412·RW; `√(ρ/W) ≤ 0.9934·SRW`; `∫ρ ≤ 0.9974·IR`; `∫ρ²/W ≤ 0.443·IRW²`; `1/W(34.25) = 2322472.7 ≤ K_W = 2323000` (room 2.3e-4). `K_W` is `e^{ψ(34.25)}` rounded up (`sob_constants_P2.py:256`), so the script's `sup ρ·K_W` does bound `ρ/W`. `SRW` rests on a monotonicity argument written as a comment (`e2_consts.py:108–109`, evaluated at `x = 31.24`) | they could be proved outright in Lean later; keeping them as fields is acceptable |
| **N-3** | note | `B1cBox16` is not yet the bootstrap member: `BSMembers.MemB1c` still uses `B1cBox`. WP-24/28 must switch the member (strict-improvement row `Bb_IR_jet`, ratio 0.7475) or derive `JetBox16` from B1(b) by `regSups` plus one inequality per cell | record in PLAN |
| **N-4** | note | `E0_split` / `E2_split` take all of `NumE0T` but use only the first conjunct of `drift` | optional slimming |
| **N-5** | note | `comm`: `iteratedDeriv 4 χ` has a junk value at the two strip ends (`χ` is `C³`). There `χ′ = χ″ = 0`, so `comCoef0 = 0` and the field holds | none |
| **R-1** | records | Unpinned certificates, as before; `numerics_table` `exact` rule (F-3) | pin stage; tool fix |

## 2. Job 1, question 1: the fields against their scripts

**`drift`** (`e0_strip_drift.py:55–59`). Per box the script takes `ag = 1 − sup|k|·(sup|u₀| + 0.02)` (lower end), then
`CD1 = sup|q|sup|k|/(4ag²)` and so on, and the max over boxes. A box value bounds the pointwise expression with the
pointwise `ag(x, α) = 1 − |k(x)|(|u₀(x; α)| + 0.02)`, because `|u₀| ≤ AMAX|ψ̂₃| + AMAX²|ĥ₂|` on the box. So the pointwise
Lean field is implied by the certificate [read]. `CB1 = 1/AG_MIN` is closed arithmetic in `E02Arith`: holds, room
4.8e-16 [cert]. Usable as stated: `1 − k(u₀ + tw) ≥ ag` when `|w| ≤ 0.02` (`E0Box`). Domain: F-1. No gap between the
`τ`-boxes (stage C) and the `σ`-boxes (stage B): stage B starts at `σ = 8` exactly, not at an `x`-breakpoint, so the V-1
sliver mechanism does not occur [read].

**`strip.RW`**: N-2. Correct.

**`cf`**: N-1. Correct. Regions: each box is assigned to every region it meets (`regions(lo, hi)`), so the closed Lean
regions `Icc` are covered, including the shared endpoints; region 6 ends at `σ = 29`, i.e. `x_χ₀`, as in Lean [read].
The `½` is in the field and in `cubReg*`; `c3s` has it inside the constants (`strip_cubic_v4c.py:69`), and the Lean
field has no `½` there. Both right [read].

**`NumGard`**. `c̃₁ = −9km − q/4`, `c̃₁′`, `c̃₀`, `e₁`, `e₀` equal the `garding_cert.py` expressions exactly, for the
operator **`L`** on `w` (`a₁ = −(5km + q/4)`, `a₀ = ¼ − 3m² − kp`, as Lean `Lop`), twice commuted with `∂`, weight
`ρ` [cert, sympy]. `mu2R` (via `K6.mu1Form` with `P_j = φ^{(j)}`, `a2H`, `a2H′`, `a2H″`) equals `forms(a₂, c̃₁, c̃₀)` to
40 digits at 6 random points [float]. EIS's `c1t = −11km − q/4`, `c0t = −24m² − 7kp − ½` are the same construction for
**`L₁`** (the operator of `v = w′`: `a₁ = −(7km + q/4)`), used with weight `W` in the `E_I` level-2 block [cert]. So
the two differ because the operators differ; both are right. Domain: F-1.

**`alin`, `cdr`, `mstrip`, `c3s`** [read, formulas; cert, expressions].
- `acoef = ∂_{U_i}C_j(u₀) − ∂_{U_i}C_j(0)` is the script's `t_ij(u₀) − t_ij(0)`; the bound `c₁(0) + [0, AMAX]·c₂(A)` is
  the Lagrange form in `α`. The spectral bound of the `(w, w′)` block is stated as a quadratic-form bound: right.
  `|α| ≤ 10⁻³` matches the JSON. Each box lies in exactly one region, so the max over regions is the global sup.
- `mstrip`: `M_STRIP_00` is the sup of the per-box sum `|b₀₀| + |c_dr|`, which bounds the pointwise sum: right.
- `cdrF` equals the script's `c_dr` (and the E0 lemma's formula). The core and the strip are one global integration by
  parts with weight `X = χ²`, so there is no boundary term at `x_χ₀`.
- The Lean text of `TcC0–2`, `cdrF` equals `tc_weighted.pkl` (`C`, `c_dr`) at 40 digits; `comA`, `comB`, `comCoef0–3`
  equal `AB_poly(5)`, `coef_poly(5)` exactly, and `[L, χ]g = −Σ coef_j g^{(j)}` exactly (`recheck_sym.py`,
  independent of `gen_e0t.py`).

**`comm`** [read]. `DS0…DS3 = d3…d0`, with `d_j = sup|coef_j|(ρ/W)^{1/2}`; `SB = sup B⁺ρ/W`; `IA = ∫A⁺ρ`;
`SA = 2∫A⁺ρΦ`, `Φ = ∫_{16.25}^x 1/W` (`PhiHardy(Wt, 16.25, 35)`). All as in Lean. The strip is `σ ∈ [29, 32]`.

**`NumE0N`** [read; hand algebra]. `A₁(u₀) + α(ψ̂₃ − qψ̂₃′) = α²(qĥ₂′ − ĥ₂) + qu₀′ku₀/α_g`, and the `B₁` analogue: the
Lean fields `ra2`, `rb2` are the script's `rem_sq` sums with `χ ≤ 1`, `|cos θ| ≤ 1`. `gabn` is `λ_max^{1/2}` of the
Gram of `(g_A, g_B)`; it does not depend on the sign convention of `cos θ`. Honest norm hypotheses.

## 3. Job 1, question 2: the split and the new hypotheses

- **nl/mod split.** `E0_nl` is provable from `NumE0T` + boxes once F-1, F-2 are in: curvature part (one divergence
  form with weight `χ²`: `alin` and `cf` on the core, `mstrip` and `c3s` on the strip) plus drift part (`cdr`, the
  strip `c_dr` inside `M_STRIP_00`, and the cubic drift with `CD1`, `CD0`, `‖χw′‖ ≤ W₁ + (35/48)I_R^{1/2}S₀ₛ`). I
  re-derived the drift remainder `N_dr2` and its two constants [hand]. `E0_mod` is the E0 lemma without `D_core`; the
  move of `C_dr|α|A²` is legitimate because the lemma's proof bounds `D_core` separately by `C_dr|α|A²` (E0L (iv)), and
  `E02Arith` carries `Π₃^true + (N(α_E) − M_α)α_E ≤ Π₃`. `E2_nl` and `E2_mod` likewise. The four sums are `ring` lemmas.
- **Boxes.** The jet boxes the tables need are all present: `JetBox16` (regions 0–5; E2 `[8, 16.25]`), `H8Box`
  (region 6), `EIBox.Bf` in `σ` for the strip (covers the 9e-4 sliver left of 31.25), `EIBox.Bc` (`|w′| ≤ 0.02` on
  `[16.25, 60]`, for the E2 far table), `E2Box`, `E0Box`.
- **`E02Num`, `NumE0T + 0 < AG_MIN`, `NumEIW`.** Each added hypothesis is true for the hair instance and available
  to the consumers. Nothing is weakened beyond need except N-4. `E02Arith` is still not the full closed arithmetic:
  `NEEDE`, `FNEED` have no link to ingredients (S2c; the report says so).
- **Non-vacuity.** `e02_zero_state` covers the state hypotheses. With F-3 unfixed, `E02Common` and the Cells link are
  jointly unsatisfiable for one `D`; that is the only vacuity risk I found.
- **`E02Arith` at the literals** [cert]: left side `0.0138162123 ≤ 0.01607`; `C_dr ≤ 25 ≤ NEEDE`; `FNEED ≤ 5.72`;
  `N3P ≤ 7.52`; `Π₃ < 1/32`; `1/AG_MIN ≤ CB1` (room 4.8e-16); `(35/48)²IR ≤ XW²` (room 8.6e-17 relative).

## 4. Job 1, question 3: `JetBox16`, `B1c16`

`JetBox16` is the certified quantity of `closure.sramp_sup` (round-1 review §4; not re-derived). `B1cBox16` =
`B1cBox` + the wide box in `wD1`; the five bridges are correct (`wD1 = deriv` on `[0, 34.25]`, interior of
`[−60, 60]`). Open obligation: N-3.

## 5. Job 1, question 4: literals

`recheck_literals.py`: all 227 `@cert` tags re-read; each literal compared as an exact rational with the exact binary
value of the certificate double (or the max over regions for the two Gårding rows): **227 OK, 0 fail** [cert]. All 140
cubic-table monomials of the JSON have a Lean field at or above the certificate. The one defect is F-3.

## 6. Not checked

- The Gårding identity and the route for `garding2_statement` (owed; not part of the nl/comm round). The class
  `SpecClass` is `C³`, piecewise `C⁴`; the proof must not pass through `(Lv)″`.
- `E2_nl` tables `NumE02T` beyond the domain (round 1).
- `Drho.lean`, `ProofsSpec.lean`, `ProofsSups.lean` proofs (compiled; statements read only).
- The profile-free strip facts are [float], not arb.
- Sign of `cos θ` in the modulation forms (`Qfull`): design item, `DESIGN_NUMMOD.md` §10.
