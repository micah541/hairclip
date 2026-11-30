# REVIEW_WP20S: independent statement review of WP-20-S (E0/E2 inner energy blocks)

28 Nov 2026. Reviewer: Fable (independent; read-only except this directory). No Lean was compiled. Python only
(nice 19, < 200 MB): `tools/recheck_wp20s.py`, log `tools/recheck_wp20s.log` (26 checks PASS, 1 NOTE).
Labels: [cert] my own exact/arb recheck on certified inputs; [read] read off code or a certified JSON; [hand] hand
argument, not machine-checked; [est] estimate. Nothing here says step 3 is closed.

Target: `CWFlow/Hairclip/E02S/` (8 files; sha256 of all 8 equal `WP20S/snap/SHA256SUMS` [cert]). `raw_*_F.log`: 0 errors,
0 warnings in all 8 [read].

## 0. Verdict

**GO WITH FIXES.** No statement is false as far as I can find, the Lean right sides equal the verifier's, and every
literal I rechecked is on the safe side. But the two block statements are **not yet provable from their hypotheses**, for two
separate reasons: (i) the known DESIGN-6 gap (no meaning fields), and (ii) a **new one, B-1: the E0 block has no jet box
on `[0, 10.25]`**, although its cubic table needs one. Proofs of `E0_rest`, `E0_comm`, `E2_rest`, `E2_comm` must wait for
WP-20-S2 (spec in §6). `E0_lin`, `E2_lin`, the two split identities, `E02_regSups_statement` and `E02Arith` can be proved
now.

DESIGN-6 decision: **option (a), in a split form** (§5): meaning fields for the nonlinear/commutator/strip tables and for
the Gram-level modulation data; the composite modulation constants (`LOOPC`, `HOB`, `H12*`, `DAB`, `PI3T`, `NEEDE`,
`FNEED`) get **no** meaning field: they become closed arithmetic over ingredient fields. Until the modulation algebra is
proved, the modulation piece is isolated as its own named sub-statement (so option (b) is used for one piece only, and
only temporarily).

## 1. Items

| id | sev. | item | fix |
|---|---|---|---|
| **B-1** | fix before proofs | `E0_block_statement` / `E0_rest_statement` lack the `cubic_E0fine` jet box on `[0, 10.25]`. The table `CFr_abc` is certified for `\|w\|, \|w′\| ≤ 0.01`, `\|α\| ≤ 10⁻³` on **all seven** regions (`cubic_E0fine.py:5–6`, JSON `eta0 = eta1 = 0.01`) [read]. The E0 hypotheses give: `E0Box` (`\|w\| ≤ 0.02` on `[0,34.25]`, not 0.01, no `w′`), `EIBox.Bb` (`10⁻³` on `[10.25,16.25]`), `H8Box` (`[16.25,31.25]`). `E2Box` is not an E0 hypothesis. So on `[0,10.25]` nothing bounds `\|w′\|`, and `\|w\|` only by 0.02. The verifier does assert it (see T-3 below). Same root as T-3; the text's B1(c) has the same hole on `[8,10.25]` for E0 (0.01 needed) and E2 (10⁻³ needed) | one box `JetBox16` on `[0,16.25]` (§4) in both blocks |
| **F-1** | fix (S2) | DESIGN-6: ~30 constant groups without meaning; four sub-statements unprovable | §5, §6 |
| **F-2** | fix (S2) | `E02Arith` is stated on composites (`PI3T`, `NEEDE`, `FNEED`) that have no meaning, and it does not encode "`N(α) = c₀ + c₁\|α\|`, `c₁ ≥ 0`" (E0 lemma (iv), l.75), which the step `(N(α) − 25)\|α\| ≤ (N(α_E) − 25)α_E` needs. Also `PI3T` (cert `0.0103853595075061`) is **below** what Lean would recompute from its own outward literals `EPS1 = 6.6452e-5`, `XU3 = 1.02385e-5` (by ~3·10⁻⁸; slack to `PI3` is 2.25·10⁻³, so harmless) | restate over ingredient fields: `n₁₂₃(β₁₂c + d_lead) + ½H₃₃(ε₁n₃ + X) + (c₀ + c₁α_E − M_α)α_E ≤ Π₃`, `c₁ ≥ 0`; forcing sum likewise |
| **F-3** | fix (small) | `u3res` and `λ̃`. `D.lamt` is a free field; nothing pins it. The certificate's `u₃ = (L* − λ̃)f₃` uses `λ̃ = −0.2561532224577463` (`f₃` is built for it). If `NumSpectral` is discharged with `D.lamt = −0.2561532` (verifier `LAMT`), `u₃` gains `δλ·f₃`, `δλ = 2.2458·10⁻⁸`: `‖u₃‖` moves by ≤ 4.37·10⁻¹⁰ (EPS1 slack 4.93·10⁻¹⁰: passes, thin) but `\|⟨u₃,g₀⟩\|` moves by ≤ `δλ·G₃₃ ≤ 7.5·10⁻¹⁰`, and the XU3 slack is only 8.6·10⁻¹¹ [cert numbers; identification `⟨f₃,g₀⟩ = G₃₃` [read]]. The report's "inside `ε₁ − r₃`" covers EPS1 only | either state in the docstring/`Num` that `D.lamt` **is** the certificate double (then Cells must use `D.lamt ≤ −0.2561532`, safe direction, `e2_consts.json a_LAMT`), or raise `XU3` to `1.0240e-5` (cost 2.4·10⁻⁸ on `Π₃^true`). I recommend the first |
| **F-4** | fix (S2) | `garding2` and `drho` are stated as function-space hypotheses but are **not spectral**: they are an integration-by-parts identity plus pointwise sups (`sup(−μ₂)`, `sup\|e₁\|`, `sup\|e₀\|` in `garding_cert.json`; `sup 2\|φ′\|`, `sup\|φ′² − φ″\|` in `e2_consts b_Drho`). As stated, `garding2` on the `C³`/piecewise-`C⁴` class also hides the density step (fix15 D-4) | make them theorems: `Num` fields = the pointwise sups; `drho` needs no profile data at all (`φ` is explicit; my arb recheck: 2.164449022, 1.160661195 [cert]) |
| **F-5** | fix (text+Lean) | T-3, confirmed and widened (§4) | §4 |
| **N-1** | note | `SpecClass.tip` asks `C⁵` near 0; `C⁴` + even is enough for the certificates. Harmless (smaller class), but it forces `E02Tip` (`w ∈ C⁵(−1,1)`), which needs `ψ̂₃, ĥ₂ ∈ C⁵` near 0: true only if no `c4fun` breakpoint lies in `(−1,1)`; `SlowData` gives `C⁴` only. Either weaken to `C⁴` or record the obligation for WP-19 | choose in S2 |
| **N-2** | note | `Nop_zero_hasDerivAt` docstring says "vanishes to second order"; the statement is "first derivative along a line is 0". Wording | docstring |
| **N-3** | note | `E0_lin`/`E2_lin` carry all of `E02Common`; they need only `spec`, tip enclosure, `reg`, `tip`, `cons` | optional slimming |
| **N-4** | note | E0 budget: `Π₃ + …` uses `C_dr` (drift part of `⟨χN(w),w̃⟩`) inside `Π₃`; `alin` is the curvature part (T-5 of the report, agreed [read `e0_strip_drift.py:7–9`]). The S2 split must carry `C_dr\|α\|A²` explicitly (§6) | S2 |
| **R-1** | records | Unpinned certificates (agree with the report): θ-certificate, `garding_cert.json`, `agent_mod/mod_forms.json`, `run_v4c.sh`; `cubic_E0fine`, `e0_lemma_consts`, `e2_consts` only transitively | pin stage later |
| **T-a** | text | E0L:54, :57 display roundings down (report T-1, T-2): confirmed [read]. `closure.py:87` label "`[10.25,16.25]`" for a bound that is in fact on `[0,16.25]` → RECORDS_ERRATA (code is pinned) | text round |

## 2. Question 1: fidelity

**Block statements vs verifier.** I read `Expr.lean` against `rhs_iv.py:191–219, 255–306` and `L_list` (`:100–117`) term by
term: `neg0`, `alinE0`, `modE0`, `cubE0` (key → monomial map of `:29–37`: two highest-order factors as `ρ`-norms, the rest
as region sups), `h8E0`, `stripE0` (with `Φ₁`, V4B branch), `qbE0`, all eight lines of `R0add`, `Dq`, `ND`, `wstrip`,
`R2p`, `E2add` (`RM + NS`), `FE2`, `forcE0/2`, `neg2`. No mismatch [read]. The agent's float check (7.2·10⁻¹⁶) is
consistent with that; I did not rerun it.

**Operator and signs.** `wRHS1 = Lw + Φ_F + N(w) + M`, `M = −βψ̂₃ − 2αβĥ₂ − aψ₁ − bψ₂ + aA₁(u) + bB₁(u)`
(`GraphOpDefs.lean:218`). Paired with `w̃`, `−a⟨χψ₁,w̃⟩ − b⟨χψ₂,w̃⟩ = −a⟨f₁,w̃⟩ − b⟨f₂,w̃⟩ = 0` under `Constraints`, which
gives the text's `𝓜` (E0L:33). Paired with `D_ρw̃` the same two terms are the E2 lead. Consistent [hand].

**Split.** `pLin − pComm + pMod + pForc + pNl = χ·wRHS1` pointwise by definition, so `*_split_statement` is linearity
of the integral plus integrability (bounded, piecewise continuous on `[0, xChi1]` under `EIReg`): true and provable.
The three `lin/comm/rest` right sides add up to the block right side exactly (checked by reading: `−ωA² − θB² + Π₃A²`
gives `−neg0`; E2: Gårding terms + DS term + rest) [hand].

**`E0_lin`, `E2_lin`.** Direct instances of `NumSpectral.theta` / `.garding2` at `v = w̃`, once `SpecClass w̃` and `Perp123 w̃`
are shown: `EIReg` (`w ∈ C⁴`, piecewise `C⁵`) + `χ₃₂ ∈ C³` piecewise `C⁴` + `E02Tip` + `chi_of_ge`; `Perp123 = Constraints`.
Provable now.

**True?** With B-1 fixed I find no false statement. The E0/E2 right sides are the certified ones; the hypotheses then cover
every box the certificates use: E0 lemma (`\|α\| ≤ 2.5·10⁻⁴`, `\|w\| ≤ 0.02` on `[0,34.25]`, validity box `Bf`), `e0_strip_drift`
(`AMAX`, `WB`), strip cubic (`H8Box` second part + `Bf` strip sups; the sliver `[31.249, 31.25]` is covered by `Bf`, which
is in `σ`), E2 tables (`E2Box`, `E2Box8`, `Bc`, `E0Box`), `alin` (`\|α\| ≤ 10⁻³` only). The region `(16.25, 31.25]` sups
`sFar` are true sups under `SupHyp` (`v = w′` on `Z₁`).

**Non-vacuous?** `E02Common` is satisfiable in principle: `NumSpectral` is a set of true facts about `S₁` (certified), and
the zero state (`w = 0`, `α = a = b = β = 0`) satisfies `ModEq`, `Constraints`, all boxes and `ModBounds`, given
`F(0) = 0` for the shrinker [hand; no Lean witness built — S2 should add a `Sanity` example as WP-22-S did].

**Provable?** Not yet: B-1 and DESIGN-6.

**`Lop_eq_deriv_Fgr_zero`.** Statement: `HasDerivAt (ε ↦ Fgr k m p q (εw₀) … (εw₄)) (Lop k m p q w₀ … w₄) 0`. This is exactly
the F1 statement of `R_WP15_16/REVIEW.md` §3; no side condition is needed (`al_g = J = 1` at 0). `LAt_eq_deriv_FAt_zero`
uses `iteratedDeriv (ε·w) = ε·iteratedDeriv w` (junk-safe, no regularity). Three axiom guards in the file, standard
axioms; log rc = 0 with no messages [read]. Faithful; OK (wording N-2).

## 3. Question 3: DESIGN 2–7

- **`ModEq`.** `⟨χ·wRHS1, f_j⟩_ρ = 0`, `j = 1,2,3`. This is `d/dτ` of `Constraints` (χ, `f_j` are time-independent), i.e.
  the text's `xᵀ(G + E) = R` (E0L:30). Correct. Having both `ModEq` and `ModBounds` is redundant but harmless; the finer
  facts (`β = β₃ + β₁₂ + …`, `\|(a,b) − M⁻¹l\|`, strip forms `AB_s`, `BT_s`) are rightly deferred to the modulation algebra
  (§6, unit M). OK.
- **`SpecClass`.** `C³` on `(−1, xChi1+1)`, `C⁴` off a finite set with bounded `v⁗`, even + `C⁵` on `(−1,1)`, `v = 0` from
  `xChi1`. Every member is an even `H⁴` function supported in `[0, xChi1]`, so each `NumSpectral` field is a restriction
  of the certified statement (θ-certificate: even `D(L)`; Gram forms: all of `L²`) — given the density step for
  `garding2` (F-4). `w̃` is a member. OK; N-1 on `C⁵`.
- **`θ = 1/9` from `form_mult = 9/8`.** Confirmed. `positivity.py:22–24`: `μ = −(fm·A)²/2 − fm·(ρA)″/(2ρ) − fm·(V + ω)`,
  i.e. the form `∫ρ(u″² − fm·A u′² − fm(V + ω)u²)`; and `−⟨Lv,v⟩ − θ‖v″‖² − ω‖v‖² = (1−θ)∫ρ(v″² − A v′²/(1−θ) − (V+ω)v²/(1−θ))`,
  so `fm = 1/(1−θ)` and `θ = 1 − 1/fm = 1/9`, `ω = 1/32` unscaled [hand]. Certificate: `ok = true`, `form_mult "9/8"`,
  `omega "1/32"`, Schur complement in `[−4.93·10⁻⁴, −1.73·10⁻⁴]` (matches `step3_proof_v32.tex:130`) [read].
- **E2 lead-form convention (R-2).** Checked line by line against `mod_forms.py:55–77`. There: `F = (f₁,f₂)`,
  `M[k][j] = ⟨f_k,f_j⟩`, `y = T·ℓ` with `T` = `M⁻ᵀ` on the first block, `ℓ_j = ⟨w, ΠL*f_j⟩`, and for `Q2`
  `C[0][2] = C[1][3] = −½`, so `Q = −y_a⟨w,Df₁⟩ − y_b⟨w,Df₂⟩`. Lean `q2lead`: `Σ_k y_k⟨f_k,f_j⟩ = ⟨Lv,f_j⟩`, bound on
  `−y₁⟨f₁,D_ρv⟩ − y₂⟨f₂,D_ρv⟩`. Same system (`M` symmetric), same sign. `⟨Lv,f_j⟩ = ⟨v,L*f_j⟩` and `⟨f_j,D_ρv⟩ = ⟨D_ρf_j,v⟩`
  hold on the class (even at 0; `v` and `f_j` flat to order 3 at `xChi1`) [hand]. `L*` of `mod_gram.py:29`
  (`−der₄ − k²der₂ + (km + q/4)der₁ + ½`) is the `ρ`-adjoint of the Lean `Lop` (I re-derived the two coefficients) [hand].
  And the dynamic sign: `χM ∋ −af₁ − bf₂`, lead `(a,b)` from `ModEq` rows 1, 2. Independent float evaluation of the form
  **in the Lean convention** from the Gram midpoints: eigenvalues `−0.1887, −0.0075, 0.0024, 43.3242`, inside
  `[43.3176, 43.3271]` [cert upper from JSON; float mine]. **Convention correct.**
- **`E02Arith` literals, exact rationals** [cert, `recheck_wp20s.py`]:
  - `PI3T + (NEEDE − 25)·2.5·10⁻⁴ = 0.013816149852 ≤ 0.01607` (margin ×1.656948, as V4C quotes ×1.65695);
  - `25 ≤ NEEDE = 38.72316…`; `FNEED = 5.3439457… ≤ 5.72` (×1.070370); `N3P = 6.588185… ≤ 7.52`; `Π₃ < 1/32` (gap 0.01518);
  - each literal ≥ its certificate double read exactly (`T3_sym_lemmaG33_eps1`, `need_total(2.5e-4)`, forcing `total`,
    `n3_123_lemmaG33`); `Π₃^true` recomputed from its parts (`n₁₂₃`, offdiag, `d_lead`, `H₃₃`, `ε₁`, `n₃`, `X`) =
    `0.0103853595075061`.
  - `7.52` is **not** `‖g₀‖` (true `n₃ ∈ [7.69682, 7.69699]`); it is used only as `≥ n₁₂₃` in the `q_β` term. Lean does
    this correctly (`b752` in `qbE0` only; `N3P` in `R0add`; `N3E2` for `‖g₀‖`).
  - Shape defects: F-2.
- **`E02Tip`.** Needed for `SpecClass.tip/even` of `w̃`. Fine; N-1.
- **`E2Box8`.** Needed and correctly stated for E2; but it should be replaced by the wider `JetBox16` and also added to
  E0 (B-1, §4).

## 4. Question 4: finding T-3

**Is the verifier's assertion certified?** Yes. `closure.sramp_sup` (`closure.py:34–49`) bounds
`max(sup\|w\|, sup\|w′\|)` with the `K_ρ` pointwise bound (I2) for the two constants `K12 = K_ρ(12)` and `K_ρ(16.25)`
(arb), over **all** shapes with `Λ ≤ s_hi²` (4000 angle boxes, outward interval arithmetic `ival.P`, `s_hi` rounded up).
`ρ` is decreasing, so `K_ρ(12)` covers `[0,12]`: the quantity is a certified bound on **`[0, 16.25]`**, not only
`[8,16.25]` and not only `[10.25,16.25]`. `box_assert` compares it with `ETA_IR = 10⁻³` at every march step (at the cell's
upper end `Lup`, which carries a 10⁻³ relative pad) and at the tail anchor: key `Bb_IR_jet`, worst ratio 0.7475
(`α₁ = 1.5·10⁻⁴`), 0.7342 (`1.25·10⁻⁴`) [read `rate_table_fin13v4c_a*.json`]. Same status as every other member of B1(c).
Two [hand] links, as for the other boxes: true `Λ ≤ L + 2C′` vs the asserted `Lup` (2C′/L ~ 2·10⁻¹¹ ≪ pad), and
monotone decay in the tail.

**So the gap is in the statement of the member, not in the certificate.** Consumers: E2 tables on `[8,16.25]` (10⁻³),
`cubic_E0fine` on `[0,16.25]` (0.01), the IR tables (10⁻³). The verifier comment at `closure.py:98` already says
"`[0,16.25]` is Bb_IR_jet / tip boxes".

**Fix.**
- Text: `bootstrap_v44.tex:37` B1(c): replace "`\|w\|,\|w′\| ≤ 10⁻³` on `[10.25,16.25]`" by "on `[0,16.25]`";
  `ei_lemma_v4c_v44.tex:50` (B-b): "jet box on `[0,16.25]` (`K_ρ` sups with `K_ρ(12)`, `K_ρ(16.25)`); IR is a subset";
  `:56` (E2) and E0L:122 then follow. Strict improvement row: same certificate, ratio 0.7475. The GS-2 row
  (`bootstrap_v44:82`) can then cite the member for `\|w′\|` on `[8,10.25]` instead of re-deriving it. Erratum line;
  `closure.py:87` label → RECORDS_ERRATA.
- Lean (E02S is uncommitted, so edit in S2): replace `E2Box8` by
  `def JetBox16 (w) : Prop := ∀ x ∈ Icc (0:ℝ) 16.25, |w x| ≤ 1e-3 ∧ |deriv w x| ≤ 1e-3`
  and add it to `E0_block`, `E0_rest`, `E2_block`, `E2_rest`, `E02_hair_statement`. It implies `EIBox.Bb` and `E2Box8`.
- Lean, committed files: `BSMembers.B1cBox.ir` (`BSMembers.lean:183`, `[10.25,16.25]`) needs the wider interval: a new
  field in a new-file version, or an in-place edit with Micah's OK (as RC3 F-1; the statement gets stronger).
  `EIS.EIBox.Bb` can stay (it is implied).
- Better still, in WP-22/24: **derive** `JetBox16` from B1(b) (`√Λ ≤` peak) by the `sset` lemma
  (`E02_regSups_statement` + one numeric inequality per cell), which is exactly what `sramp_sup` does; then it is a
  consequence, not a member.

## 5. Question 2: DESIGN-6 decision

Principle: a `Num` hypothesis is honest when it is a statement about fixed, Lean-defined functions of the `S₁` profile
(a sup, an integral, a Gram entry, a spectral bound) backed by one certificate key. A constant that is an *arithmetic
composite* of such numbers, or the constant of an *inequality that Lean can prove*, should not be a hypothesis.

| group | what it is | decision | meaning field should state |
|---|---|---|---|
| `ALIN_sq/AB/W1B/BB` | region maxima of the α-linear divergence-form coefficients `\|a_ij\|/\|α\|` (`alin_E0_spec.py`) | **meaning field** (pointwise) | `∀ x ∈ [0, xChi0], \|α\| ≤ 10⁻³ → \|a_ij(x; α)\| ≤ c_ij\|α\|` for the 6 index pairs, with the grouping rule ALIN ← `c_ij` as closed arithmetic |
| `CFr_abc` (140) | sup of cubic remainder coefficients per region and monomial (`cubic_E0fine.py`) | **meaning field**, generic form | one field per region: `∀ x ∈ region, jets in box → \|R₃dens(x; U; h)\| ≤ ½Σ C_abc\|h₀\|ᵃ\|h₁\|ᵇ\|h₂\|ᶜ` for all `h ∈ ℝ³`, where `R₃dens` is the second-order Taylor remainder of the Lean-defined density (no 140 separate coefficient definitions) |
| `C3S_*` (9), `M_STRIP_*` (6) | the same two objects with weight `X = χ²` on the strip (`strip_cubic_v4c.py`, `e0_strip_drift.py`) | **meaning field** | as above on `σ ∈ [29,32]`, boxes 0.02 / `AMAX` |
| `CD0/1`, `CA0/1`, `CB0/1`, `C_dr` | explicit sups: `sup\|q\|\|k\|/(4α_g²)`, `sup\|q\|/α_g`, `1/inf α_g`, `sup\|c_dr\|/\|α\|` … (`e0_strip_drift.py:16–22`) | **meaning field** (pointwise); the bounds `\|A₁(u) − A₁(u₀)\| ≤ …` are then Lean lemmas | the sups as written in the script header, over `x ∈ [0,34.25]`, `\|α\| ≤ AMAX`, `\|w\| ≤ 0.02` |
| `RA2`, `RB2`, `GABN`, `NH2R`, `N3E2`, `NF12` | `ρ`-norms / 2×2 operator norms of explicit fixed functions (`χ(A₁(u₀)+αg_A)/α²`, `(g_A,g_B)`, `χĥ₂`, `g₀`, `(f₁,f₂)`) | **honest numeric hypotheses** as norm statements | e.g. `∀ y, ‖y₁g_A + y₂g_B‖_ρ ≤ GABN\|y\|`; `‖χĥ₂‖_ρ ≤ NH2R`; `∀ \|α\| ≤ AMAX, ‖χ(A₁(u₀) + αg_A)‖_ρ ≤ RA2·α²` |
| `IR`, `IRW`, `RW`, `SRW`, `XW_COEF`, `SB`, `SA`, `IA`, `DS0–3` | strip integrals and sups of explicit functions of `ρ`, `W`, `χ^{(j)}`, `k`, `m`, `q` | **meaning field**; `IR`, `IRW`, `RW`, `SRW`, `XW_COEF` need no profile data (pure `ρ`, `W`, `χ₃₂`) and could be proved outright | `∫_strip ρ ≤ IR`; `∫_strip ρ²/W ≤ IRW²`; `sup_strip ρ/W ≤ RW`; `sup_strip (ρ/W)^{1/2} ≤ SRW`; `DS_j`, `SB`, `SA`, `IA`: the weighted commutator-coefficient sups/integrals of `agent_coup/coupling_constants.json P/2/rigorous` (read the grouping from that script in S2) |
| `ND*`, `NF*` | done (`NumE02T`) | keep | – |
| `thOmega/thFM`, `N3P`, `EPS1`, `XU3`, `MODE2` | spectral / Gram statements over functions | **stay numeric hypotheses** (`NumSpectral`), F-3 for `λ̃` | – |
| `R143/R163/R107`, `t22/t12` | pointwise sups behind Gårding and `D_q` | **meaning field (pointwise) + Lean theorem** (F-4) | `∀ x ∈ [0,34.25], −μ₂(x) ≤ R143 ∧ \|e₁(x)\| ≤ R163 ∧ \|e₀(x)\| ≤ R107` with `μ₂, e₁, e₀` as in `garding_cert.py:15–26` |
| Gram data of the modulation system: `H₃₃`, `\|H₃₁\|,\|H₃₂\|`, `β₁₂` coefficient `3.0345·10⁻⁴`, `E^α_kj`, `(e₁₃,e₂₃)`, `(r₁,r₂)`, `Q_full ≤ 6.19418`, `m_new`, `d_lead`, `d_ab`, `M_ab`, `β^coef_F`, `‖h‖` | Gram entries / form sups on `{f_j}^⊥` (`gram7_g3.json`, `bloop.json`, `final_5e-4.json`, `ibp_consts.py`) | **new `Num.Mod` fields** (honest: statements about fixed functions), form sups in the `q2lead` style | per §6 unit M |
| `LOOPC`, `HOB`, `H12AB`, `H12B`, `DAB`, `PI3T`, `NEEDE`, `FNEED` | arithmetic composites of the row above | **no meaning field**: closed arithmetic (kind a) from the ingredient fields | – |
| `PI3`, `MODA`, `f572`, `b752`, `MODE2 = 43.33`, `R163`, `R107`, `t22`, `t12` | coded literals | keep as literals; validity = closed arithmetic | – |

Why (a) and not (b): under (b) the four sub-statements would be hypotheses whose content is most of the E0/E2
analysis (divergence form, Taylor remainders, commutators, modulation algebra); Lean would then check only two
one-line additions. That is against the aim. The pieces in the first seven rows are of the same kind as what WP-21
and WP-23 (D1) already proved from pointwise `Num` fields. The modulation algebra is the one piece that is genuinely
larger; it is isolated rather than assumed wholesale.

## 6. WP-20-S2 spec

New/edited files in `E02S/` (uncommitted, so revise in place and re-snapshot); statements only, then a statement review.

1. **Boxes.** `JetBox16` replaces `E2Box8`; added to the E0 statements (B-1, §4). Drop or weaken `SpecClass.tip` to `C⁴`
   (N-1) or record the WP-19 obligation.
2. **Finer split.** Replace each `*_rest_statement` by three statements whose right sides still add up to the block:
   - `E0_nl`: `⟨χN(w), w̃⟩ ≤ alin + cub + 𝓗₈ + 𝓗₁ + 𝓗₂ + C_dr|α|A²`;
   - `E0_mod`: `⟨χM, w̃⟩ + ⟨χΦ_F, w̃⟩ ≤ (Π₃ + (M_α − C_dr)|α|)A² + fF_nA + n₁₂₃BT_sA + 7.52q_βQA + 𝓗₃ + … + 𝓗₇`
     (the E0 lemma without `D_core`; `E02Arith'` moves `C_dr` across);
   - `E2_nl`: `⟨χN(w), D_ρw̃⟩ ≤ (ND + N_S)·D_q`;
   - `E2_mod`: `⟨χM + χΦ_F, D_ρw̃⟩ ≤ 43.33A² + R_M·D_q + F_{E2}F_nD_q`.
   Check by `ring` (a Lean lemma, not a comment) that lin + comm + nl + mod = block right side.
3. **`NumE0T`** (pointwise/strip fields; rows 1–4 and 6 of §5). Needs Lean definitions of: the divergence-form density
   `T_c^X` (generated from `nlin_E0.pkl` / `tc_weighted.pkl`, with a `ring`-checked divergence identity as in
   `SAD1/DivAlg`), `c_dr`, `g_A`, `g_B`, the commutator coefficients. Generators with exact-rational safe-side checks
   and `@cert` tags, as `gen_e02.py`. Where the pinned JSON holds only region maxima of grouped quantities, state the
   field in the grouped form the certificate actually bounds (do not split a certified sum into unsupported parts);
   if a needed pointwise quantity is not in any certificate, list it for a small export stage (new dir, as
   `d1_export`; needs Micah's OK) rather than guessing.
4. **`NumGard`** (pointwise `μ₂, e₁, e₀`); `garding2` and `drho` leave `NumSpectral` and become proof targets
   (`drho` with no hypothesis). `NumSpectral` keeps `theta`, `proj123`, `g0norm`, `u3res`, `nf12`, `q2lead`.
5. **`NumMod`** (Gram level; row 10 of §5): the entries/enclosures the modulation lemma and the E0 lemma read
   (`gram7_g3.json`, `bloop.json`, `pair_f3.json`, `final_5e-4.json`, `lem_integrals.json`), each as an inner product,
   a norm, or a form sup on `{f₁,f₂,f₃}^⊥` of Lean-defined functions. Then `E02Arith'` = closed arithmetic that yields
   `LOOPC`, `HOB`, `H12*`, `DAB`, `Π₃^true`, `N(α) = c₀ + c₁|α|` with `c₁ ≥ 0`, the forcing total (F-2).
   `ModBounds` (EIS, kind=lemma) should be re-targeted to the same package: one **unit M, "modulation algebra"**
   (`x = HR − HEᵀx` from `ModEq`; proves `ModBounds`, the `β` decomposition, `|(a,b) − M⁻¹l|`). Until unit M is proved,
   `E0_mod` and `E2_mod` are consumed as named hypotheses; everything else is proved from fields.
6. **`λ̃`** (F-3): one line fixing which `λ̃` `NumSpectral.u3res` refers to.
7. **Sanity.** A non-vacuity example (zero state) for `E02Common` + boxes, as in `Cells/Sanity.lean`; `numerics_table
   --strict`; both lints; fidelity float check rerun after the split.
8. **Order.** S2a = items 1, 2, 4, 6 and the pure-`ρ/W/χ` strip fields (small; unblocks `E0_lin`, `E2_lin`, splits,
   `regSups`, `E2_comm`, `E0_comm`, Gårding, `drho`). S2b = `NumE0T` (generated; unblocks `E0_nl`, `E2_nl`).
   S2c = `NumMod` + unit M design (Fable design first: it decides how much of `agent_mod` becomes fields). Statement
   review after S2a+S2b, and again after S2c.

## 7. Question 5: `NumSpectral`, field by field

| field | stated correctly? | certificate, recheck |
|---|---|---|
| `theta` | yes (`⟨Lv,v⟩ + (1 − 1/thFM)‖v″‖² ≤ −thOmega‖v‖²` on `Perp123`) | `certificate_step3_theta_T1.json`: `ok`, `9/8`, `1/32` [read]; reading of `form_mult` confirmed (§3). CAPD runs not rerun (fix11 D-audit: sound). Unpinned |
| `proj123` | yes (equivalent to `‖Πg₀‖ ≤ N3P`) | `n3_123_lemmaG33 = 6.588185403479988 ≤ lit` [cert] |
| `g0norm` | yes | `n3_true.hi = 7.6969814466 ≤ N3E2 = 7.696981446794133` [cert] |
| `u3res` | yes in form (identity on the class determines `u₃` a.e.); `λ̃` ambiguity F-3 | `eps1 = 6.645150683e-5 ≤ 6.6452e-5` (slack 4.9·10⁻¹⁰); `X_direct = 1.0238413526e-5 ≤ 1.02385e-5` (slack 8.6·10⁻¹¹) [cert]. Valid for `λ̃ =` certificate double |
| `nf12` | yes | recomputed `λ_max^{1/2}` of the `(f₁,f₂)` Gram enclosure in `mod_forms.json`: `∈ [2.0619595, 2.0619614] ≤ 2.061961890736084`; `1/λ_min ≤ 2.000382` [cert] |
| `q2lead` | yes; convention checked (§3) | `L2max_upper = 43.3270972 ≤ 43.33`; witness ≥ 43.3176; my float 43.3242 [cert/read]. Unpinned |
| `garding2` | true (with density [hand]); should be a theorem (F-4) | region maxima: `−μ₂` 14.343002687671 ≤ lit; `\|e₁\|` 16.276331 ≤ 16.3; `\|e₀\|` 10.668646 ≤ 10.7; regions cover `[0,34.25]` [cert]. The Gårding identity itself is not re-derived here (E2-11 "not audited"; fix11 D-audit: sound). Unpinned |
| `drho` | true; should be a theorem (F-4) | own arb (34,250 boxes): `sup 2\|φ′\| ≤ 2.164449022 ≤ 2.2`, `sup\|φ′² − φ″\| ≤ 1.160661195 ≤ 1.2` [cert]; equals `e2_consts b_Drho` |

## 8. Not checked

- The 140 + 82 table literals beyond the agent's exact check (I rechecked only the constants named above).
- The Gårding identity (`μ₂, e₁, e₀` formulas), the commutator constants `DS`, `SB/SA/IA` derivations, `bloop.json`.
- `Qs`, `AB`, `ABx`, `ABs`, `BTs`, `BTx`, `Fn` definitions in `EIS/Expr.lean` (reviewed in RC1/RC2).
- No Lean compile; the float fidelity check was not rerun.
- `⟨f₃,g₀⟩ = G₃₃` in F-3 is read from the E0 audit, not recomputed.
