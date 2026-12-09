# REVIEW_W1D — statement review before wave 2 (HairConsts, TrajInit, BeBoxInduction, AlphaODE, TrajCont; composition)

Fable, 2026-12-08. Read-only on the repo (`C:\Users\micahw\hairclip`, main fa9efc4 + uncommitted new files).
**No Lean was compiled by me.** "Compiled" below means the W1B/W1D compile logs (rc=0) and the `.olean` files on
disk, not my own run. Labels: **[read]** read in the Lean source, **[log]** from a compile log / file listing,
**[exact]** exact rational Python, **[mp]** mpmath interval arithmetic at 60 digits (square roots, logs),
**[hand]** derived by hand here. Tool: `tools/chk_w1d.py` -> `tools/chk_w1d.json` (nice 19, peak RSS 16 MB).

Reviewed files (sha256 of the files as read):

| File | sha256 | State |
|---|---|---|
| `Glue/HairConsts.lean` | 21fad7f3… (= W1D report) | compiled 22:09, rc=0 [log]; olean present |
| `Traj/TrajInit.lean` | a5124d00… (= W1D report) | compiled 22:04, rc=0 [log]; olean present |
| `Traj/BeBoxInduction.lean` | c096fda0… (= W1D report) | compiled 22:07, rc=0 [log]; olean present |
| `Traj/AlphaODE.lean` | 6c93c039… (no hash in W1B report) | compiled 19:22 (during another lake build), **recompiled 22:02 rc=0** by W1D [log]; olean 22:02 |
| `Traj/TrajCont.lean` | 9b59e7d7… | **NOT compiled**: no olean, no compile log anywhere under TAKEOVER; file mtime 19:27 |

## Verdicts

| File | Verdict |
|---|---|
| `Glue/HairConsts.lean` | **OK WITH FIXES** (H-1 two missing one-line facts; H-2 docstring; nothing false) |
| `Traj/TrajInit.lean` | **OK** |
| `Traj/BeBoxInduction.lean` | **OK WITH FIXES** (B-1 optional weakening of the `improve` premise; B-2, B-3 cosmetic) |
| `Traj/AlphaODE.lean` | **OK** (record its hash) |
| `Traj/TrajCont.lean` | **OK WITH FIXES — not compiled; will not compile as written** (C-1, C-2: two names that do not exist). Statements are the right ones. |
| Wave-2 composition | **OK** — types line up; not circular; see §3 and the statements in §4 |

Nothing is blocking. No statement was found false or vacuous. Wave 2 can start; `TrajCanon` needs `TrajCont`
compiled first (the two name fixes).

---

## 1. `Glue/HairConsts.lean`, `Traj/TrajInit.lean`, `Traj/BeBoxInduction.lean`

### 1.1 HairConsts

- `hairK` (`:48–67`) equals DESIGN1 §5.4 field by field [read]. Against the certificate
  `step3nl_v4c_lemmaU_bhat101/out/lemmaU_bhat101_cert.json` [read of the JSON]:
  `Eh` = `facts.Ehat` literals; `Bh` = `facts.Bhat` literals (label "definition (literal = value)"; arb ball
  `literal ± 3e-30`, so the stage ran at this exact decimal); `C0 0,1`, `C1 0,1` = `facts.C0`, `facts.C1` literals;
  `C0 2`, `C1 2` = the `4N₂^ref` values of `SA_leaf_statementR` item 2.
- The three lemmas `hairK_Eh_pos` (`:73`), `hairK_K6` (`:78`), `hairK_C0` (`:82`) have **exactly** the types of
  the premises `hEh`, `hK6`, `hC0` of `endgame_handOff'` (`EndgameCanon2.lean:42–43`) [read]. `hairK_Bh` (`:85`)
  has exactly the type of `hBh` in `LemmaU/Spec.lean:288` and `B3bcStrict.lean:301, 336, 365, 395` [read].
- (K6) [exact]: `2Ê_j / (H2_j + H2f_j)` = 2.377, 34.8, 112.5. So also `H2 + H2f ≤ Ê_j` (not only `≤ 2Ê_j`):
  the `.b2E` rows of `improve` hold at `τ₁` from hand-off data alone. This matters for the base case of the BeBox
  induction (§3.2).
- `hairK_leaf` / `hairK_leaf2` / `hairK_F1` (`:93–124`): direct repackaging of `SA_leaf_holdsR` [read]. The level
  is right: `N2supR` is the outer datum at the **bootstrap** level `β = 2` (`lemmaU_v44.tex:401`: "At β = 2 and
  the certified B̂: N̄² ≤ …"), so under `BS` (B3U(a): `𝔈 ≤ 2B̂`) Lemma N gives `N̄² ≤ N2supR` and `hairK_leaf`
  applies. There is no S(A) ⇄ Lemma U loop inside `improve`: S(A) needs only `𝔈 ≤ 2B̂`; Lemma U then consumes
  `E^A ≤ Ê` (`saData_input`, `Spec.lean:112`).
- Flux side (`:129–152`): `hairFlux_twoC`, `hairFlux_sPrime_pos`, `hairFlux_Sp_le_sPrime`, `muFLUX_le_F0` are the
  R_W1BC T-1 nodes. With `Flux2Arith`'s last conjunct (`Flux2/Flux2.lean:77`) they give, for
  `s′ := FC.s − 1.32e-33`: `μK̄₀ + με_I K₂pt ≤ μ(FLUX0 + ε_I FLUX2) − s ≤ F₀ − s′` [hand]. That is the pointwise
  inequality `TrajHyp.energy` needs.
- `lbarPeak_A15 : LbarPeak Cells.A15.table` (`:188`): statement is exactly the premise `hLP` of
  `endgame_handOff'` and of `trajObligation_bsCanon_of_jet` at `T = A15.table` [read]. Proof = generic
  `lbarL_add_twoC_le` + two `decide +kernel` checks; axioms standard per the guard (`:236`). `decide +kernel` is
  the same device as `tableCheck_A15` (accepted in R_WP22S). Only `A15` is covered (`A125` not; not needed).

Findings:
- **H-1 (should add, 5 lines).** Two facts that later consumers need at `hairK` are not here:
  (a) `∀ j < 3, 0 < hairK.Bh j` (`hBpos` of `LemmaU/Spec.lean:309, 384`, the open step for B3U(a));
  (b) `4.8735e-6 ≤ hairK.Bh 0 ∧ 5.5941e-4 ≤ hairK.Bh 1 ∧ 0.36712 ≤ hairK.Bh 2` (premises of
  `LemmaU.Bfine_le_two_Bh`, `Closure.lean:47`). Both true [exact].
- **H-2 (docstring).** `:111` calls `4N₂^ref` "the bootstrap level". The bootstrap level is `N2supR` (β = 2);
  `4N₂^ref` is the dominating reference level at which the `k = 2` constants and the flux certificate are quoted.
- **H-3 (owed elsewhere, not a defect of this file).** No lemma gives `A15.table.abar τ₁ τ ≤ α₁ = 1.5e-4` for
  `τ ≥ τ₁` (grep: none) [read]. `LemmaU/Spec.lean:89` lists it as "OPEN: Cells table fact"; the leaf rows `f0`, `f1`
  and the `dCore` sups are certified at `|α| ≤ α₁`, while B1(c) only gives `2.5e-4`. It is the `α`-analogue of
  `lbarPeak_A15` and can be proved the same way (march: `g ≤ cc + (a₀ − cc)e^{…} ≤ max(a₀, cc)`; tail `κ√ℓ`).
  Needed by the `improve` / Lemma U producers, not by wave 2. Put it next to `lbarPeak_A15`.
- **H-4 (records).** `Bh` has no `@cert` tag (a tag failed `numerics_table` because the literal *is* the value).
  Keep the docstring pointer; when the pin stage for `bhat101` is made, add a `kind=def` row or an equality
  check so `numerics_table` covers it.

### 1.2 TrajInit

- `trajHyp_τ₁` (`:30`) is the DESIGN1 statement verbatim [read]. All fields on `[τ₁, τ₁]` are discharged
  honestly: `alpha_ode` is vacuous (`Ico τ₁ τ₁ = ∅`), `energy`/`flux_win` are `0 ≤ 0`-type; `init_L`, `init_al`
  are the premises. No field is weakened.
- "init simplified" (W1D deviation): `init_of_handOffId` uses `HandOffId` (`B.uAt τ₁ = u` as functions) instead of
  the design's `gsU_eq_of_handOff` + `Lam_congr_XS`. Same conclusion, fewer steps; fine.
- `init_bsCanon` conclusion is in the table's own terms (`A15.table.Ly1`, `A15.table.alpha1`), so it plugs into
  `trajHyp_τ₁` at `T = A15.table` without casts [read].
- `exists_trajHyp_τ₁_A15` picks `s = 1, C′ = S′ = 0, φ = 0`. Legitimate: `TrajObligation(JB)` quantifies
  `∃ φ s Cp Sp` **per window**, and `cells_B1` is stated per window with its own `(s, Cp, Sp)`; `bs_of_trajHyp`
  lifts `2Cp` to `twoC` by `Cp_le` (`BeBoxInduction.lean:234`).
- `hinitJet_bsCanon` has exactly the type of `hinit` in `trajObligation_bsCanon_of_jet` (`JetInduction.lean:317`)
  [read].

No findings.

### 1.3 BeBoxInduction

- `Be0`, `beQw`, `beQ`, `TrajObligationJB` (`:188–219` of the file) are verbatim DESIGN1 §3.1 [read].
  `TrajObligationJB` is `TrajObligationJ` with `Be0` added to the antecedent: weaker, satisfiable, and its
  `Be0` is by definition the `hbe` premise of `lamRate_le` (`EnergyRate.lean:54`).
- `trajObligationJ_of_be` (`:244`): proof read line by line. The three steps are as documented; `first_touch_real`
  is applied with `a = r + 10⁻³`, `b = 1`. Arithmetic [exact]: `0.6 + 10⁻³ = 0.601 < 1`;
  `1.1e-5 ≤ 10⁻³·0.0153 = 1.53e-5`.
- Deviation "`hchart` takes the whole window": the premise receives more information (`MemOthers` on `[τ₁, τ]`
  instead of at `τ`), so it is easier to discharge and the theorem is stronger. It is needed: `700 ≤ Ymax τ`
  comes from `λ(τ) ≤ λ₁`, which needs (F2) on all of `[τ₁, τ]` (`ymax_ge_700_window_bsOfMod`, `:367`). Correct.
- `be0_window_bsOfMod` (`:402`) feeds `TipRay.be0_of_s0` with `hGS`, `hG` (MemReg), `B1cBox.alpha`
  (`|α| ≤ 2.5e-4`), `MemB2.f0`, `700 ≤ Ymax`: all are `MemOthers` data [read]. `be0_of_s0`'s statement
  (`TipRay/Crude.lean:76`) has no restriction on `r`.
- `trajObligationJ_bsCanon_of_be` (`:433`): premises are all available inside `endgame_handOff'`
  (`hN`, `hR`, `hCore` are its premises; `hγ`, `hsym` from `flowIend_of_maxCDF`; `htip = hMod.tip`) [read].

Findings:
- **B-1 (optional, recommended before `improve` is attacked).** `himp` is the full `improve_statement`, used only at
  `.b2core` and only on windows where, at the time of use, either `t = τ₁` (base) or `Be0` is already known on
  `[τ₁, t]` (`himpq`, `:284–291`). The theorem would stay true, and become stronger, with the split premise
  `(∀ BS(τ₁) → qB2core(τ₁) ≤ r) ∧ (∀ t, BS(t) → (∀ τ ∈ [τ₁,t], Be0 (B.w D τ)) → ∀ τ ∈ [τ₁,t], qB2core τ ≤ r)`.
  By my reading the planned producers of `improve` do **not** need `Be0` (§3.2), so this is insurance only; it
  costs ~15 lines and removes DESIGN1 risk 3 for good.
- **B-2 (cosmetic).** `:262` `have hr6 : (0.6 : ℝ) ≤ r := hr'` relies on `bsC′ … .b2core` reducing to `0.6`; the
  generic theorem only needs `0 ≤ r`. If `bsC′` is ever re-tuned this line breaks for no reason. Replace by a
  premise `0 ≤ r` or derive `0 ≤ r` from `hr'` via a lemma `0 ≤ bsC′ K .b2core`.
- **B-3 (cosmetic).** `contOn_beQ_bsOfMod` (`:304–361`) is a 60-line copy of `contOn_jetQ_bsOfMod`
  (`JetInduction.lean:209–266`) differing in `Φ` and the `x`-interval. Factor a generic
  `contOn_supQ_bsOfMod (Φ) (hcd)` when either is next touched.
- No axiom guard for `beQw_le_of`, `hairK_Eh_eq/pos/C0/Bh` (trivial lemmas; the main theorems are guarded).

## 2. `Traj/AlphaODE.lean`, `Traj/TrajCont.lean`

### 2.1 AlphaODE — OK

- `alphaODE_wSl` (`:72`): conclusion is literally the field `TrajHyp.alpha_ode` for
  `trajOf S D (bsCanon …) φ` at `T = A15.table`: `A15.table.ac = AEq.ac` (`Cells/Table.lean:356`),
  `AEq.ac.lamtAbs = AEq.lamtAbs` (`:77`), `tr.Λ τ = LamOf … (B.alpha τ) (B.uAt τ)`, `tr.al = B.alpha` [read].
- Window premise is `MemOthers ∧ Jet810` (no `Be0`): right, the modulation bound does not use the BeBox row
  (`ModState.lean` has no `Be0` premise [read]).
- The derivative is within `Ici τ` and `B.alpha s = (P s).2.2.2` is used for all `s ≥ τ₁`
  (`bsOfMod_P_of_le`), which holds beyond the window too, so the `congr` step is sound [read].
- Fixed-number premises: `hNE`, `hE02`, `hSpec`, `hMH` (same set as `lamRate_le` minus `hNT`).
- Records: W1B's first compile ran while another `lake` was active (their own note). The 22:02 recompile by W1D
  (rc=0, olean 22:02:45, after wave 0) supersedes it. Add the hash `6c93c039…` to a SOURCES file.

### 2.2 TrajCont — statements OK; file not compiled; two certain compile errors

State: written 19:27, never compiled (W1B report says so; no olean in
`.lake/build/lib/lean/CWFlow/Hairclip/Traj/`; not in W1D's recompile list) [log].

Statements [read]:
- `G_int_wSl` (`:249`) is the field `TrajHyp.G_int` for `trajOf`: integrand
  `Cells.totS |B.alpha τ| (Cells.stateOf (normsOf S (B.w D τ)))`. ✓.
- `Lam_al_cont` (`:261`) gives `Λ_cont` and `al_cont` in `trajOf` form. ✓.
- `normsOf_wSl_continuousOn` is componentwise in the `VState` field order `A, B, D4, V0, V2, V4`
  (`Cells/Defs.lean:37`), which is the order `totS_continuous` uses; the composition in `G_int_wSl` then needs
  structure eta only. ✓.
- `shapeRhoSq4_wSl_continuousOn` splits `[0, x_χ1]` at `x_χ0`; `normRhoSq` integrates over `0..S.xChi1`
  (`DefsEnergy.lean:128`), so the split covers the whole integral. ✓.
- All take a `U1ConclX` on `[τ₁, σ]`, i.e. are for `σ > τ₁` (from `pathChart_bsCanon`); `σ = τ₁` is `TrajInit`.

Compile defects found by reading (grep of the tree):
- **C-1 (will fail).** `:116` calls `EI.iteratedDeriv_wTilde_of_lt S w hx.2 4`. No such lemma. The lemma is
  `EI.iteratedDeriv_wTilde_of_ltL0` (`EI/L0Reg.lean:191`), with `S` explicit and `w` **implicit**:
  `EI.iteratedDeriv_wTilde_of_ltL0 S hx.2 4`.
- **C-2 (will fail).** `:92` `EI.continuous_rho` does not exist. Available: `EIMod.continuous_rho`
  (`EI/ModShape.lean:22`) or `EI.continuous_rhoL0` (`EI/L0T4.lean:24`).
- **C-3 (harmless duplicate).** `:50` `Traj.measurable_iteratedDeriv_succ` duplicates
  `EI.measurable_iteratedDeriv_succ` (`EI/SupsCalc.lean:135`). Different namespace, `EI` is not opened, so no
  clash; delete the copy and use the `EI.` one.
- **C-4 (risk, as W1B says).** `totS_continuous` by "unfold everything + `fun_prop`". I found no state-dependent
  denominator in `Cells/TotS.lean` or `EIS/Defs.lean` by grep (only `1/2·…` and `√` of products) [read, not
  exhaustive], so the statement should be true; whether `fun_prop` closes a term this large within default
  heartbeats is unknown. Fallback: prove continuity of `totS_H`, `totS_L`, `totS_NEG` separately.
- Other names used were found: `U1P.contOn_param`, `Glue.xChi1_bounds`, `smooth7Poly`, `smooth7_of_mem`,
  `wFun_slice_contDiffAt`, `U1Concl.v4_bdd`, `w_cont`, `w_d5_cont`, `EIJoin.v4_formula`, `K6.continuous_wW`,
  `wW_pos`, `A_deriv`, `Lam_deriv`, `path_smooth`, `eiReg_of_U1ConclX`, `normsOf_congr_XS`, `wSl_eqOn`,
  `lamOf_eq_Lam_wSl`. I did not check argument orders beyond C-1.

Not in TrajCont and still needed by `TrajCanon` (name them in the wave-2 brief): the integration step from the
pointwise right-derivative bound of `lamRate_le` to `TrajHyp.energy` (FTC inequality on `[t₀, t]`), and
`U1P.U1cConcl` for the window chart (input of `flux2Standing_of_U1c`).

## 3. The wave-2 composition

### 3.1 Types

`trajObligation_bsCanon_of_jet hγ hsym htip hNE hτm hsol tableCheck_A15 hC hJ lbarPeak_A15
 (hinitJet_bsCanon hP H) (trajObligationJ_bsCanon_of_be hγ hsym htip hN hR hCore hτm hsol tableCheck_A15 hC hJ
 (exists_trajHyp_τ₁_A15 htip hP H totS) hIm hOJB)`

Checked argument by argument against the three signatures [read]: every argument has the required type at
`T := Cells.A15.table`, any `totS`, any `K₀`. `exists_trajHyp_τ₁_A15` states the window as
`(bsCanon …).τ₁ (bsCanon …).τ₁` while `trajObligationJ_bsCanon_of_be` wants `τ₁ τ₁`; these are definitionally
equal (the `bsCanon` theorem itself already identifies them when it applies `trajObligationJ_of_be`), so `exact`
should go through; if not, `show` fixes it. `hIm` is at `Cells.bsConsts T τ₁ K₀` in both `endgame_handOff'`
(`EndgameCanon2.lean:60–61`) and `trajObligationJ_bsCanon_of_be` (`:443–444`): the same constants.

Consequence: **`EndgameCanon3` step A needs nothing beyond the W1D files** — the antecedent `TrajObligation` of
`endgame_handOff'` can be replaced by `TrajObligationJB` today, for `T = A15.table`, any `totS`, any `K₀`
(statement §4.3). `TrajCanon` (§4.2) is the only part that waits for `TrajCont`.

### 3.2 Is the nested first touch circular? No.

1. *Inside `trajObligationJ_of_be`.* The order on a window `[τ₁, t]` is: `Be0` on `[τ₁, t]` (first-touch
   hypothesis) → `TrajObligationJB` → `TrajHyp` → `cells_B1` → B1(a,b) at `2Cp ≤ twoC` → with `MemOthers` (given):
   `BS(t)` at `K = bsConsts T τ₁ K₀` → `improve` at `.b2core` → `s0` at level 0.6 → `be0_of_s0` → `|w′| ≤ 0.601·0.0153`.
   `improve` is fed a `BS(t)` built without using its conclusion. The base case uses the `τ₁` `TrajHyp` (hand-off
   data only) and `improve` at `σ = τ₁`. Compiled, standard axioms [log].
2. *Same `K` everywhere.* `BS` is built at `Cells.bsConsts T B.τ₁ K` (`bs_of_trajHyp`, `:229`), `improve` is assumed
   at the same `K` (`:255`), and the B1(b) bound it contains is the table barrier `+ T.twoC` — the object
   `cells_B1` produces. No constant is used at two different values.
3. *Against the abstract bootstrap.* `bs_first_touch` calls `TrajObligation` on windows `[τ₁, σ + δ]` where `BS`
   is known only to `σ`. The producer does not assume `BS` there: it derives `BS(t)` for `t ≤ σ + δ` itself, from
   `MemOthers` on the window. So using `improve` inside the producer does not presuppose the bootstrap's
   conclusion.
4. *Does a future proof of `improve_statement` need `TrajObligation` or `Be0`?* If it did, the loop would close
   badly, because from `BS` alone `be0_of_s0` at level 1 gives only `|w′| ≤ 0.0153 + 1.1e-5`, not `Be0`.
   By reading the intended producers (`BootstrapInst.lean:299–307`, `LemmaU/Spec.lean:80–125`) [read]:
   - `.b1c`: boxes from B1(b) (a member of `BS`) by Sobolev; the row `|w′| ≤ 0.02` on `[34.25, 60]`, which the
     `V`-norms cannot reach near `x = 60`, follows from `s0` at level 1: `(0.0153 + 1.1e-5)/0.02 = 0.7656 ≤ 0.9`
     [exact]. No `Be0`.
   - `.f2`: modulation bounds; `ModState.lean` takes `MemOthers` + `Jet810` only, and `Jet810` follows from
     B1(b) (`jet812_of_peak`). No `Be0`.
   - `.b2core`, `.b2E`: Lemma S(A) via `SAHypT`; no BeBox field in `SA/`, `SAD1/HypT.lean` (grep) [read].
   - `.b3bc`: Lemma U from `BS` + `UInputs`.
   None uses the pairing bound `lamRate_le` (the only consumer of `Be0`) or `TrajObligation`. So the route is not
   circular at the level of the planned proofs either. This is a reading of plans, not of proofs; B-1 makes the
   Lean statement robust if it turns out otherwise.
5. *Base case sanity.* `improve` at `σ = τ₁` must hold from hand-off data: `.b2E` needs `E^A_j(τ₁) ≤ Ê_j`, and
   `H2 + H2f ≤ Ê_j` with ratios 2.38 / 34.8 / 112 [exact]. Fine.

### 3.3 `hairK` against `improve` / Lemma U after the re-tune (`bsC′ = (0.9, 0.5, 0.6, K.Eh, 0.52)`)

| Row | Needed at `hairK` | Check |
|---|---|---|
| `.b2core` `s0` | `S0core(Ê) + dCore₀ ≤ 0.6·0.0153` | 0.0072087 / 0.0153 = **0.4712** [mp] |
| `.b2core` `s1` | `S1core(Ê) + dCore₁ + χ ≤ 0.6·0.6` | 0.1729 [mp] |
| `.b2core` `f0` | `c_U α₁ 60^p + S0core ≤ 0.6·0.11` | 0.1833 at `α₁`; 0.2621 at `2.5e-4` [mp] |
| `.b2core` `f1` | `p c_U α₁ 60^p + S1core ≤ 0.6·0.52` | 0.2249 at `α₁`; 0.2420 at `2.5e-4` [mp] |
| `.b2E` | S(A) `Ê(N̄²) ≤ hairK.Eh` for `N̄² ≤ N2supR` | `hairK_leaf` (compiled) |
| `.b3bc` | `hBh` at `hairK.Bh` | `hairK_Bh` (compiled); `qB3bc_le_052` |
| `.b1c` | 0.7892 certified; OR `w′` row 0.7656 | ≤ 0.9 |
| `.f2` | `ā/10⁻⁶ = 0.214` (0.219 from boxes, audit) | ≤ 0.5 |
| BeBox | `c′ + 10⁻³ = 0.601 < 1` | [exact] |
| Lemma U | `Bfine ≤ 2·hairK.Bh`; lower bounds of `Closure.lean:47` | true [exact]; lemma missing (H-1) |
| (F1) | `C0_k + C1_k T ≤ hairK.C0 k + hairK.C1 k T`, `k = 1, 2` | `hairK_F1` (compiled) |
| flux | `C0 2 = 116.3593`, `C1 2 = 0.2605999` above the certificate's inputs | covered by `Flux2/ConstsR` (WAVE0: nodes ≥ the hairK replay) |

`SA_leaf_statementR` only proves the `< 1×` forms of the four core rows (`SA/LeafR.lean:33–36`). The `≤ 0.6×`
forms above are true with room but are **not yet Lean lemmas**; the `improve` producer for `.b2core` needs them
(same witnesses, new right-hand sides). Add four rows to `SAProof/LeafR.lean` or a small `LeafR06.lean`.
Also owed for that producer: H-3 (`abar ≤ α₁`).

So: `hairK` is consistent with what `improve` and Lemma U need after the re-tune. Open items are missing small
lemmas (H-1, H-3, the `0.6×` leaf rows), not wrong numbers.

## 4. Statements for wave 2

Conventions: `B := bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend`; `variable` block as in
`BeBoxInduction.lean:426`. Names of existing objects are as in the tree; `FluxObligation` is new (it is in
DESIGN1 only as a name).

### 4.1 `FluxObligation` (new def; put it in `Traj/TrajCanon.lean` or a tiny `Traj/FluxObl.lean`)

The window chart `uC` is obtained existentially inside `TrajCanon` (`pathChart_bsCanon`), so the interface must
quantify over every chart of the window:

```lean
/-- Interface to the flux producer (DESIGN1 D3): on every window with the members other than B1(a,b), `Jet810`
and `Be0`, the flux data hold for the slice of every U-1 chart of the window. OPEN until F3–F7. -/
def FluxObligation (S : Shrinker) (D : SlowData6) (γ : ℝ × ℝ → ℂ) (θtip τ₁ : ℝ) (P : ℝ → P4) (B : BSData)
    (K : BSConsts) (τmod : WithTop ℝ) (FC : Flux2.Flux2Consts) : Prop :=
  ∀ σ : ℝ, τ₁ < σ → (σ : WithTop ℝ) < τmod →
    (∀ τ ∈ Icc τ₁ σ, Cells.MemOthers S D.toSlowData γ θtip B K τ ∧ Jet810 (B.w D.toSlowData τ) ∧
      Be0 (B.w D.toSlowData τ)) →
    ∀ (W : Set (ℝ × ℝ)) (uC : ℝ × ℝ → ℝ),
      U1ConclX S D.toSlowData5 γ θtip (fun Q => AMod S D.toSlowData γ θtip Q 0)
        (fun Q => AMod S D.toSlowData γ θtip Q 1) (fun Q => AMod S D.toSlowData γ θtip Q 2)
        (fun τ => (P τ).1) (fun τ => (P τ).2.1) (fun τ => (P τ).2.2.1) (fun τ => (P τ).2.2.2) τ₁ σ W uC →
      (∀ p ∈ U1.rect τ₁ σ, B.u p = uC p) →
      Flux3.FluxTraj S D.toSlowData FC τ₁ σ (fun τ => (P τ).2.2.2)
        (fun τ => AMod S D.toSlowData γ θtip (P τ) 0) (fun τ => -(AMod S D.toSlowData γ θtip (P τ) 1))
        (fun τ => U1P.wSl D.toSlowData (fun τ => (P τ).2.2.2) uC τ)
```
The arguments `(α, a, b, w)` are exactly those at which `lamRate_le` states `K0OR`, `K2OR`
(`EnergyRate.lean:60–65`). Only `σ > τ₁` (the case `σ = τ₁` is `trajHyp_τ₁`).

### 4.2 `Traj/TrajCanon.lean`

```lean
/-- **`TrajObligationJB` for `bsCanon`** at the table `A15`, the verifier RHS `Cells.totS`, any `K₀`.
Slack `s′ = hairFlux.s − 1.32e-33`, `C′ = hairFlux.Cp`, `S′ = hairFlux.Sp`,
`φ τ = muL * epsI * U1P.phi2 hairFlux.toPhi2C (wSl … uC τ)` (window chart `uC`); `σ = τ₁` by `trajHyp_τ₁`. -/
theorem trajObligationJB_bsCanon (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip) (htip : SigmaTipBox S)
    (hτm : (τ₁ : EReal) < τm)
    (hsol : ∀ τ : ℝ, τ₁ ≤ τ → (τ : EReal) < τm →
      P τ ∈ OMod S D.toSlowData I γ θtip ∧
        HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Ici τ₁) τ)
    (hNE : NumEIW S eiC) (hNT : NumEIT S D.toSlowData (BU1 S) eiC) (hE02 : E02Num S D.toSlowData e02C)
    (hSpec : NumSpectral S D.toSlowData e02C) {Bf : Finset ℝ} (hMH : ModM.ModHairNum2 S D.toSlowData (BU1 S) Bf)
    {P₁ : FramePt} (hP : toFP (P τ₁) = P₁) (H : HandOffWith S D.toSlowData γ θtip P₁ u θ h ϑ θend)
    {K₀ : BSConsts}
    (hFl : FluxObligation S D γ θtip τ₁ P (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend)
      (Cells.bsConsts Cells.A15.table τ₁ K₀) (toWithTop τm) hairFlux) :
    TrajObligationJB S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) K₀
      (toWithTop τm) Cells.A15.table Cells.totS

/-- **`TrajObligation` for `bsCanon`** from the flux interface and `improve` (BeBox + jet inductions). -/
theorem trajObligation_bsCanon_of_flux (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip) (htip : SigmaTipBox S)
    (hN : Hairclip.Num.TipS S) (hR : ArmRampS S) (hCo : ArmCoreS S)
    (hτm : (τ₁ : EReal) < τm) (hsol : …same…)
    (hNE : NumEIW S eiC) (hNT : NumEIT S D.toSlowData (BU1 S) eiC) (hE02 : E02Num S D.toSlowData e02C)
    (hSpec : NumSpectral S D.toSlowData e02C) {Bf : Finset ℝ} (hMH : ModM.ModHairNum2 S D.toSlowData (BU1 S) Bf)
    (hC : Cells.CellsCert Cells.totS Cells.A15.table)
    {P₁ : FramePt} (hP : toFP (P τ₁) = P₁) (H : HandOffWith S D.toSlowData γ θtip P₁ u θ h ϑ θend)
    {K₀ : BSConsts}
    (hFl : FluxObligation S D γ θtip τ₁ P (bsCanon …) (Cells.bsConsts Cells.A15.table τ₁ K₀) (toWithTop τm) hairFlux)
    (hIm : improve_statement S D.toSlowData γ θtip (bsCanon …) (Cells.bsConsts Cells.A15.table τ₁ K₀)
      (toWithTop τm)) :
    Cells.TrajObligation S D.toSlowData γ θtip (bsCanon …) K₀ (toWithTop τm) Cells.A15.table Cells.totS
```
Proof of the second: the term of §3.1 with `hJ := Cells.totS_jointScaling`, `hOJB := trajObligationJB_bsCanon …`.

Field map for the first, `σ > τ₁` (chart from `pathChart_bsCanon`, GS from `MemOthers`):
`le`; `lyap_eq`, `x_nonneg` (`Cells.lyap_stateOf`, `stateOf_nonneg`); `Λ_cont`, `al_cont` (`Lam_al_cont`);
`G_int` (`G_int_wSl`); `φ_nonneg`, `φ_int`, `flux_win`, `Cp_nonneg`, `Cp_le` (`Flux3.trajHyp_flux_fields_traj`
with `hairFlux_arith`, `Flux2.flux2Standing_of_U1c`; `Cp_le` by `hairFlux_twoC`); `s_pos`, `Sp_le`
(`hairFlux_sPrime_pos`, `hairFlux_Sp_le_sPrime`); `energy` (`lamRate_le` + `FluxTraj.k0_le` +
`Flux3.abs_k2_le_split_traj` + `Flux2Arith` last conjunct + `muFLUX_le_F0`, then the FTC inequality — **to be
written**); `alpha_ode` (`alphaODE_wSl`); `init_L`, `init_al` (`init_bsCanon`).
`hNT`, `hSpec` are `hMod.numT`, `hMod.spec` when called from `EndgameCanon3`; `E02Num` = `⟨hMod.e0t, hMod.e0n,
NumGard, NumE02T⟩`, of which only the last two are new.

### 4.3 `Glue/EndgameCanon3.lean`

**Step A (provable now, W1D files only).** `endgame_handOff'` at `T := Cells.A15.table`, general `totS`, `K₀`,
with the inner antecedent `Cells.TrajObligation …` replaced by
`Traj.TrajObligationJB S D.toSlowData γ θtip (bsCanon …) K₀ (toWithTop τm) Cells.A15.table totS`, and the premises
`hT`, `hLP` dropped (`tableCheck_A15`, `lbarPeak_A15`). Name: `endgame_handOff_JB`. Everything else verbatim.
Proof: `obtain ⟨τm, P, hP, hlt, hsol, ht1, hrest⟩ := endgame_handOff' …`; re-obtain `hγ, hsym` by
`flowIend_of_maxCDF` as `EndgameCanon2.lean:75–76`; `refine ⟨τm, P, hP, hlt, hsol, ht1, fun hOJB hL hIm hLO => hrest
(§3.1 term) hL hIm hLO⟩`.

**Step B (after `TrajCanon`).**

```lean
/-- **The endgame at the concrete constants** (`A15`, `Cells.totS`, `hairK`), with `TrajObligation` reduced to the
flux interface. -/
theorem endgame_handOff''
    (S : Shrinker) (D : SlowData6) (t₀ : ℝ) (Tmax : ℝ≥0∞) (γ : ℝ × ℝ → ℂ) (θtip τ₁ : ℝ)
    (u θ h ϑ : ℝ → ℝ) (θend : ℝ) {P₁ : FramePt} {NumU : Prop} {Bf : Finset ℝ}
    (hN : Hairclip.Num.TipS S) (hA : ArmEndS S) (hR : ArmRampS S) (hCore : ArmCoreS S)
    (hDP : SA.DProfFacts D.toSlowData)
    (hC : Cells.CellsCert Cells.totS Cells.A15.table) (hNum : NumU)
    (hNE : NumEIW S eiC) (hMod : ModM.ModNum S D.toSlowData (BU1 S))
    (hE02 : E02Num S D.toSlowData e02C) (hMH : ModM.ModHairNum2 S D.toSlowData (BU1 S) Bf)
    (hGC : GS2Cells S D.toSlowData) (hGP : GS2Sups S D.toSlowData)
    (hγM : MaxCDF Tmax γ)
    (hsymT : ∀ T' : ℝ, 0 < T' → ENNReal.ofReal T' < Tmax → U1.SymAbout (Ioo 0 T') γ θtip)
    (ht₀ : 0 ≤ t₀) (h01 : t₀ < P₁.t) (h1 : ENNReal.ofReal P₁.t < Tmax)
    (H : HandOffWith S D.toSlowData γ θtip P₁ u θ h ϑ θend) (hl1 : P₁.lam ≤ 6.75e-5) :
    ∃ (τm : EReal) (P : ℝ → P4), toFP (P τ₁) = P₁ ∧ (τ₁ : EReal) < τm ∧
      (∀ τ : ℝ, τ₁ ≤ τ → (τ : EReal) < τm →
        P τ ∈ OMod S D.toSlowData (Iend t₀ (Tmax : EReal)) γ θtip ∧
          HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Ici τ₁) τ) ∧
      (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).t1 = P₁.t ∧
      (Traj.FluxObligation S D γ θtip τ₁ P (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend)
          (Cells.bsConsts Cells.A15.table τ₁ hairK) (toWithTop τm) hairFlux →
        LemmaU.launch_statement NumU (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend)
          (Cells.bsConsts Cells.A15.table τ₁ hairK) →
        improve_statement S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend)
          (Cells.bsConsts Cells.A15.table τ₁ hairK) (toWithTop τm) →
        late_open_statement S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend)
          (Cells.bsConsts Cells.A15.table τ₁ hairK) (toWithTop τm) →
        ∃ (T' : ℝ) (pstar : ℂ),
          EndgameConclusionL Tmax … γ (bsCanon …).t1 … (hairclipConsts 0.52 (0.0036 / P₁.lam)) T' pstar ∧
            T' - (bsCanon …).t1 ≤ 2.1e-17)          -- conclusion verbatim from `endgame_handOff'`
```
Proof: `endgame_handOff' S D t₀ Tmax γ θtip τ₁ u θ h ϑ θend hairK Cells.A15.table Cells.totS hN hA hR hairK_Eh_pos
hairK_K6 hairK_C0 hDP Cells.tableCheck_A15 hC Cells.totS_jointScaling hNum hCore hNE hMod hGC hGP lbarPeak_A15 hγM
hsymT ht₀ h01 h1 H hl1`, then as step A with `hO := trajObligation_bsCanon_of_flux … hFl hIm`.

### 4.4 What remains assumed after wave 2 (plainly)

Inside the conclusion (open proof obligations, for the produced `τm`, `P`):
1. **`FluxObligation`** — flux data along the trajectory (units F3–F7; needs the sharp shell chart A6).
2. **`LemmaU.launch_statement NumU`** — Lemma launch (a) + (K2) at `τ₁`.
3. **`improve_statement`** — the implication step of the bootstrap (S(A), modulation sups, boxes, Lemma U, Lemma W).
   Used twice: by the bootstrap and by the BeBox induction.
4. **`late_open_statement`** — (F1) / B3U(a) / B4 in the open step.

Outer premises (certified numbers or data, none proved in Lean):
- shrinker tables: `Num.TipS S`, `ArmEndS S`, `ArmRampS S`, `ArmCoreS S`, `GS2Cells`, `GS2Sups`, `SA.DProfFacts`;
- verifier numbers: `NumEIW S eiC`, `ModM.ModNum S D (BU1 S)` (contains `NlPair`, `NumEIT`, `NumSpectral`,
  `NumE0T/N`), **new:** `E02Num` (new parts `NumGard`, `NumE02T`) and `ModM.ModHairNum2 … Bf`;
- **`Cells.CellsCert Cells.totS Cells.A15.table`** (the cell certificate; its verifier replays the same Python,
  audit);
- `NumU` (free `Prop`, not instantiated — Lemma U M10);
- flow: `MaxCDF Tmax γ`, symmetry `hsymT`, `0 ≤ t₀ < P₁.t`, `ofReal P₁.t < Tmax`;
- hand-off: `HandOffWith S D γ θtip P₁ u θ h ϑ θend` and **`P₁.lam ≤ 6.75e-5`**.

No longer premises after wave 2: `tableCheck` (`tableCheck_A15`), `JointScaling` (`totS_jointScaling`),
`LbarPeak` (`lbarPeak_A15`), `hEh`, `hK6`, `hC0` (`hairK_*`), and the free `K₀`, `T`, `totS`.

## 5. Fix list

| # | Where | Fix | Blocks |
|---|---|---|---|
| C-1 | `TrajCont.lean:116` | `EI.iteratedDeriv_wTilde_of_ltL0 S hx.2 4` | `TrajCanon` |
| C-2 | `TrajCont.lean:92` | `EIMod.continuous_rho` (or `EI.continuous_rhoL0`) | `TrajCanon` |
| C-3 | `TrajCont.lean:50` | delete duplicate, use `EI.measurable_iteratedDeriv_succ` | — |
| C-4 | `TrajCont.lean:38` | compile; if `fun_prop` fails, split `totS` into `totS_H/L/NEG` | `TrajCanon` |
| H-1 | `HairConsts.lean` | add `hairK_Bh_pos`, `hairK_Bh_lower` | Lemma U glue (not wave 2) |
| H-2 | `HairConsts.lean:111` | docstring: `4N₂^ref` is the reference level, `N2supR` the bootstrap level | — |
| H-3 | new, next to `lbarPeak_A15` | `A15.table.abar τ₁ τ ≤ 1.5e-4` for `τ ≥ τ₁` | `improve` producer |
| L-1 | `SAProof/LeafR.lean` (or new) | the four core rows at `≤ 0.6×` (values §3.3) | `improve` `.b2core` |
| B-1 | `BeBoxInduction.lean:255` | optional: split `himp` into `τ₁` case + `Be0`-conditional case | — |
| B-2 | `BeBoxInduction.lean:262` | replace `hr6` by `0 ≤ r` | — |
| R-1 | records | hash of `AlphaODE.lean` (6c93c039…) and, once compiled, `TrajCont.lean` into a SOURCES file | — |

## 6. Not checked

- No compile; proof bodies of the compiled files were read, not re-elaborated. For `TrajCont` only the lemma
  names were checked, not argument orders (except C-1) or whether `fun_prop` terminates.
- `lbarPeak_A15`'s two kernel `decide`s and `muFLUX_le_F0`'s arithmetic were not recomputed (compiled; the flux
  nodes were recomputed exactly in R_W1BC).
- §3.2 item 4 is a reading of the *planned* producers of `improve`; no proof of `improve` exists.
- §3.3 core rows: mpmath intervals on the Lean literals (`Ê`, `dC0`, `dC1`, `chiC1`, `c_U`, `p`, `α₁`), not a
  Lean proof. The dependence of `N2supR` on `β = 2` is from `lemmaU_v44.tex:401` and the old/new values, not
  from rerunning Lemma N.
- That Lemma U's `NumU` literals were computed at `C0₂ = 116.3593`, `C1₂ = 0.2605999` (the `hairK` values)
  rather than the unrounded chain values was not checked.
- `HandOffWith`, `CellsCert`, `ModNum` contents were not re-audited here (see AUDIT.md).
