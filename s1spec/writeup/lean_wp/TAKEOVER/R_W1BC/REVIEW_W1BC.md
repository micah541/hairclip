# REVIEW_W1BC — statement review of wave 1B (Traj) and wave 1C (Flux3)

Fable, 2026-12-08. Read-only on the repo (`C:\Users\micahw\hairclip`, main fa9efc4 + uncommitted new files).
No Lean was compiled; "compiled" below means the W1B/W1C compile logs (rc=0), not my own run.
Reviewed file hashes: `SOURCES_SHA256.txt` (RepSlice, ModState, EnergyRate equal the W1B report's hashes).
Labels: **[read]** read in the Lean source, **[hand]** derived by hand here, **[exact]** exact rational Python,
**[sym]** sympy, **[float]** float diagnostic. Tools: `tools/chk_literals_arith.py`, `tools/grid_fields.py`
(nice 19, `ulimit -v 800000`).

## Verdicts

| File | Verdict |
|---|---|
| `Traj/RepSlice.lean` | **OK** |
| `Traj/ModState.lean` | **OK** |
| `Traj/EnergyRate.lean` | **OK** |
| `Flux3/Defs.lean` | **OK** |
| `Flux3/ShellNum.lean` | **OK WITH FIXES** (S-1 literal convention / header wording, S-2 thin `c1bar` relation, S-3 no `W(57)` field) |
| `Flux3/PtHyp.lean` | **OK WITH FIXES** (P-1 Arith instance owed, P-2 unused half of `be`; statements TRUE and provable) |
| `Flux3/Traj.lean` | **OK** (T-1, T-2 are notes for `TrajCanon`) |

Nothing is blocking. No statement was found false or vacuous. F5/F6 may start on the statements as written.

## Answers to the key questions

1. **Is `FluxShellNum` faithful to the certificate?** Yes.
   - zeta: Lean `zeta = S7((x-10.25)/6) * S7((60-x)/3)` (`DefsCutoff.lean:185`); the first factor is 1 for
     x >= 16.25, so on a neighbourhood of [57,60] it is the certificate's `S7((60-x)/3)` (`flux2_coef.py:189`) [read].
   - Junk values: `iteratedDeriv 4 zeta` is 0 at 57 and 60 (one-sided derivatives of zeta''' are 0 and -/+840/81).
     At both points every field that contains `zj 4` is true: `coefD2 0`, `pc00`, `X0lin` all evaluate to 0 there,
     because zeta'(57) = zeta''(57) = zeta'''(57) = 0 and zeta(60) = ... = zeta'''(60) = 0 [hand].
   - psi' = phi': `dpsi = (1-blendW)*4x/(1+x^2) + blendW*dphi`, `blendW = 1` for x >= 38.25 (`DefsCutoff.lean:238-241`);
     `psi2W = dpsi^2 - psiP2 = W''/W`, as `flux2_coef.py:206-207`. `wW = exp(-int_0^x dpsi)` is the certificate's
     psi (2 log(1+x^2) to 30.25, S7 blend, then phi), so `omW2` (`W(57)/inf psi'`) is about the same W [read].
   - q: `S.q x = <Gamma, T>` with `q - x -> sigmaTip` (`Shrinker.lean:59-95`), i.e. q at sigma = x + sigma_tip,
     which is what the step-1 balls enclose (`flux2_coef.py:200-202`, `q in sigma +/- qs`); `ccH = 7km + q/4` [read].
   - Table fields `t_*`: same shapes as `NumEIT.ZB_*` (`EIS/NumT.lean:180-249`: `atB/atBa/atBb`, `BoxF`, `B0/B1`
     off `B`), restricted to [57,60]; source is the `sub/[57,60]` table of `c2_t3d.json` (`c2_t3d.py:149`) [read].
   - Pair coefficients: I re-derived `pc20, pc21, pc10, pc00` by hand from
     `W zeta g (J K4 + J' K3 + k^2 K2 + C_eff zeta' g)` with the one integration by parts of the (3,0) term; they
     agree with `Flux3/Defs.lean:39-51`. W1C's `check_pairs.py` rerun: all four pairs equal `flux2_forms.pkl`
     (sha 83c2a91d...) [sym]. `flux2_forms.json` lists exactly these pairs and the moved (3,0) term.
   - AM-GM weights and `kap0F`: equal `flux2_coef.py:244-254`; my exact evaluation gives
     (8.4642869999, 4.1739443774, 2.2674466925), the certificate's `kappa0` [exact].
   - Float grid (200k points, corners of the J, J', mt ranges) of the *Lean-shaped* fields against the literals:
     all 14 non-table sups are below the literal, ratios 0.9909 (`G00`) to 0.99999 (`z1`) [float]. So the Lean
     definitions and the literals describe the same objects.
2. **Are `k0_of_pt_statement` / `k2_of_pt_statement` true and provable as stated?** Yes [hand, term by term].
   - `orRest = J K4 + J' K3 + k^2 K2 + (ccH - (a Q_u + b C_u)) zeta' g + zeta (c0' + a E_A' + b E_B') w` with
     `J = 1 - c`, `J' = -c'` follows from `commL1` (`K6/EIStatement.lean:131`) and `EIS/Defs.lean:293` [read].
   - (a): every term of `K0OR` has a counterpart in `K0form`: four pairs -> `kap0F`; `-(W zeta v)' N_low` ->
     `(N1 + kap2 N0)(...)` via the existing `abs_Nlow_le` (`EI/L0Nlow.lean:41`, same monomials and `s`);
     the `w` term -> `N0 * (1/2) omW * (c0p + 2 abar EA1)`. `(0,0)` is one-sided, which is the right direction for
     an upper bound. `K0form` equals `flux2_assemble.py:62-67` except the safe `2 abar`.
   - (b): `D2v = sum coefD2 i * g^(i)` (Leibniz, checked); the rows of `Xform`, `x3form` and the `d110 N2bar s2`
     term match `NlowD` (`EI2/NlowD.lean:216-230`) monomial by monomial and equal `flux2_coef.py:343-350`.
   - Regularity: `EIReg` suffices. (a) needs only `w4` (C^4 on (-1,61)); (b) needs `w^(5)`, `u0^(5)` off the
     finite set `B` and bounded (`w5`, `w5b`, `s5`, `s5b`), which is enough for integrals. The closed forms
     `hasDerivAt_cAt`, `hasDerivAt_NlowD`, `abs_E0c_le`, `c0x'_eq` exist [read]. Replacing GATES's
     `ContDiffOn 5` by `EIReg` is necessary, not just convenient: the slice contains psi3_hat, which is only C^4.
   - Box membership: on [57,60] `BoxF` needs |alpha| <= 2.5e-4, |w| <= 1/2, |w'| <= 0.02; these are `EIBox.Ba/Bd/Bc`.
     Mean-value points stay in the box (convex). `1 - k u != 0` and `1 - k u0 != 0` come from `t_kU < 1`.
   - Non-vacuity: hypotheses are satisfiable by small `w` (e.g. w = 0, alpha = 0 given the `D`-regularity in
     `EIReg`); `K0Arith`, `K2Arith` hold at `flux2Consts_hairR` with rooms K0bar 1.69e-6, Dpt 6.36e-6,
     Xpt 3.29e-6, x3 2.20e-6, a3 1.63e-6, d110 8.9e-7 [exact, my own script; equal to W1C's numbers].
   - The GATES §C counterexample is excluded: it violates `be` (second half) and `nbar`.
3. **Are the hypotheses discharged by the trajectory?** Yes, for the slice `wSl D alpha uC tau` on a window:
   - `box`: `stateBoxes_of_mem` (first component), as in `EnergyRate.lean:86-88`;
   - `ab`: `MemF2` is the fixed `|B.a|, |B.b| <= 1e-6` (`BSMembers.lean:205`), independent of `K`; with
     `(a, b) = (A0(P), -A1(P))` from `pathChart_bsCanon`;
   - `be`: `EnergyRate.lean:92-98` already builds `BeBox eiC wb` from `Be0` + `StateBoxes` (the endpoint x = 60 is
     covered by `deriv_eq_wD1_rep`); then `be_of_BeBox`;
   - `reg`: `eiReg_of_U1ConclX` gives `EIReg D (BU1 S) (wSl ...)` (`U1P/U1Main.lean:117`). **So `FluxShellNum`
     must be assumed at `B := BU1 S`**, the same set as `NumEIT` in `ModNum`;
   - `nbar`: unit F3 (not written; needs the shell chart A6). This is the only open input.
4. **Does `FluxTraj` compose into `endgame_handOff'`?** Yes, no hidden gap found; see T-1, T-2, C-1..C-3.
   - `lamRate_le` states the rate with `K0OR/K2OR` at `(alpha, A0(P), -A1(P), wSl)`; `FluxObligation` (DESIGN1)
     gives `FluxTraj` at exactly these arguments.
   - `TrajHyp.energy` needs `2 int (totS + T.F0 - s + phi)`. With `Flux2Arith`'s last conjunct and
     `AEq.F0 = (1 - 1e-12) mu (FLUX0 + eps_I FLUX2)` (`Cells/Table.lean:97`): `1e-12 * mu(...) = 1.312192e-33
     <= 1.32e-33`, `Sp <= s - 1.32e-33`, `2 Cp <= twoC` (room 3.02e-5), `s <= F0' - mu K0bar - mu eps K2pt`
     (room 2.7e-6) at the hairR literals [exact].
   - The standing context of the W1B lemmas (`hγ`, `hsym`, `htip`, `hτm`, `hsol`, `hP`, `H`) is literally what
     `endgame_handOff'` produces (`EndgameCanon2.lean:76-84`, `I = Iend t0 Tmax`).

## Findings

### Flux3/ShellNum.lean
- **S-1 (should fix, records).** Header line 9 says "Every literal is the certificate's outward double (`up`)".
  22 of the 44 literals are the shortest decimal of that double and lie *below* its exact binary value by less
  than half an ulp (e.g. `t_c_b`, `t_d110`, `z2..z4`, `fa0`, `fa1`, `fa3`, `kap2`, `G00`, `X0lin`, `c1bar`,
  `t_kU`; list from `tools/chk_literals_arith.py`) [exact]. All 44 are >= the certificate's arb enclosure
  (the `arb` string), which is what `numerics_table` compares, so every field is still certified. But the project
  convention since RC1 S-2 is literal >= exact `up` double. Fix: let `gen_shellnum.py` emit an outward decimal
  (or reword the header to "shortest decimal of `up`, >= the arb endpoint").
- **S-2 (should fix with S-1).** `fsl_facts` (`PtHyp.lean:124`) has `t_c_a + t_c_b*s1F <= c1bar` with room
  4.6e-19 absolute (2.4e-16 relative, about one ulp) [exact]. If S-1 moves `t_c_b` up, this can fail. Safer:
  define the J' range of the `G` fields by `FSL.t_c_a + FSL.t_c_b * s1F` (smaller than the certificate's ball,
  so still certified), or pad `c1bar`.
- **S-3 (note).** The ranges `|J-1| <= cbar`, `|J'| <= c1bar`, `|mt| <= mTb` use the Lean literals, which differ
  from the certificate's balls by < 1 ulp in either direction. The G literals have slack >= 7e-5 relative over
  the true sups [float grid], so this is harmless; it is an argument by slack, not a bit-exact reading.
- **S-4 (note for F3/F4).** DESIGN1 §4.3 F2 lists `W(57)`; `FluxShellNum` has no `wW <= W57` field. F5/F6 do not
  need it; F3/F4 (`N_l^2 <= W(57) M_l^2`) do. Put it in the F3 Num structure.
- `c0p = 2.66e-85` (printed arb endpoint, above the `up` double): fine.
- Name reuse (`kap2`, `c0p`, `k2`, `z1..z4` as field names, functions and `FSL` literals) is legal and compiled,
  but F5/F6 proofs should write `Flux3.kap2` / `FSL.kap2` / `hS.kap2` explicitly.

### Flux3/PtHyp.lean
- **P-1 (owed, small).** `K0Arith flux2Consts_hairR /\ K2Arith flux2Consts_hairR` is not yet a Lean theorem
  (W1C says so). True [exact]. Add it when `ConstsR` settles; it is the only non-vacuity fact of the unit.
- **P-2 (optional).** The first half of `FluxPtHyp.be` (`|w'| <= 0.0153` on OR) is not used by (a) or (b): the
  certificate's coefficient tables use the B-c box 0.02, and `s0` enters only the data/chart stages. It is
  harmless (available from `Be0`), but it ties F5/F6 to the hard half of BeBox for no reason. Either drop it or
  say in the docstring that only `be.2` is consumed.
- **P-3 (docstring).** `FluxPtHyp.box` carries the whole `EIBox` (incl. `Bb`, `Bf`), of which only `Ba`, `Bc`,
  `Bd` are used; fine, since the trajectory supplies `EIBox`.
- The "2 abar" deviation is safe and costs ~1e-69.

### Flux3/Traj.lean
- **T-1 (note for `TrajCanon`).** `trajHyp_flux_fields_traj` returns `0 < FC.s` and `FC.Sp <= FC.s`, but
  `TrajCanon` uses `s' = FC.s - 1.32e-33`. The two fields `s_pos`, `Sp_le` for `s'` must be proved separately
  (norm_num at hairR; true [exact]) or the lemma generalised to any `s' ` with `Sp <= s'`, `0 < s'`.
- **T-2 (note).** `flux2_I3p_traj` (I3p with `eiC.FLUX0/FLUX2`) is not what `TrajHyp` consumes; the energy field
  needs the pointwise inequality directly (`k0_le` + `abs_k2_le_split_traj` + `Flux2Arith`). Both are present.
- `fluxTraj_of_pt` takes the two statements as hypotheses; after F5/F6 replace them by the theorems.

### Traj/RepSlice.lean, ModState.lean, EnergyRate.lean
- Statements match DESIGN1 §3.2 (ii)-(iv); the six listed deviations are generalisations or renamings, none
  weakens a conclusion or hides a hypothesis [read].
- `lamRate_le`'s left side is exactly `trajOf.Λ`, its `totS` arguments exactly `trajOf.al`, `trajOf.x`.
- **C-1 (note).** New fixed-number premises: `hNT`, `hSpec`, `hE02` are contained in the existing `hMod :
  ModNum S D (BU1 S)` (`ModM/ContSetM.lean:42-52`: `numT`, `spec`, `e0t`, `e0n`); only `hMH : ModHairNum2` (and
  later `FluxShellNum S D (BU1 S)`, the F3 Num structure, `ChartNum`) are genuinely new premises of
  `EndgameCanon3/4`. I did not check that `E02Num` is exactly `e0t /\ e0n`.
- **C-2 (note).** `lamRate_le` needs `τ₁ < σ`; the case σ = τ₁ is `TrajInit` (design), not yet written.
- **C-3 (note).** `FluxObligation` in DESIGN1 is stated for a general `K`; F3's `N̄_l` need the `hairK`
  constants, so `fluxObligation_bsCanon` can only be proved at `K = bsConsts A15 τ₁ hairK` (or with explicit
  inequalities on `K`). Not a defect of the reviewed files.

## Not checked
- No Lean compile; the bodies of proved theorems were read, not re-elaborated.
- The 24 `t_*` table literals were compared with `flux2_coef.json` only (and that file's assertion against
  `c2_t3d.json`); I did not recompute the C2 sub-zone table.
- The interval sups (`z`, `fa`, `kap2`, `G`, `X0lin`) were cross-checked by a float grid only.
- `nbar` (F3), the window bounds (F4) and the shell chart (A6) do not exist yet; nothing here says they close.
