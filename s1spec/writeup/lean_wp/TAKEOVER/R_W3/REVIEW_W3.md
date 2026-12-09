# REVIEW_W3: independent review of wave 3 (W3A TipRay links, W3B FluxM + EndgameCanon4)

Dec 9, 2026. Read-only review; no Lean compile, no repo edit. Repo `/mnt/c/Users/micahw/hairclip`, HEAD 2e66bc2 plus
untracked files. All ten reviewed files have the sha256 recorded in `W3A/SOURCES_SHA256.txt` / `W3B/SOURCES_SHA256.txt`
(re-hashed here), and the recorded per-file compile logs end `rc=0` for those files. Soundness of proofs is taken from
those logs (not re-run); this review checks statements, premises, definitions and certificates.

## Verdict

**No blocking finding. Nothing false found. No circularity.**

| File | Verdict |
|---|---|
| `TipRay/CanonBox.lean` | OK |
| `TipRay/CanonBS.lean` | OK (one consumer note, N-1) |
| `TipRay/ShellCont.lean` | OK (currently unused, N-2) |
| `FluxM/Num.lean` | OK |
| `FluxM/Norm.lean` | OK |
| `FluxM/OneTime.lean` | OK |
| `FluxM/Bridge.lean` | OK |
| `FluxM/Producer.lean` | OK |
| `FluxM/Canon.lean` | OK |
| `Glue/EndgameCanon4.lean` | OK |
| wave as a whole | OK WITH FIXES: records only (R-1..R-4) |

## 1. What was checked, and how

| Item | Method | Result |
|---|---|---|
| `ShellProfNum` literals vs pinned `chart4_shell.json` | exact rationals (python `Fraction`), own script | 9/9: literal >= `up` double >= arb upper; rooms 3.0e-7 .. 6.6e-6 (same as W3P) |
| `chart4_shell.json` pinned | `FINAL_manifest_v39.json` | sha 88307694... matches the file on disk |
| `ShellProfNum` integrands vs certificate code | read `code/chart4_shell.py:153-201` against `dProfC`, `sDer`, `Pj` | match (section 2) |
| `hairWit` vs `pf1_exact.json` witnesses | text comparison, 14 values | identical |
| `endgame_handOff'''` vs `endgame_handOff''` | mechanical diff of the two statement texts | identical after removing the `FluxObligation` antecedent and adding the 4 premises |
| `fluxObligation_bsCanon` conclusion | read against `Traj/TrajCanon.lean:38-50` | `Traj.FluxObligation S D gamma theta_tip tau_1 P (bsCanon ...) (bsConsts A15 tau_1 hairK) (toWithTop tau_m) hairFlux`, the exact antecedent of `endgame_handOff''` (`EndgameCanon3B.lean:49-50`) |
| member projections in `Canon.lean` | read against `MemOthers`, `MemScalar`, `MemLate` (`Cells/BSBridge.lean:55`, `BSMembers.lean:243-247`) | correct (section 4) |
| forbidden tokens | grep `sorry|admit|axiom|native_decide|implemented_by|maxHeartbeats|set_option|unsafe|opaque` in the 10 files | none |
| fixed-number premises | read `TipEncl`, `ChartNum`, `ShellProfNum`, `FluxShellNum(W)` in full | none is a trajectory fact (section 5) |

Not done: Lean recompile, `lake build`, independent exact replay of the seven `MDataArith` nodes (they are proved by
`norm_num` in `Num.lean:209-229`; the kernel check is the authority, and any theta weights with `theta_i > 0`,
`sum <= 1` are sound, so fidelity of `th3`/`th4` to `flux2_data.json` is not a soundness matter).

## 2. `ShellProfNum` (`FluxM/Num.lean:49-56`)

Pure fixed-number premise: fields quantify over `alpha` with `|alpha| <= 2.5e-4` only; the objects are `S.sigmaTip`,
`D.psi3`, `D.h2`. No `B`, `gamma`, `tau`, `w`.

Fidelity to `chart4_shell.py`:
- `dDint`: certificate `dD[k] = AL|D^k psi3' - 1.3056 p^k sigma^p| + AL^2 |D^k h2'|` at `x = sigma - STIP`, with
  `D^k` by Stirling numbers of `sigma d/dsigma` (`:167-169`). Lean: `sDer k (dProfC D alpha (-sigma_tip)) (log sigma)`,
  `dProfC = alpha(psi3'(y+c) - cU y^pExp) + alpha^2 h2'(y+c)`, `cU = 816/625 = 1.3056`, `pExp = 1.0246`
  (`SAD1/ChartTrue.lean:65`). Same function; the certificate bound is the triangle-inequality majorant. OK.
- `Pint`, `P2sq`: certificate `Pj[i] = AL|psi3^(i+1)| + AL^2|h2^(i+1)|` (`:158,165`), keys `P_int_ds[2,3,4]`,
  `P2sq = Pj[2]^4`. Lean `Pj D alpha j = alpha psi3^(j+1) + alpha^2 h2^(j+1)` (`ChartNum.lean:34`), index `i+2`,
  `Pj .. 2 ^ 4`. OK.
- Measure and range: certificate sums `sup^2 * log(s1/s0)` over 49 cells of `[54.75, 57.76]`; Lean integrates
  `(.)^2/sigma` over `[57+sigma_tip, 60+sigma_tip]` (resp. `dx/(x+sigma_tip)` over `[57,60]`), a sub-interval with a
  nonnegative integrand. Safe direction.
- Literals: outward, exact (table above). Tags read by `numerics_table --strict`: 3 OK, pinned (W3B log).
- Remark: the certificate uses the `s1chart` enclosure of `sigma_tip`, so `ShellProfNum S D` is certified for the true
  `S` (where `TipEncl S` holds); both are premises about the same `S`, so nothing is lost.

## 3. `MDataArith`, `hairWit`, `OneHyp`, `oneHyp_of_shell`

- `MDataArith K FC r` (`Num.lean:155-162`) has the seven W3P section 3 nodes in the stated shapes; the `s2` nodes are
  `Flux3.DataArith` (`Window.lean:100-106`). The level-4 list uses `FC.sig2c/sig2s` for the `s2` entry
  (`Num.lean:148,150`), as W3P requires for the order m3 -> s2 -> m4. `Producer.lean` proves in that order
  (`m3win` :390, `s2win` :425, `m4win` :427).
- `hairWit` = the 12-digit witnesses of `pf1_exact.json`; `hairWit_ok`, `mDataArith_hair` by `norm_num`.
- Physical meaning of the entries re-derived by hand: `QE = (1+rho)(ymax/28) 2 Eh_k` (`dsigma/sigma <= (1+rho) dY/Y`,
  `z^2 <= (y/28)(28/y) z^2`, `E^A <= 2 Eh`); `Fw = 2 ymax^5/28` (`z_{k+2}^2 <= (y^5/28) eps*om z^2`, (BPhi) with factor 2);
  `XA B 1 <-> sDer 3`, `XA B 2 <-> sDer 4` (`SA/Defs.lean:28`, `MemF1` at `BSMembers.lean:197`). Consistent.
- `OneHyp` (`OneTime.lean:49-67`) is an internal interface: produced only by `oneHyp_of_shell`, consumed only by
  `lvl0..lvl4`. It contains no number beyond the witness fields.
- `cov_le` (`Bridge.lean:186`): hypothesis `Y/(sigma Y') <= 1 + rho` is the direction needed for
  `dsigma/sigma <= (1+rho) dY/Y`; it is `ShellBounds` clause `(Y/sigma)^m / PJ0 <= 1+rho` at `m = 1`. Range
  `Y in [sigma - e, sigma + e]`, so `log Y in [ln 28, L1]`, `L1 < ln 700`. Correct.
- Continuity at `x = 60`: `ShellData` is stated on `[57, 60)` only (the chart needs `sigma - sigma_tip < 60`);
  `Ybd_closed` (`Bridge.lean:314`) extends `|Y - sigma| <= e` to the closed shell by continuity of the globally
  smooth slice chart; the identity itself is used only on the open interval `(57,60)` (`OneHyp.ident`), which is enough
  for integrals. Correct.

## 4. `fluxMData_of_shell` / `fluxObligation_bsCanon`: premises and circularity

Every premise of `fluxMData_of_shell` is discharged inside `fluxObligation_bsCanon` (`Canon.lean:88-144`) from the
window hypothesis of `FluxObligation` (`MemOthers and Jet810 and Be0` on `[tau_1, sigma]`), the given U-1 chart, the
solution clause and fixed-number premises:

| Premise | Source in `Canon.lean` |
|---|---|
| `SAReg B sigma` (instead of `hsm`) | `sa_smooth_of_modulation` (needs `a <= 1/4` from (F2), `MemReg`) + `sa_alpha_smooth_of_U1Concl` (:129-132) |
| slice smoothness | `slice_contDiff hU` |
| `B.alpha = alpha`, `|alpha| <= 2.5e-4` | `pathChart_bsCanon`; `MemB1c.alpha` (box member, not B1(a)) |
| `wSl = B.w` on `[-60,60]` | `wSl_eqOn` |
| `ShellData` | `shellChart_bsCanon` from `FluxPtHyp0` (EIBox via `stateBoxes_of_mem`, `Be0`, (F2), `EIReg`), `700 <= Ymax` from (F2) |
| `E^A_j <= 2 Eh_j` | `MemB2.energy` (`.1.2.1.2.2.1.energy`) |
| `MemF1` at `tau' = sigma` | `MemLate` at `sigma` (`.1.2.2.1`); one time suffices because `MemF1 B K tau` quantifies over all windows ending by `tau` |
| `FluxWinReg` | `U1c_holds` from `hU` alone |
| `r.ok K`, `MDataArith`, `DataArith` | `hairWit_ok_bs`, `mDataArith_hair_bs` (`bsConsts A15 tau_1 hairK` has `Eh, C0, C1` of `hairK` by `rfl`), `dataArith_hairR` |

Circularity: none.
- The flux unit uses only `MemOthers` (which excludes B1(a,b)), `Jet810`, `Be0`. In particular the `alpha` box is the
  2.5e-4 box member, not B1(a); `Lambda` is not used. So the flux bound does not presuppose B1(a,b), which is what it
  is later used to prove (`trajObligationJB_bsCanon`, `TrajCanon.lean:60-131`).
- `MemF1` and `MemB2.energy` are bootstrap members assumed on the window; the consumer supplies them as hypotheses of
  `TrajObligation(JB)`, and `Be0` is supplied by the nested first touch (`trajObligationJ_bsCanon_of_be`), which calls
  `FluxObligation` only on sub-windows where `Be0` already holds. This is the paper's bootstrap order (flux lemma under
  the bootstrap set, strict improvement afterwards); the flux conclusion is not an input to its own hypotheses.
- Still open, outside this wave: `improve_statement` (which must improve `MemF1`, `MemB2`, `Be0`) remains an antecedent
  of `endgame_handOff'''`.

`endgame_handOff'''` (`EndgameCanon4.lean:26-61`): statement identical to `endgame_handOff''` minus the
`FluxObligation` antecedent, plus `hTE`, `hCN`, `hSP`, `hSW` (mechanical diff). The proof passes `hgamma`, `hsym` from
`flowIend_of_maxCDF`, as step B does.

## 5. Fixed-number premises: any trajectory fact in disguise?

No.
- `TipEncl S` (`SAD1/ChartTrue.lean:41`): two inequalities on `S.sigmaTip`.
- `ChartNum S D` (`TipRay/ChartNum.lean:109-153`): every field quantifies over free reals
  `sigma, alpha, w0, w1, w2` in fixed boxes (`RampBox`, `CoreBox`, `ShellBox`); `ramp_chi` has an existential majorant
  `M` depending on `sigma` only.
- `ShellProfNum S D`: section 2.
- `FluxShellNumW S D (BU1 S)` (`Flux3/ShellNum.lean:166-246`, `Window.lean:69-71`): tables over free
  `x, alpha, omega0, omega1` (`BoxF`), free `J, J', mt` in fixed intervals, cutoff/profile sups, `int_OR W`, `W <= W(57)`.
None mentions `B`, `gamma`, `P`, `tau` or a function `w`.

## 6. W3A files

- `CanonBox.lean`: G1, G2, G3, `wR_le_SA`, `rampSups_of_Lam` as in REVIEW_W2A section 4.1/4.2. G2 handles the trap
  `sigma in (32, 32.001)` by the split on `x <= 34.25`; for `x > 34.25`, `yOf x >= 34.25 - 2.2490776515 > 31`, matching
  `CoreBox`'s `0.6/31` (`ChartNum.lean:74`). Dropped `hub` premises are genuinely unused.
- `CanonBS.lean`: the three layers are correct; the dropped premises (`SigmaTipBox`, `hGS`, `hub`, `|alpha|` in the
  shell wrapper) are each derived (`tipEncl_bounds`, `MemReg.1`, `slice_contDiff`, `FluxPtHyp0.box`). Fewer premises =
  stronger theorems. `ShellData` (:99-116) = `shellChart_of_box`'s conclusion plus C-1.
- `ShellCont.lean`: statements are plain joint-continuity facts on `[tau_1, tau'] x R` under `ContDiffOn uC W`,
  `Om subset W`, `ContinuousOn alpha`; coefficient continuity correctly requires `PJ0 != 0` on the set. No premise issue.

## 7. Notes (non-blocking)

- **N-1** `rampChartC_bsCanon`, `coreChartT_bsCanon` (`CanonBS.lean:204,225`) require `tau_1 < sigma`. A consumer that
  needs the charts on the degenerate window `sigma = tau_1` (e.g. `SAHypT` at `tau' = tau_1` inside `improve`) must use
  the one-time layer with a hand-off representative, as `trajObligationJB_bsCanon` does for `sigma = tau_1`.
- **N-2** `ShellCont.lean` is imported by nothing: W3B got time-continuity from `FluxWinReg` (U-1 (c)) and
  `XA_continuousOnR`. Keep it out of the commit or mark it as spare.
- **N-3** `MDataArith` rooms are small (s2c 1.24e-6, m4c 4.07e-6) and the instance is tied to the current `hairK`,
  `FWL`, `ChartNum` shell and `flux2Consts_hairR` literals. Any change to those needs `pf1_spn.py` rerun and new
  witnesses.
- **N-4** `ShellProfNum` docstring says the integrals are "over the whole shell"; the Lean integrals are over the
  sub-interval `[57+sigma_tip, 60+sigma_tip]` (safe). Wording only.

## 8. Records owed (R)

- **R-1** No aggregator, no `lake build`, nothing committed: the ten files (and the wave-2A TipRay files they import)
  are untracked and checked per file only.
- **R-2** Unpinned: W3P outputs (`n1_sym.json`, `spn_literals.json`, `pf1_exact.json`), GATES `flux_gate*.json`,
  `chart_addendum.json` (source of the `ChartNum` shell literals used by `MDataArith`), the B-hat re-tune stage that
  set `hairK.Eh 2`.
- **R-3** `ChartNum`'s chi_k (k = 3, 4) identification rests on the W3P N-1 argument with one hand lemma (derivations
  agreeing on generators); the direct k = 4 cancel was not completed (memory). Label accordingly in the ledger.
- **R-4** W3A report says "no warnings"; `compile_ShellCont_1.log` has one linter warning (gone in `_2`). Cosmetic.
