# Review of WP-22-S (cells => B1, tail lemma, reflected integral: statements)

28 Nov 2026. Independent statement review (Fable). Read-only except this directory. No Lean compiled.
Target: `CWFlow/Hairclip/Cells/` (9 files; hashes equal `WP22S/SHA256SUMS_lean.txt`).
Tools: `tools/recheck.py` (-> `recheck.out`), `tools/noext_variant.py` (-> `noext_variant.out`); exact `Fraction`
arithmetic, 46 MB, < 1 s each. Labels: [exact] = exact rational recomputation, [read] = read from code/text,
[hand] = hand argument, [est] = estimate.

## Verdict: GO WITH FIXES

The four generic statements are faithful, true, non-vacuous and provable. The two tables pass an independent
re-implementation of `tableCheck`, and every literal is on the safe side of the certified JSON.
One design point should change **before** the proofs start (R-1: the extension step of D-3), because it moves the
tail barrier by 1.6e-4 and the chain's `J` constants do not have that room. Nothing else blocks.

## 1. Fidelity, truth, provability

| statement | verdict |
|---|---|
| `reflected_integral_statement`, `reflected_Y_statement` | Faithful to Lemma `F:lem:Z` in integrated form. True [hand]: `Z = P - min P`, `min P` nonincreasing. `phi >= 0` is not needed (harmless). |
| `march_step_statement` | Faithful to `closure.py:102-146` and Prop. `F:prop:abs` "March". True [hand]: alpha-touch uses only the state at the touch time (`beta(aup,hi) < bb <= lam c`, strict); Y-touch uses (C2) strict, (C3), integral Gronwall. The case `g(t0) = 0 = a0` (no derivative hypothesis at `t0`) is covered by the right-derivative comparison on `(t0, t2]`. `D` is a real parameter, so a step cut by `sigma` is an instance. |
| `tail_statement` | Faithful to `closure.py:159-193` plus floor paragraph and `F:prop:abs` "Tail"/"alpha-equation". True [hand]: scaled state in the anchor cell by `N(LF+2C') < hi LF` (strict) and `kappa^2 N <= a*^2`; `Y' <= -2 rho Y + 2F0` against `l' = -rho l` with `2F0 <= rho LF`. It is the correct written form of the tail lemma: `TAIL_LEMMA.tex` Lemma `tail` has a `beta` without `QBL*Lambda` and `STRIP`. |
| `cells_B1_statement` | Follows from the three lemmas by induction over the steps plus the Q->R transfer. Conclusion = `MemNoGap` with `bsConsts` (checked against `BSMembers.lean:155-159, 250`); `firstTouch_of_cells` has exactly the shape of `BootstrapHyp.first_touch` (`BootstrapStatement.lean:118`). |

What a cell certifies [read, `bb.py:125-172`, `rhs_iv.py:386-413`]: `alpha in [0, aup]`, all `x >= 0` (four angles in
`[0, pi/2]`, `D4, V4` unbounded through `q` and the radial lemma), `Lyap in [lo, hi]`. `MarchCellBound` / `AnchorBound`
quantify over exactly that set.

## 2. Design points

- **D-1 confirmed.** `constants.v4_level` (`constants.py:113`) returns 2.5e-4 for every `a_hi <= 2.5e-4(1+1e-12)`; all
  cells and both anchors have `alpha_hi <= 1.6e-4`; no other alpha-dependent table is read in the `NEW` path
  (`ramp_level` is behind the `return` at `rhs_iv.py:311`). `K.THETA = 0`, `DROPL = False` during the march and at the
  anchor call. The energy obligation then needs `|alpha| <= 2.5e-4`, which is `B1cBox.alpha`.
- **D-2 confirmed.** In the `NEW` path `L = Lv4` (`rhs_iv.py:305`), and `FL` is used once (`rhs_iv.py:228-229`):
  `L += MU*aflux0a + MUEPSI*aflux2a`. `c0'w` is `V0*C0W` inside `I0` (x-degree 2), not a floor. `tail_cert_log.txt`
  of `runs/P`: joint, floors=False: `H=(2,5)`, `L=(2,6)`, PASS.
- **D-3: B1 for the Lean barrier is a true statement and needs no new certificate data** (a cell certificate is a
  statement about states, not times; `stepCheck` of the extra step checks that the barrier stays in cell 9 / 8).
  **But the sentence "nothing downstream changes" is wrong; see R-1.**
- **D-5 confirmed.** Integrated form is implied by U-1 (`C^1`) and is what the first-touch proofs use.
- **D-6 sound.** The certificate covers `totS + F0` for every `F0 <= upper end of the code's interval`; the exact
  product already lies inside that interval (`ival.cc` widens by one ulp), so the factor `1 - 1e-12` is insurance,
  not a need. Cost: the energy obligation must give forcing `<= F0_lean`; `s` drops by 1.3e-33 against
  `s = 1.039e-21`, `S' = 1.055e-28` (`flux2_cert.json`). Use the Lean `F0` when `s` is defined in the flux package.
- **D-7 confirmed, with two notes.** The field list is complete for the proofs above (`s_pos`, `phi_nonneg` are not
  used). Non-circular: `EIBox` is contained in `B1cBox`, `BeBox` in `MemB2`, flux needs BF + B2' + B1(c)
  (`bootstrap_v44.tex` Open Step 2), none needs B1(a,b). Notes:
  (i) `alpha_ode` needs `D.lamt <= -lamtAbs`. The Lean objects use `D.lamt` (`GraphOpStatement.lean:99`); the fact is
  "residual lamt = -0.2561532224577463 <= -0.2561532" (`fix5/e2_audit/E2_AUDIT.md` section 6). State it as a field of
  the obligation; the tag on `constants.py:14` is a typed literal, not a certificate.
  (ii) `init_L`, `init_al` come from (H1), not from the members: the theorem that discharges `TrajObligation` needs
  the hand-off hypotheses (`sqrt Lambda <= 2.29e-8`, `|alpha| <= 1.1739e-4`: fits both tables).

## 3. `decide +kernel`

Allowed: it is kernel evaluation of `Decidable.decide`, no `Lean.ofReduceBool`; the axiom guards show the standard
three. Transfer to real numbers is sound [hand, term by term]: `expLoQ <= exp <= expUpQ` are proved for `|x| <= 1`,
`0 < n` (both checked in the table); `exp` on a step lies between 1 and `e^x`; `sqrt hi <= sqhi`,
`sqLF <= sqrt LF`, `sqrt N <= sqN` enter with nonnegative coefficients; (C5) uses `sqrt(1+e) <= 1+e`.
One point for the prover: `stepCheck` does not contain `0 < L0`. It follows by induction (`Ly1 >= 0`, `lo > 0`,
`lo <= L0*min(1, eLo)`, junction), so the transfer lemma is provable for every table; adding `decide (0 < s.L0)`
would shorten it.

## 4. Literals [exact, `recheck.out`]

Parsed from `Table.lean` (not from the generator's JSON): `tableCheck` re-implemented from `Defs.lean`:
A15 156 checks, A125 143 checks, 0 fail. All 4 x (10 + 9) cell literals, both anchors, 9 alpha-equation constants:
safe side, relative distance < 2e-16; each march cell matches a `floors=True` oracle row with `U == rate_U`
(slack path unused); anchors are the `floors=False` rows 19 / 17. `unc.qbl_sup()` rerun: 102637.09877316578.

| check | A15 | A125 | report |
|---|---|---|---|
| alpha barrier `max(a0,c) < aup` | x1.006961 (cell 5) | x1.026946 (cell 7) | x1.0070 / x1.0269 |
| (C2) | x1.0010098 | x1.0009705 | x1.00101 / x1.00097 |
| (C4) | x1.0099770 | x1.0099690 | x1.00998 / x1.00997 |
| (C3) | x1547.54 | x2236.27 | same |
| (C5) | x1554.43 | x1512.13 | same |
| anchor `lo <= N` | x1.0000227 | x1.0000306 | same |
| F-1: Lean alpha at march end / a* - 1 | +1.573e-6 | +1.603e-6 | 1.6e-6 |

## 5. Findings of the report

| | real? | blocking? |
|---|---|---|
| F-1 | Yes. Verifier: `a_star == steps[-1].alpha_next` (zero room). | The resolution chosen is the problem: R-1. |
| F-2 | Yes (sha c4ba1739 in v3.1, v4b, v4c). Also the lemma's `beta` lacks `QBL*Lambda` and `STRIP`. | No. Text round. |
| F-3 | Yes. Better: prove `(A + sqrt(A(B + c1 A)) + B)^2 <= q (A^2 + eps B^2)` in Lean, or pin. | No. |
| F-4 | Yes: `r2_strip_ibp.json` has 0 hits in manifest_v38. Same for `runs/P/tail_cert_log.txt` (the only record of `JointScaling`; no args block). | No. Records. |
| F-5, F-6 | Yes. Wording. | No. |
| F-7 | Yes; see D-7 (i). | No. |

## 6. Items

**R-1 (do first; changes `Step`, `stepCheck`, `march_step_statement`, `Table.lean`). Remove the extension step.**
With it the Lean tail starts 1/20 later with `N = L*(1 + 2.27e-5)`; in the tail the Lean barrier is above the
verifier's by 1.57e-4 (Lambda) and 6.7e-5 (alpha) [exact inputs, float ratio]. Consumers of the tail barrier do not
have that room:
- `SA/Consts.lean:128-140` `J0..J4` are the verifier's `unc` constants rounded up to 5 digits; reserves
  1.35e-5, 7.2e-6, 3.5e-6, 1.2e-5 [exact]. `SA/Hyp.lean:143` is the H-J-W bound with these numbers.
- Re-derived on the Lean barrier, `X_const` rises by >= 8.5e-6 relative (only `N/2` against `L*/2`) and by 6.9e-5 if
  the extra slab is bounded at the cell level 5e-5 [est; `Phi` from `unc.Phi`, the `r1^+` part not included].
  So `J1`, `J2` fail even in the best case [est]. `kappa_J` gains `F0*0.05/X_const = 1.75e-8` against its pad 1e-9.
Fix, checked for both tables [exact, `noext_variant.out`]: take the alpha fixed point at the barrier value
(`au` with `max(a0,c) <= au <= aup`, `betaQ au sqhi hi < bb`; the verifier does the same, `closure.py:119-124`),
`rp` = the verifier's double `rr` (`closure.py:132`), Taylor order `nexp >= 10`, `N` = anchor `lo`. Then every Lean
step-end value is `<=` the verifier's `alpha_next` / `sqrtL_next^2`, the march ends 1.16e-12 below `a*`, the tail
starts at the verifier's `tau_t`, `N/L* - 1 = -2.6e-16`, `kappa` within 1e-16; all other margins unchanged. `nexp = 8`
fails by 1e-11. If the extension is kept instead, the `J` consumers must be checked first.

**R-2 (with the proofs).** `JointScaling` should become a theorem about the concrete `totS` at WP-28 (structural,
no number), not a hypothesis of the final theorem; until then pin `tail_cert_log.txt`.

**R-3 (with the proofs).** Add the `D.lamt <= -lamtAbs` link (D-7 (i)); hand-off source for `init_*` (D-7 (ii)).

**R-4 (records / text round).** F-2 (add the tail lemma actually used), F-3, F-4, F-5, F-6. Line references to
`closure.py` in `Defs.lean`, `Statement.lean` and in `flux2_lemma_v44.tex` are 2 lines low for the v4c file
(cell call :131, pad :132, anchor box :164, anchor call :167, whole-tail condition :187, V1 point cell :224).

**R-5 (optional).** `decide (0 < s.L0)` in `stepCheck`; drop the unused `s_pos`, `phi_nonneg` or keep as is.

Not checked: the B&B claim itself (kind `b` hypothesis), the Lean compile, `gen_lean.py` line by line (the output
`Table.lean` was checked instead), the discharge of `TrajObligation` (WP-19/20/21/24/28).
