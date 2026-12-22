# R_SDDEF: adversarial review of the SDDef unit (Dec 21, 2026)

Reviewer: Opus, read-only. Scope: `lean/CWFlow/Hairclip/SDDef/*.lean` (9 files, 1130 lines; hashes = `SDDEF/SOURCES_SHA256.txt`, re-checked) and the records in `TAKEOVER/SDDEF/`. Verifier sources were read under `/home/claude/s1spec` and not modified.

Scratch files, all in this directory:
- `indep_check.py` and `indep_check.out`: my own re-derivation. It does not reuse `check_sddef.py`.
- `variant_check.py`: compares the two variants of c4fun.
- `time.err`: peak RSS 85 MB.

## Verdict: **SOUND WITH FIXES**

The Lean unit is sound. `psi3C` and `h2C` are exactly the functions `PSI` and `H2` of `c4fun.py` on x ≥ 0, extended to x < 0 by even reflection. The proved fields match the three structures with no weakening.

The fixes are about what the unit may be *claimed* to do (F-1), the plug-in choice (F-2), and records.

F-1 is the main finding. It is a gap that already existed and is not caused by SDDef, but SDDef now makes it concrete:
- a sizeable part of the certificates that Cert1–3 consume was computed on the **C³** functions ψ̂₃ and ĥ₂ (`psi3fun`/`h2fun`, degree-7 Hermite corrections);
- they were not computed on the C⁴ functions that SDDef defines;
- the only link between the two is a hand "carry-over" sentence.

## 1. Fidelity of psi3C/h2C to the verifier objects (task item 1)

I re-derived the object independently, in `indep_check.py`.

**How the check works:**
- It parses `Data.lean`, `Basis.lean`, and `U1.slowBreaksPos`.
- It converts Chebyshev to monomials exactly, with its own recurrence in Fractions (no sympy).
- It checks the Hermite basis against its *defining* jet conditions: 100 Fraction checks, plus equality with c4fun `HB`.
- It forms `Hl` and `Hr` exactly as `Spline.lean:31-38` defines them. `Hr` uses extension derivatives from `mpmath.diff` at 90 digits on the closed form of `extF`.
- It compares jets 0..4 with the arb enclosures of `c4fun.PSI/H2.piece_jets` at 300 bits.

**Results:**
- **1600/1600** jets lie inside the verifier's enclosures. These are taken at both endpoints and 6 random rational points of each of the 20 pieces, for both functions.
- **90/90** far-field jets match `c4fun.ext_jets` at x = 28 … 100.
- The interface jump on the Lean side is ≤ 3e-89, which is numerical-derivative noise.
- u′(0) = u‴(0) = 0 exactly.
- **0 FAILS.**

**What I confirmed by reading the code:**
- **Pieces:** coefficients are `arb(float(c))`, so they are exact doubles. The endpoints are exact.
- **Variable:** y = 1 − 2(x−a)/(b−a). Clenshaw `clen` is the standard recurrence and equals Σ c_k T_k(y).
- **Corrections:**
  - `Hl[0] = (0, −P₀′(0), 0, −P₀‴(0), 0)`;
  - `Hl[e+1]` = raw jets of piece e minus raw jets of piece e+1;
  - `Hr` is nonzero only on the last piece, against `ext_jets` at `XC = 28.0`;
  - L = b − a;
  - the correction is Σ_d Hl_d L^d φL_d(h) + Hr_d L^d φR_d(h).
  - This is `Herm.lean:118` and `Spline.lean:31-40`, term by term.
- **Far extension:**
  - STIP = −2.249077651121112, C1 and C2 are JSON doubles, `A = 1 − 4·LAM`;
  - `LAM = arb(LAMT)` for psi3 (`psi3fun.py:16`) and `2·arb(LAMT)` for h2 (`h2fun.py:18`);
  - so `Def.lean:106,130` match. All module constants are exact balls (radius 0) equal to the Lean literals.
  - For x ≥ 28 the base s = x + STIP > 0, so `Real.rpow` agrees with the arb power.
- **LAMT:** `slowLAMT` = −576805778605229·2⁻⁵¹ is the `gen_hs3.LAMT` double.
  - The JSON fields `lam` (psi3), `lam2` and `A2` (h2) are not read by `psi3fun`, `h2fun` or `c4fun`.
  - For the record, `lam2` and `A2` agree with 2·LAMT and 1 − 8·LAMT anyway.
  - The only readers of a JSON `lam` are `forcing_float.py` and `psi3glob.py`. Both are float scripts on the older `psi3md_14.json`, not certificates.
- **Even reflection:** the verifier defines the functions only for x ≥ 0. The texts and `U1/Defs.lean` (slowPieces docstring) state "even reflections", so `|x|` in `Def.lean:109,133` is the intended object.
- **Variants:** the `planB`/`c4switch` copies of c4fun (sha f483ff1c…) add a fast evaluation through `arb_poly`. They are used by `c2_t3d`, `c3_modx` and `int_s*`. I compared them with v3 c4fun (2b9ded5d…): 800 jets overlap, 0 mismatches. They define the same object.

## 2. Structure fields and constructors (task item 2)

| structure | field | proved by |
|---|---|---|
| `Step3.SlowData` (`DefsEnergy.lean:71`) | `psi3_contDiff`, `h2_contDiff` (C⁴ on ℝ) | `psi3C_contDiff`, `h2C_contDiff` |
| | `psi3_even`, `h2_even` | `psi3C_even`, `h2C_even` |
| `U1.SlowData5` (`U1/Defs.lean:44`) | `psi3_piece`, `h2_piece` | `psi3C_piece`, `h2C_piece` |
| `U1P.SlowData6` (`U1P/Misc.lean:27`) | `f3_cont` | argument (`slowData6C`), or `F3Def.f3_cont_of_tipEncl` (`slowData6F`) |

- The field types are the structures' own, with no restatement. For `psi3_piece`/`h2_piece` the witnesses are `Q e` on `univ` for the bounded pieces and `E` on `Ioi 27` for `Ici 28`.
- Constructors: `slowDataC`/`5C`/`6C` (`Def.lean:151-170`) and `slowData6F` (`Plug.lean`).
- I recompiled `Def.lean`, `Spline.lean` and `Plug.lean` independently with `lq_hc.sh`, one at a time: rc = 0, and the axiom guards passed.

## 3. The "C⁴ joins for any coefficients" finding (task item 3): sound

**The argument:**
- `corr_jet_left`/`corr_jet_right` give jets Hl_k at a and Hr_k at a + L, for k ≤ 4 and any Hl, Hr. This needs only the 100 basis identities and L ≠ 0.
- Then Q_e(b_{e+1}) = P_e + Hr_e = P_e for e < N−1, and Q_{e+1}(b_{e+1}) = P_{e+1} + (P_e − P_{e+1}) = P_e.
- At the last piece, P + (E − P) = E.
- Hl_0 cancels the odd jets at 0. Together with `contDiff_glue` and `F3Def.contDiffOn_ext`, this gives an even C⁴ function.

**Why it applies to the verifier's object:** this is a property of the construction, which defines Hl and Hr as the exact jet mismatches. The verifier's arb balls *enclose* those exact reals, and §1 confirms this numerically. So no jet numerics are needed for regularity.

**Caveat:** C⁴ regularity says nothing about *how close* psi3C is to an eigenfunction. That stays the certificates' job; see F-1.

## 4. Fixing `lamt := slowLAMT` (task item 4): safe, and the only satisfiable choice

- `Cert2_LinearCoercivityL.hSpec : E02S.NumSpectral S D.toSlowData E02S.e02C` (`Main/StatementL.lean:67`). This contains the conjunct `lamt : D.lamt = -C.LAMTabs` (`E02S/Spectral.lean:66`).
- `e02C.LAMTabs = 576805778605229·2⁻⁵¹` (`E02S/Const.lean:789`, `LamtLink.lean:18`), so −LAMTabs = `slowLAMT` exactly.
- The cell link `D.lamt ≤ −lamtAbs` holds at this value (`Cells.lamtRes = −LAMTabs`, `LamtLink.lean:21`).
- The other uses of `D.lamt` treat it as a free real in definitions and identities: `GraphOpAlgebra:87-96`, `GraphOpDefs:198`, `K5Join*`, `K5JoinV2`. No consumer wants a different value.
- `ShrinkerSanity.lean:84` (`lamt := 0`) is a sanity instance, not a consumer.

So with `D := slowData6F S lamt …` and lamt left free, any satisfying instance has lamt = slowLAMT. Free lamt is equivalent but carries a dead parameter.

## 5. Forbidden tokens / guards (task item 5)

- None of sorry, admit, axiom, native_decide, implemented_by, maxHeartbeats, maxRecDepth, set_option, unsafe or opaque occurs in `SDDef/`.
- All `#guard_msgs` axiom guards read `[propext, Classical.choice, Quot.sound]`: 2 in Glue, 3 in Herm, 2 in Pieces, 5 in Spline, 5 in Def, 1 in Plug.
- I compiled Def, Spline and Plug myself with rc = 0. The remaining logs (`SDDEF/logs/`) show rc = 0.

## Findings

**F-1 (major, trust and records, not a Lean soundness defect): the certificate objects are mixed C³/C⁴.**

REPORT §1 and §6 say psi3C/h2C are the objects the step-3 certificates are about, and that the SlowData fields can be listed as "proved in Lean". The second claim is true. The first is true only for part of the certificate tree.

*Producers working on c4fun `PSI`/`H2` (C⁴):*
- `v4cert/c2_t3d`, `c3_modx`, `agent_int/v3/int_*`, `c4switch` (S2 residuals, S3 forcing);
- `agent_mod/ibp/ibp_boxes` (NlPair), `n1_chart`, `chart_addendum`.

*Producers working on `h2res.jets`/`jets_any` or `psi3fun.Hcorr`, i.e. the **C³** ψ̂₃, ĥ₂ (`h2res.py:13-14,158,170`):*

| producer | where it feeds | tagged literals |
|---|---|---|
| `cubic_E0fine.py` | E02S `CFr_abc` | 140 |
| `alin_E0_spec.py` | `ALIN_*` via `e0_lemma_consts` | |
| `v4bcert/e0_strip_drift.py` | drift sups on [0, x_χ₁], C³ jets at `:129-148` | |
| `psi3ip.py` | ModM `r0..g33L` | 6 |
| `mod_gram.py` | `gram8_g1s4.json` | 6 |
| `bloop_pair.py` | `pair_f3`/`bloop` | 14 |
| `agent_mod/lemma/lem_integrals.py` | | 43 |

*Producers not affected:*
- Producers that touch only x ≥ 28 are identical for both versions, because the extension is the same: `strip_cubic_v4c`, and the strip part of `e0_lemma_consts`.
- `garding_cert` is profile-only and uses no ψ̂₃ jets.

*How large the difference is (estimated, sampled by me at 39 points per piece):* c4fun − psi3fun/h2fun, jets 0..4:

| function | jet 0 | jet 1 | jet 2 | jet 3 | jet 4 |
|---|---|---|---|---|---|
| ψ | 2.9e-9 | 4.6e-9 | 2.2e-8 | 1.1e-7 | 1.0e-6 |
| h2 | 1.6e-8 | 2.2e-8 | 1.0e-7 | 5.1e-7 | 3.8e-6 |

The certified c4switch sups are 3.9e-6 and 1.5e-5.

*How the two are linked today:* only by `step3nl_v4/CERT_PLAN.md:335-339` (Nov 9): "Inner products / Gram / Lyapunov constants: carry over with the S1 error terms (relative changes ≤ ~1e-6)". That is a hand claim: no stage checks it per field.

*Why it matters now:*
- Before SDDef, the same Cert premises were asserted for an abstract `D` whose docstring already said "C⁴ versions". So the gap is not new.
- With `D := slowData6F`, those Cert fields become literal claims about psi3C/h2C, backed by computations on a different function.
- The effect is almost surely absorbed: shifts in u₀ of about |α|·1e-8 against B&B box widths. But several literals are only 1 ulp outward of arb enclosures, so "almost surely" is not "certified".

*Fix:*
- (a) Preferred: a small transfer stage. Rerun each listed producer with `h2res.jets`/`jets_any` swapped for c4fun `PSI`/`H2` jets (`u_box`/`jets_any`), and assert each new value is ≤ (or inside) the existing Lean literal. Pin the results in the next manifest. This needs Micah's OK, since it is new compute.
- (b) Or a certified perturbation transfer per field, from the c4switch S1 sup bounds.
- Until then, label these premises in the trust table as "certified for ψ̂₃/ĥ₂ (C³); transferred to the C⁴ versions by hand (CERT_PLAN Nov 9)". Qualify REPORT §1/§6 the same way.

**F-2 (plug-in): fix `lamt := SDDef.slowLAMT`.** See §4. Also add the one-line lemma `slowLAMT = -E02S.e02C.LAMTabs` (norm_num). A later cleanup can then drop the `NumSpectral.lamt` conjunct from Cert2 for the concrete data.

**F-3 (info): `psi3C 0 = 1.0000000000000018`, not 1.** c4fun does not normalise the function. A grep finds no Lean consumer that assumes `psi3 0 = 1` or anything about `h2 0`.

**F-4 (info): the even reflection is a Lean and text convention.** The verifier never evaluates x < 0. This is consistent with `U1.slowPieces` and the texts; no action needed.

**F-5 (records):**
- (a) R-3 pins must also cover the `planB`/`c4switch` c4fun variant f483ff1c, and `h2res.py`/`hstail` if the F-1 stage is run.
- (b) `check_sddef.py` and my `indep_check.py` agree; pin one of them, plus `check_sddef.out`.
- (c) REPORT §2's wording "not doubtful" is right about regularity. It should not be read as covering the certificate-object question in F-1.

**F-6 (cosmetic):** the proposed `hairclip_blowupC` duplicates `hTE` and `hdef`, which Cert1L already carries. This is harmless; dropping them from Cert1L later is fine.

## Recommendation on the plug-in

Add `CWFlow/HairclipMainC.lean` as REPORT §6 proposes:
- use `D := SDDef.slowData6F S SDDef.slowLAMT f3 hTE hdef`, with lamt fixed and not free (F-2);
- keep the conclusion token-identical to `hairclip_blowupL`.

This is sound as Lean, and it removes the SlowData construction fields from the trust list. In the paper and trust table, pair it with the F-1 label, or better, run the F-1 transfer stage first. Otherwise the plug-in quietly asserts that the C³-computed certificates hold for the C⁴ functions.
