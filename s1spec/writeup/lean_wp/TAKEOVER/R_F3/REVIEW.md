# R_F3: adversarial review of F3DEF (concrete f3, IsF3Def) and the Cert1L plug-in (CERTL3)

Dec 17, 2026. This was a read-only review. Nothing was compiled, and no repo file other than this one was written.
Repo HEAD is 1089a00. The units are untracked.

Source hashes match the records:
- EvenExt 8e2f2aa3, Bump e3b746ab, Def bc6b60fd, Plug 89b5e963 (as in F3DEF/REPORT.md);
- StatementL e82c2b2f, HairclipMainL 696e7786 (as in CERTL3/hashes.txt).

Every olean is newer than its source, in dependency order: EvenExt, then Bump, Def, Plug, StatementL, HairclipMainL.
The per-file logs show rc=0 with no messages, so all `#guard_msgs` axiom guards passed.

**Verdict: SOUND WITH FIXES.** The fixes are wording and records only. Nothing is false, vacuous or weakened.

## 1. Fidelity: is the concrete f3 the certified object?
Compared against `step3nl_v4c/agent_mod/lemma/lyap_copy.py:64-99, 133-189, 201-203`, `step3/gen_hs3.py:17-26`, `agent_mod/ibp/ibp_boxes.py` (header) and `step3_proof_v32.tex:124`.

| item | verifier | Lean | ok |
|---|---|---|---|
| x | `Xv = sig - st` (MB), `cc(T0 - t)` (MC) | `x = σ - σ_tip`; `S.chi x = chi32(x + σ_tip)` | yes |
| χ | `dSm[j](t/3)·(-1/3)^j`, `t = 32 - σ`, so S7((32-σ)/3); χ = 1 in MC (σ ≤ 8) | `chi32 σ = smooth7((32-σ)/3)` (DefsCutoff:136) | yes |
| bumps | `η1 = LB s ζ`, `η3 = LB³s³ζ/6`, `ζ = (1-s²)⁴`, `s = X/(cc·LB)`, LB = 4.0; used only where X ≤ cc·LB | `bump q L x = q(x/L)·(max 0 (1-(x/L)²))⁴`, `q = 4u` and `q = (32/3)u³`, `L = 4c` (Bump:83,170,173) | yes |
| T0 | `8.0 - ST_MID`, a double | `2884857583980813/2^48` (Def:39) | yes; I re-checked: ST_MID = -2.249073, `Fraction(T0)` equals the Lean rational |
| c | `(8 - st)/T0` | `(8 - σ_tip)/T0` | yes |
| a, b | `a = cc·ws1`, `b = cc³(ws3+ws1) + cc·ws1·24/LB²` | `aOf`, `bOf` (Def:48,51) | yes |
| domain | MB σ ∈ [8, 32], MC σ ∈ [σ_tip, 8], so X ∈ [0, 32 - st] | f3 = 0 for x > xChi1 = 32 - σ_tip (`f3Half_of_gt`) | yes |
| parity | the text uses even v and even f_j | `f3Of = f3Half ∘ |·|` | yes |

On a and b:
- `ws[j] = e^φ w^(j)`, and `Fd[n] = Σ C(n,j) ws[j] bell_{n-j}` equals F^(n) exactly.
- I reran `jet_check.py`: it prints `0 0`, so `ws1 = F'(0)` and `ws3 + ws1 = F'''(0)`.
- The bump jets are 1/c, -3/(2c³), 0 and 1/c³. These are the values Lean proves in `eta*_d1`/`eta*_d3`.
- So Lean's exact a and b equal the verifier's a and b, which the verifier encloses in balls (|a| ≤ 9.1e-8, |b| ≤ 2.6e-7).

The tip box [-2.25, -2.249] contains STIP = [-2.2491 ± 8.1e-5].

## 2. IsF3Def (Def:63-66)
- **Honest and satisfiable.** It is not vacuous: F = 0 satisfies it, and it is consistent with `SlowData6.f3_cont`.
- **Satisfied by the real instance**, provided the CAPD F is C⁴ on an open neighbourhood of [0, 32 - σ_tip]:
  - F solves a 4th-order linear ODE whose coefficients (shrinker data and the weight jets in X) are smooth past σ = 32 and through the tip;
  - only F restricted to [0, xChi1] enters `f3Of`.
- **Minimal.** I see no weaker premise that still gives F3Reg. I agree with REPORT §4 on route F-b.
- **Not an identification.** F is existential and unconstrained in Lean.
  - D.f3 is tied to the certified function only because the certificate premises (NumNl0, NumMod, NumModFF, NumSpectral, E02Num, ...) are statements about D.f3 itself.
  - That is how it should be: SlowData.f3 is a free field, and the certificates are its only numeric content.
  - The theorem's soundness for the real f3 is a meta-level claim: the real D satisfies every premise. IsF3Def does not weaken that claim.
  - No consumer refers to a separate "F" or "a, b" object (grep: no chiF/A_MAG fields in Lean), so no certificate is about a different function.

## 3. f3Reg_of_def and the Bf fix
- `f3Reg_f3Of` (Def:280) builds all four F3Reg fields unchanged:
  - `even` holds on all of ℝ, which is stronger than the field's (-1, 1);
  - `c3` holds everywhere;
  - `c4` holds off BfOf (χ is C³ at xChi0/xChi1, the bumps are C³ at ±L, and 0 is included);
  - `c4b` holds on [0, 60].
- `Bf` occurs only in `Cert1_ShrinkerS1` (Statement:32,54), in `Certs`/`ModHairNum2` built inside `certs_of_123`, and in the implicit `{Bf}` of `hairclip_blowup`. Cert2-4 and the conclusion do not mention it.
- `hairclip_blowup` is ∀ Bf, so instantiating it at `BfOf S` preserves meaning.

## 4. Statement diff (checked against CERTL3/pre/)
- `Cert1_ShrinkerS1L` has the same 10 fields as `Cert1_ShrinkerS1`, with `hF3R` replaced by `hF3def`.
- `toCert1` copies the fields and sets `hF3R := f3Reg_of_tipEncl hTE hF3def`.
- The conclusion of `hairclip_blowupL` is token-identical to `hairclip_blowup`'s; the proof is `hairclip_blowup S D hC1.toCert1 hC2.toCert2 hC3.toCert3 hC4`.
- **Hypotheses of `hairclip_blowupL`:**
  - **Cert1L:** hTE (TipEncl), hN (Num.TipS), hA (ArmEndS), hR (ArmRampS), hCore (ArmCoreS), hGC (GS2Cells), hGP (GS2Sups), hCN (ChartNum), hDP (DProfFacts), hDPC (DProfFactsC at -σ_tip), hF3def (IsF3Def S D.f3).
  - **Cert2L:** hSpec (NumSpectral), hMod (NumMod), hE0M (NumModE0), hNl0 (NumNl0), hHJW (HJWN.HJWCertN).
  - **Cert3L:** hNE (NumEIW), hNET (NumEIT), hE02 (E02Num), hFF (NumModFF), hSP (ShellProfNum), hSW (FluxShellNum), hND1 (NumD1), hND2 (NumD1L2), hNumU (NumUCanonOL), hCells (CellsCert totS A15).
  - **Cert4:** signs (ClosureSigns) and handoff (Step4HandOff for every closure root b2 and maximal flow).
  - The instance also carries `SlowData6.f3_cont` implicitly.

## 5. Hygiene
The six files contain no sorry, admit, axiom, native_decide, implemented_by, maxHeartbeats, opaque, unsafe or CRLF line endings. The only `set_option` is `linter.unusedSectionVars` (Def:72). The 8 guards are all std.

## Findings
- **W-1 (wording).** HairclipMainL.lean:18-19 says IsF3Def means D.f3 "is the explicit definitional ... extension of f3". It actually means D.f3 = f3Of S F for *some* F that is C⁴ near [0, 32-σ_tip]. Say that F is identified with the CAPD solution only through the certificate premises.
- **W-2 (wording).** In the IsF3Def docstring (Def:63-64), the parenthetical "(the CAPD adjoint solution ...)" describes the intended witness. Add: "F is not constrained further in Lean".
- **N-1 (text/ledger).** Record the hand step behind satisfiability: the CAPD F extends as a C⁴ ODE solution to a neighbourhood of [0, 32 - σ_tip]. The paper sentence should say "C⁴ near the closed interval".
- **N-2 (optional).** `SlowData6.f3_cont` is now derivable (`f3_cont_of_tipEncl`) but is still a structure field. Dropping it would change Main/.
- **N-3 (records).** Still owed: an aggregator plus `lake build` of F3Def/StatementL/HairclipMainL, and a commit. The F3DEF records have no compile log files; the rc=0 claims are in LOG.md only.
