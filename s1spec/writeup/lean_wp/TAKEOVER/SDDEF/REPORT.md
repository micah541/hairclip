# SDDEF report: the SlowData construction fields are now Lean proofs

Dec 21, 2026. Repo HEAD 5a4fc78. All files are new and untracked. No tracked file was edited. Nothing was committed.

## 1. Result
ψ̂₃ and ĥ₂ of `step3nl_v4c/agent_int/v3/c4fun.py` (`PSI`, `H2`) are now concrete Lean definitions, `SDDef.psi3C` and `SDDef.h2C`. The following fields are **proved**:

| structure | field | Lean |
|---|---|---|
| `Step3.SlowData` | `psi3_contDiff`, `h2_contDiff` (C⁴ on ℝ) | `psi3C_contDiff`, `h2C_contDiff` |
| | `psi3_even`, `h2_even` | `psi3C_even`, `h2C_even` |
| `U1.SlowData5` | `psi3_piece`, `h2_piece` (C^∞ on an open neighbourhood of each piece of `slowPieces`, including `[28, ∞)`) | `psi3C_piece`, `h2C_piece` |
| `U1P.SlowData6` | `f3_cont` | from F3Def (`slowData6F`), or as an argument (`slowData6C`) |

Constructors:
- `slowDataC lamt f3`, `slowData5C lamt f3`, `slowData6C lamt f3 hf3`;
- `slowData6F S lamt f3 hTE hdef`, where `hdef : IsF3Def S f3` and `f3_cont` comes from `F3Def.f3_cont_of_tipEncl`.

**Remaining premises: none for ψ̂₃ and ĥ₂.** Unlike IsF3Def, nothing existential remains: the far-field extension is a closed form and does not depend on the S1 profile.

`lamt` and `f3` stay constructor parameters:
- the certificates pin `lamt`;
- `f3` belongs to F3Def, and its only premise is still `IsF3Def`.

All axiom guards show `[propext, Classical.choice, Quot.sound]`. No sorry, axiom, native_decide or heartbeat options are used.

## 2. Why no numerics were needed (finding)
SCOPE_CERTA §2 called this "doubtful (float coefficients)". It is not doubtful.
- c4fun's Hermite corrections are *defined* from the exact jet mismatches. The verifier holds them as arb balls, but those balls enclose exact real numbers fixed by the construction.
- Lean defines `Hl`/`Hr` by `iteratedDeriv` of the raw pieces and of the extension.
- C⁴ matching at all 21 points, and u′(0) = u‴(0) = 0, then follow for **any** coefficients from the Hermite basis identities: 100 rational facts, checked by norm_num.
- So the coefficient doubles enter only the definitions, and the regularity proof is generic.

## 3. Files (`lean/CWFlow/Hairclip/SDDef/`, 1130 lines; generated files marked *)

| file | lines | content |
|---|---|---|
| Basis* | 85 | degree-9 Hermite basis `phiL`, `phiR` (sympy, the same code as c4fun) |
| BasisFacts* | 174 | 50 jet sums at h = 1, one norm_num lemma each, plus `ff` |
| Data* | 98 | 2 × 20 × 15 Chebyshev coefficients, STIP/XC/C1/C2 for each function, LAMT, all as exact doubles m/2^k |
| Herm | 171 | `polyA` derivative formula; `corr`; `corr_jet_left`/`corr_jet_right` (k ≤ 4) |
| Glue | 102 | `contDiff_glue`: C^n of an if-glue with matching n-jets (pure Mathlib) |
| Spline | 193 | generic `C4` construction: `Hl`, `Hr`, `Q`, `spl`; `spl_contDiff`, `spl_eq_Q`, `spl_eq_E`, `spl_d1`, `spl_d3` |
| Pieces | 83 | `chebT`, `chebPiece` (y = 1 + (−2/(b−a))(x−a)), `AJ`, `extF`; `contDiffOn_extF` on (−STIP, ∞) |
| Def | 192 | `psi3C`, `h2C`, field theorems, `slowDataC`/`5C`/`6C` |
| Plug | 32 | `slowData6F` (imports F3Def.Plug) |

Each file compiles rc=0 with no warnings through lq_hc.sh, in dependency order. The logs are in `logs/`.
Generator: `tools/gen_sddef.py`. It asserts the breakpoints and piece endpoints against the JSON, and the generated files record the sha256 of each source in their headers. Hashes of the Lean files and tools are in `SOURCES_SHA256.txt`.

## 4. Fidelity check (`tools/check_sddef.py`, output in `check_sddef.out`: FAILS 0)
**Literals:**
- All 600 coefficients, the 8 constants and LAMT equal `Fraction(float(json))` exactly.
- The module arb constants contain them; for h2 this includes LAM = 2·LAMT.
- The 100 basis coefficients equal c4fun `HB` exactly.

**Object:** the check evaluates the Lean *definitions* independently:
- raw pieces as exact rational sympy polynomials;
- `Hl` exactly;
- `Hr` from mpmath extension derivatives at 130 digits.

Jets 0..4 at 5 points per piece (both ends included) and at 6 far-field points lie inside c4fun's arb enclosures (`piece_jets`, `ext_jets`). The maximum |Lean − mid| is 2.8e-56 for psi3 and 4.3e-55 for h2, inside radii of about 1e-56 to 1e-54. Interface mismatch is below 1e-118. u′(0) = u‴(0) = 0.

## 5. Records remarks
- **R-1.** The JSON fields `lam` (psi3md2_14.json, −0.25615322086922165) and `lam2`/`A2` (h2md_14.json) are unused by the verifier code, which uses `gen_hs3.LAMT`. The Lean definition follows the code.
- **R-2.** The verifier's Chebyshev derivatives use `cheb_der_arb` in arb. Those are enclosures of the exact derivatives, so they agree with Lean's `iteratedDeriv` of the exact polynomial. The check above confirms this.
- **R-3.** Not pinned. A future pin stage should pin `tools/*.py`, `check_sddef.out`, and the 5 sources listed in the generated headers (the JSON files and the c4fun, psi3fun, h2fun and gen_hs3 scripts).

## 6. Proposed plug-in (not applied)
Add a new file, e.g. `CWFlow/HairclipMainC.lean`; do not edit the existing ones:
```lean
import CWFlow.HairclipMainL
import CWFlow.Hairclip.SDDef.Plug
namespace CWFlow.Hairclip
/-- `hairclip_blowupL` at the concrete slow data: ψ̂₃, ĥ₂ are the c4fun functions (no SlowData field premise);
`f₃` is the F3Def construction, so `f3_cont` comes from `TipEncl` + `IsF3Def`. -/
theorem hairclip_blowupC (S : Shrinker) (lamt : ℝ) (f3 : ℝ → ℝ)
    (hTE : Step3.SA.D1.TR.TipEncl S) (hdef : F3Def.IsF3Def S f3)
    (hC1 : Main.Cert1_ShrinkerS1L S (SDDef.slowData6F S lamt f3 hTE hdef))
    (hC2 : Main.Cert2_LinearCoercivityL S (SDDef.slowData6F S lamt f3 hTE hdef))
    (hC3 : Main.Cert3_PointwiseTablesL S (SDDef.slowData6F S lamt f3 hTE hdef))
    (hC4 : Cert4_Step4Handoff S (SDDef.slowData6F S lamt f3 hTE hdef)) :
    <conclusion of hairclip_blowupL, token-identical> :=
  hairclip_blowupL S _ hC1 hC2 hC3 hC4
```
- `hTE` and `hdef` duplicate the Cert1L fields `hTE`/`hF3def`. A later cleanup could drop them from Cert1L.
- Optionally, `lamt` can be fixed to the double `SDDef.slowLAMT` if the certificates take it to be that value.
  - The R_WP20S2 F-3 note says `D.lamt` must be the certified double −0.2561532224577463, and that is `slowLAMT`.
  - Check every consumer before fixing it.

Paper/trust table: the SlowData construction fields can now be listed as **proved in Lean** (SDDef), not [A].
