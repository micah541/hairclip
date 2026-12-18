# F3DEF report: route F-a done. F3Reg now follows from a concrete definition of f3

Dec 17, 2026. Repo HEAD is 1089a00. The four new files are untracked, and no tracked file was edited.

## 1. Files (lean/CWFlow/Hairclip/F3Def/, 764 lines, each per-file compile rc=0)
| file | sha256 | content |
|---|---|---|
| EvenExt.lean | 8e2f2aa3… | pure Mathlib: even/odd extension `ext p g`; `hasDerivAt_ext`; `contDiffOn_ext` (C^n on (-r,r) if the wrong-parity jets of g vanish at 0) |
| Bump.lean | e3b746ab… | pure Mathlib: `(max 0 t)^4 ∈ C³`; `bump q L`; `eta1 = bump (4·)`, `eta3 = bump (32/3·³)`; C³ on all of ℝ, C^n off ±L, jets bounded off ±L; exact jets at 0 (η1′=4/L, η1‴=−96/L³, η3′=0, η3‴=64/L³) |
| Def.lean | bc6b60fd… | `T0`, `cF`, `LF`, `aOf`, `bOf`, `f3Half`, `f3Of`, `BfOf`, `IsF3Def`; `f3Half_d1`/`f3Half_d3` (exact cancellation); `f3Reg_f3Of`, **`f3Reg_of_def`**, `f3Reg_of_def'` (SigmaTipBox), **`f3_cont_of_def`** |
| Plug.lean | 89b5e963… | **`f3Reg_of_tipEncl`** (the Cert1 field type, built from `hTE : TipEncl S` + `IsF3Def S D.f3`); `f3_cont_of_tipEncl`; 6 `#guard_msgs` axiom guards, all = [propext, Classical.choice, Quot.sound] |

There is no sorry, admit, axiom, native_decide, implemented_by or maxHeartbeats.

## 2. What it gives (plug-in for later; Main/ not touched)
`Cert1_ShrinkerS1.hF3R : F3Reg D.toSlowData Bf` can be replaced by `hF3def : F3Def.IsF3Def S D.f3`. Then `Bf := F3Def.BfOf S` and
`hF3R := F3Def.f3Reg_of_tipEncl hC1.hTE hF3def`.
- `Bf` is a free parameter of `hairclip_blowup` and is used only in `F3Reg`, so fixing it is harmless.
- `BfOf S = {0, ±4c, ±x_χ0, ±x_χ1}`. The point 0 is already in BU1.

The remaining premise is stated plainly in `IsF3Def`:
`∃ F ε, 0 < ε ∧ ContDiffOn ℝ 4 F (Ioo (-ε) (x_χ1 + ε)) ∧ D.f3 = f3Of S F`.
- This is a definitional premise: the witness uses the constructed f3.
- Its analytic content is one sentence: "F is C⁴ near [0, 32 − σ_tip]".
- The tip box comes from Cert1's existing `hTE`.

`f3_cont_of_tipEncl` also discharges the content of `SlowData6.f3_cont` from the same premise. That field still sits in the structure; to drop it, the main statement would take `SlowData5` plus `IsF3Def`, which is a change to Main/ files.

## 3. Fidelity (is this the same object the certificates used?)
The construction matches the verifier term by term. Sources, all read-only:
- `step3nl_v4c/agent_mod/lemma/lyap_copy.py:64-99, 133, 201-203`;
- `agent_mod/ibp/ibp_boxes.py:1-75` (this is the NlPair / ibp input, and it carries the same `f3 = chi F - a eta1 - b eta3` docstring);
- `step3/gen_hs3.py:19-23`.

Term-by-term correspondence:
- **x and σ.** The verifier's X is `sig − st`; Lean's x is `σ − σ_tip`.
- **χ.** The verifier's χ is `S7((32−σ)/3)`; Lean uses `S.chi`.
- **Bumps.** In the verifier, `eta1 = LB s ζ` and `eta3 = LB³s³ζ/6`, with ζ = (1−s²)⁴, s = X/(c·LB) and LB = 4 (LBs = 4 exactly). The bumps live only on X ≤ c·LB. In Lean the bump is `q(x/L)(max 0 (1−(x/L)²))⁴` with L = 4c.
- **c.** `c = (8 − σ_tip)/T0`, where T0 is the double 8.0 − ST_MID = 2884857583980813/2^48. This was checked: as an exact rational, 8 − ST_MID ≠ T0, so Lean uses the double, as the verifier does.
- **a and b.** The verifier has a = c·ws1 and b = c³(ws3+ws1) + c·ws1·24/LB². Lean has a = c F′(0) and b = c³F‴(0) + c F′(0)·24/16. They agree because, at X = 0, F′ = ws1 and F‴ = ws3 + ws1 exactly; this was checked in sympy with `jet_check.py`.
- **Cancellation.** In Lean, a and b cancel f3′(0) and f3‴(0) exactly (proved).
- **Certificate tolerance.** The certificates treat a and b as balls |a| ≤ A_MAG, |b| ≤ B_MAG, so they hold for the exact a and b.

F is the CAPD adjoint solution, F = e^φ w*. It is not defined in Lean; it appears only through the C⁴ premise. That premise is weaker than the truth: F solves a linear ODE with smooth coefficients through the tip and past σ = 32.

## 4. Route F-b: assessed, not done (recommend against)
F-b would replace "F is C⁴" by an ODE premise `IsAdjODE S λ̃ F`.
- Any such premise must already assert that F is 4 times differentiable, with F⁗ given by the ODE. That is no weaker than C⁴.
- It also adds fidelity risk: the coefficients aS[n] in the P_i and in k, m, q, p must match gen_hs3/CAPD exactly.

F-b would remove content only if F were defined in Lean as the solution of an initial-value problem. That needs:
- linear ODE existence on a compact interval;
- the CAPD initial jets as certified numbers;
- an identification of the CAPD orbit with that solution.

All of that is well over 1.2k lines, and the identification carries medium-to-high fidelity risk. The C⁴ premise is the smallest honest one.

## 5. Not attempted
The SlowData construction fields (`psi3_contDiff`, `h2_contDiff`, evenness, `psi3_piece`, `h2_piece`) were not attempted. They come from float c4fun Chebyshev pieces, which cannot be matched to C⁴ in exact arithmetic (SCOPE §2). They remain [A] fields and should be listed in the trust table.

## 6. Owed
- Wiring into Main/StatementL and HairclipMainL (the other agent's files).
- An aggregator or lake build.
- A review: check `IsF3Def` and the `bOf` docstring against lyap_copy:203.
- Text: one sentence giving f3 on the line as the even extension of χF − aη1 − bη3, with the C⁴ premise on F.
