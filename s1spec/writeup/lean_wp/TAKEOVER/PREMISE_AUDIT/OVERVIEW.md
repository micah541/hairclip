# Overview: is there a better way to the end goal? (Dec 21, 2026)

## Short answer
No different proof is worth starting. The mathematics of step 3 is in Lean and the sampled premises are true. What is missing is **independent, uniform certification of the premises and of step 4**. The shortest path is one new checker generated from the Lean statements, a small repair with real padding, and a referee-ready paper that states C-1 as a hand proof.

## What the goal needs
A credible certifiable proof has three parts:
1. Lean: premises imply blow-up. Done.
2. Premises on S1 and explicit functions (Cert1-Cert3): certified, with the gaps in AUDIT.md.
3. Cert4: the flow from Gamma0 reaches the hand-off. Certified numerics plus a hand identification.

A referee will press hardest on part 3, then on part 2. More Lean for step 3 adds nothing there.

## Options considered
| option | verdict |
|---|---|
| **One independent checker generated from Lean definitions** | **Do it.** It removes object, domain, sigma and rounding mismatches as a class. My sampled versions already cover several hundred leaf fields in about 1000 lines. |
| **Uniform padding** | Do it at the C^4 repair. See the numbers below. |
| **Fewer premises** | Yes, cheap ones: derive EA/EB/SU/SR from `NumModFF`; move integrability and existential majorants to Lean; drop A125 where unused. |
| **More in the kernel** | Only the 145 cutoff fields and 36 rational sups (one variable, no S1), after the above. Not S1 tables, B&B or the PDE. |
| **Simpler step 3** (larger lambda1, later hand-off, cruder trapping) | No. lambda1 is a physical scale; the trapping problem is scale-free. A later hand-off helps alpha only like exp(-0.256 tau) and costs step 4. The thin rooms (1e-9 in S(A), 2e-6 in U-fine) are literal choices, not dynamics. A redesign would reopen thousands of proved lines. |
| **Different obstruction** | No. For closed curves the length decreases and signed area is conserved. If a flow exists for all time and converges, it converges to a multiply covered circle whose turning number has the sign of the area. An incompatible pair forces a singularity, but an embedded curve has turning number 1 and positive area, which is compatible with a round circle. Lojasiewicz arguments give convergence near circles, not blow-up. I know of no soft argument that excludes convergence here. |
| **Paper with certified numerics plus Lean step 3** | Yes, that is enough, provided items 1-4 below are done and C-1 is shown as a hand proof in full. |

## The padding fact that makes the repair small [est]
- The C^4 change moves constants by at most 5.5e-7 relative.
- In every sampled cell of `CellsCert`, the bound sits 5.0e-4 (absolute) above the sampled maximum. This is the B&B tolerance.
- If **all** constants in the right-hand side are raised by 1e-6, 1e-5, 1e-4, 1e-3 relative, the remaining gap in the cells I tried is 5.0e-4, 4.98e-4, 4.87e-4, 3.7e-4.
- So the table literals U can probably **stay the same**: pad the C^4-dependent constants by 1e-6 to 1e-5, then rerun the B&B (tighter tolerance) against the *same* U and the same H-J-W r1 (sampled 0.013374 against 0.013871).
- Then J, kappa_J, S(A) and Lemma U do not move at all.
- Limit: `ModArith` has composites with rooms 9.0e-6 (DAB) and 5.1e-5 (qblSup). Use 1e-6 for the constants feeding those.

## Recommended path
Sizes are rough. Compute is one core.

| # | step | size | main risk |
|---|---|---|---|
| 1 | Finish the C^4 re-pad already running, with the rule "pad, keep U and r1". Include the producers listed in AUDIT finding 2. | existing scripts, under 500 new lines; minutes per producer, B&B about an hour | a `ModArith` composite closes at the 1e-6 level: check it first, exactly |
| 2 | Producers for `ArmEndS`, `ArmRampS`, `ArmCoreS`, `GS2Sups` k rows, `TipS`; stage asserts for lambda1, `fe_strip_k`, `ag_exact` | 300-500 lines; minutes | none known |
| 3 | Independent arb checker for Cert1-Cert3: export each premise from the elaborated Lean term, evaluate in interval arithmetic with its own profile enclosure and B&B. Written by someone who has not read the producers. | 3-5k lines Python plus 300-600 lines Lean export; hours of compute | the "for all v" facts (theta form, G-b) need a second operator proof, not just evaluation |
| 4 | Step 4: independent check. First a non-rigorous high-accuracy solver from Lean's Gamma0 that reproduces t1, lambda1, alpha and the shell energies. Then write out C-1 in full and split Cert4 into P1, P2 and identification. | solver 500-1000 lines; Cert4 split 400-900 lines Lean statements | C-1's a-priori form of P2 is the least checked argument in the project |
| 5 | Paper, code release, outside reader for C-1 and for step 4 | text | - |
| 6 | Optional: C-1 gauge and uniqueness in Lean; second validated integrator | 4-8k lines Lean; 5-10k lines code | large |

Items 1 and 2 are needed for a true statement of the current theorem. Items 3 and 4 are what make it credible. After 5 the project is ready for a referee.

## What should not be done
- Do not formalise step-4 integration or the S1 enclosure in Lean.
- Do not re-tune S(A), Lemma U or the hand-off thresholds.
- Do not add more literals one ulp above a computed double. Round to 6-8 digits with stated padding whenever a literal is touched.
- Do not count reruns of the same code as independent verification.

## What looks overclaimed
- "Full" or "end-to-end" formal proof: not so. The Lean theorem is conditional on four records. Cert4 contains the dynamics from Gamma0 to t1 and a hand proof.
- "Certificates are finite numerical facts": several are not (AUDIT finding 5).
- `HairclipMainC` cannot be called closed until step 1 above is finished and pinned. Its docstring says so correctly.
- Step-3 statements that rooms are "x1.0000022" sound alarming but are literal choices. The reverse also holds: a tag marked OK says the literal matches a JSON file, not that the JSON file is about the Lean object. The C^3/C^4 mismatch passed all tag checks.
