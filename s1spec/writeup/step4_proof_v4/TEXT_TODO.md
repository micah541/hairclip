# Proposed changes to paper/hairclip.tex (not applied)

Line numbers: the working copy of 22 Dec 2026 (585 lines).

| line | now | proposed |
|---|---|---|
| 212 | `step4_proof_v3.tex` | `step4_proof_v4.tex` |
| 375 | cites `step4_proof_v3.tex`, `step4_handoff_v44.tex` | cite `step4_proof_v4.tex` and `C1_identification_v45.tex` |
| 381 | "`arb` encloses a Galerkin-limit solution up to t_96" | "`arb` encloses every smooth odd solution that starts in the initial enclosure, up to t_96 (first-exit argument, C-1)" |
| 382 | "nonlinear closure (min rho_c >= 0.04711)" | "nonlinear closure (min rho_c >= 0.04492)"; add: "the base is corrected on 0.6-0.8 of its length; the switch data are transferred to the corrected base (certified)" |
| 382 | "certifies all hand-off bounds (H1)-(H5), (H2f), (GS) uniformly" | "... uniformly, except the bounds on K_4 and on the fifth derivative, which hold at a good time of slab 180" |
| 386 | caption "(uniformly on slab 180)" | same exception |
| 389 | `1.1739e-4 + 7.3e-13` | keep, or `1.1740e-4` |
| 392 | Ybar-limit 1.575e-11, K_4 <= 5.60e-3, x15.7, x10.7 | 1.498e-11, 5.83e-3, x14.9, x10.2 |
| 393 | 1.2865e-5 (cone), 1.444e-3 (far), x1119, x15.58 | 1.391e-5, 1.562e-3, x1035, x14.41 |
| 399 | `C1_identification_v44.tex`; "(P1 Galerkin limit, then P2 normal graph)" | `C1_identification_v45.tex`; "step 4's enclosures hold for the Lean maximal flow (P1: a-priori first-exit argument; P2: normal graph)" |
| 402 | uniqueness presented as a needed step | add: "`p1_uniqueness` supports an alternative route; the proof in C-1 v45 does not need it" |
| 403 | "both the P1 Galerkin curve ... and the P2 normal-graph curve" | "the flow on [0,t_96] and on [t_96, t(27.15)]". Also fix "Also, and `shifted_maximalCDF`" |
| 454 | F-4, F-5 "still owed"; "one gap"; "repair is in progress, so Theorem P2 is not fully proved as written" | "F-2, F-3 and F-4 are done (step4_proof_v4: base change, cone centres, Brouwer argument with `clam_wide.py`). The gap in P2 (box on x^2 e''' for y < 28) and the omitted linear terms are repaired in stage v43, which was reviewed. P2's analytic steps remain hand proofs. The transfer of the full Lambda is now a lemma with a certified constant (`lem:lamt`). Open: pins of v43 and the new checks; manifest v42 (tip knots)." |
| 454 | "That Cert4Pi holds ... is a hand argument plus a floating-point convention test" | keep; add "clause by clause in C-1 v45, Prop. 'The Lean premise'" |
| 457-463 | four things to trust | in the fourth item add "and the analytic steps of Theorem P2" |
| (H1), (H3) numbers, if printed | sqrt(Lambda) <= 2.29e-8; windows y in [50,253] | 2.285e-8 (x2.18); windows [50,253.5], Lean asks up to 253.125 |
| hand-off list | v3.2 list, if stated | Theorem 4(c) of step4_proof_v4 (tightened H2, H2f, fixed-L cone, far family from 490) |

Two points outside the text:
- DONE (HK16, 22 Dec 2026): `Numerics.lean` G2 bound now 2.4352e-6, tags point to out_v42/final/.../h2f_result_arb.json.
- `P_1.lambda <= 6.75e-5` has room 0.147 % only (6.7401e-5); its source stage should be pinned.
