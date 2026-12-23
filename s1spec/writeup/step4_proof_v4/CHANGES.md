# step4_proof_v4 (22 Dec 2026): changes against step4_proof_v3

Source: `step4_proof_v3/step4_proof_v3.tex` (sha256 e8683090..., unchanged). Built by `tools/build_v4.py` (166 once-only line edits, 10 replaced or inserted blocks). A second stage (`tools/edits_C.py`) applies the fix round below. MiKTeX: 53 pages, 0 errors, 0 undefined references, 0 overfull boxes.

Status in the text: Theorem P2 is stated with its repaired proof. Step 3 and step 4 are not called closed or complete.

## Theorem P2, rewritten as one proof
- Boxes: no condition on `e'''` for y < 22. The box `x^2|e'''| <= 1e-2` on 14 <= y <= 22 is derived (Prop. `prop:ramp`; rooms x145 for `e'''`, x499 for `e''`), so the gap found by P2_INDEP is repaired.
- Steps 1-7: x includes `C_x A + x_st + x_r + x_NL`; all linear terms found missing are in; Step 7 is the continuity argument (details in C-1, Lemma P2-a).
- Energy inequality rewritten: Lemmas `lem:id`, `lem:gaps`, `lem:res`, Prop. `prop:clos` (exact identities, four extra gap terms, sliver).
- Lemma J corrected (V_0, V_2 routes); J = (114.04, 69.02, 29.77, 7.743e3, 2.013e6).
- New constants: min rho_c 0.04492 (was 0.04711); level 4.18e-14; far amplitudes A_j, B_j; D_2(tau*) 1.017e-11; E_3 limit 1.498e-11 (was 1.575e-11), so windows x14.9 (was x15.7); K_4 at centre 200 5.83e-3 (x10.2, was x10.7); (H4) 0.2581 M^2 / 0.1903 M^2 (x3.87 / x5.25). Table `tab:v43` lists old and new.
- M-1: the flattened weight is stated correctly. The sweep used the weight without flattening for V_0, V_2, Y; the change is 7.1e-9 relative (`switch_flat.json`), and Y stays below 6.21e-13.

## Steps that were missing
- F-2, change of base at the switch: Lemma `lem:basechange`, proved [cert] (`checks/base_change.py`). The factor 2 is no longer needed.
- Factor 1.01: Lemma `lem:gf`, proved [cert] for the three constraints (1.0049; `checks/graph_factor.py`). For the full functional Lambda: Lemma `lem:lamt` (fix round, M-2).
- F-3: cone centres, ray coordinate against radius. F-4: Lemma `lem:brouwer`, exact zero of the constraints for the true curve.
- (H4) stated on [14,700] with the true-curve angle 0.12782. The far-arm condition (Lean `HandOffFar`) added to Theorem 4(c).

## Wording
- Tip at alpha = pi (Lean `Cert4_Step4HandoffPi`).
- Slot half-gap: >= 0.0248 only on the plateau alpha in [1.75, 2.9]; about 0.007 at the necks [float].
- Tip knots (B-1): note in the section on the base; `\ManifestVfourtwo` is a visible placeholder for the manifest v42 hash.
- Three roundings corrected outward: `sup|h_0|` 0.1873 (was 0.1872), H 0.1896 and 0.1894.

## Checks
- `checks/check_numbers.py`: 206 numbers (both documents) against JSON, side and tightness: 0 bad. It covers numbers that are new or changed, not every number carried over from v3.
- `checks/sym44.py`: 9 identities; `p2/v43/sym43.py`: 15 identities.

## Fix round after the referee review (R_TEXT45/REVIEW.md); reviewed state kept as `step4_proof_v4_reviewed.tex`
- M-1: Step 7 already had the energy condition in its set; the C-1 lemma is brought into line (see C-1 CHANGES).
- M-2: new Lemma `lem:lamt` with proof and arb evaluation (`checks/lambda_factor.py`): (Lambda[u_t - u_b])^(1/2) <= 6.93 Lambda_e^(1/2), C_Lambda <= 29.82 (was 24.2 with the hand factor), sqrt(Lambda) <= 2.285e-8, x2.18 against 5e-8; lemma proved for Ybar_box = 1.7e-12. e''' enters only through V_2. The 1.01 item is removed from the open list.
- M-3: Theorem 4(c), Tables 1 and 2 state the current `Step4HandOffPi` list with values: tightened (H2), (H2f), fixed-L cone family, far family from centre 490. The v3.2 list is Remark `rem:v32list`.
- m-1: e in W^{6,inf}, not W^{7,inf}; the level-3 far identity is used in weak form. Checked: no other identity needs order 7. The same false sentence is in `step4/t8/LEMMA_F.md` 1.5 (not edited; belongs in an erratum).
- m-2: (lambda, xi, t) continuous, C^1 on each base slab.
- m-3: windows [50, 253.5]. The base sums cover starts to 253.5 (`win.py`). The error constants in `t9.py` use YW_HI = 379.5 plus a slack of 1, so they cover y <= 380.5, which contains 1.5 x 253.5 = 380.25.
- m-5: the switch lemma states the graph on all of [0, l], even about both ends, |k e| <= 1/2; carried through the change of base.
- m-6: the shift of alpha changes sqrt(E_j) by at most 1.55e-10, at most 4.62e-7 of the room, in all shells and windows [cert] (`checks/alpha_shift.py`).
- Minor: centre renamed xi; text in 1.6; table of hashes in two stacked blocks; Galerkin lemma moved to its appendix; lower-case sentence start.
- Deviation: `[tb]` on all tables pushed every table to the end of the document; `[!htbp]` is used instead, and 1.6 now has text.

## Delta check (R_TEXT45/REVIEW.md, "Delta check")
- D-1: lambda_1 <= 6.7401e-5 (required 6.75e-5, room 0.147 %) in Theorem 4(c), Tables 1 and 2, status box, open records.
- D-2: (GS) prints its required values; the clauses `link`, `dir`, `far_end` are only in C-1, and the text says so.
- D-3: `lem:lamt` is stated as proved for sqrt(Lambda_e) <= 1.7e-12; 9.12e-10 is only the arithmetic limit of the linear bound.
- D-4: B, V_2, F_1, F_2 also use the weak form. D-5: pointer to C-1 (F-3) for the K_4 centre.
- New file `ERRATUM_LEMMA_F.md` (W^{7,inf} should be W^{6,inf}). C-1 is not touched.

## Open
1. The analytic steps of Theorem P2 are hand proofs.
2. v43, base_change, graph_factor, lambda_factor, alpha_shift, cone_ray are not pinned; manifest v42 pending.
3. k_max of the true curve at t_1 is not certified (no consumer).

## Dec 23, 2026 (after STEP4_RECHECK)
- `lem:res`: the text now says that the norm of r on L2(9.25,17.25) is the local one computed by `lin43.py`; only S_2 is bounded through R_2. The old sentence would have given S_r 3.2e-15 and level 5.38e-14. No certified number changes.
