# A3 report: improve's .b2E/.b2core/.b3bc and the SAHypT producers for bsCanon (Dec 9 2026)

**Status: DONE.**
- Five new files in `lean/CWFlow/Hairclip/Glue/`: A3Base, A3Slope, A3SAHyp, A3Improve, A3Seg. They total 1283 lines.
- Each was compiled with `lq_hc.sh` and gave rc=0 with no messages.
- 27 `#guard_msgs` axiom checks all give `[propext, Classical.choice, Quot.sound]`.
- The token scan is clean. No existing file was edited and nothing was committed.
- Hashes are in `SOURCES_SHA256.txt` and copies in `snap/`.
- Gates (exact Fractions): `gate/a3_gate.py` and `gate/seg_gate.py` both report ALL PASS. The tightest rows are seg Z1 (ratio 0.9908) and seg Z0 (ratio 0.9938).
- Nothing false was found.

## (1) `.b3bc` (A3Improve)
- **`improve_b3bc_bsCanon`** gives the `.b3bc` index of `improve_statement` for every σ, including τ₁. It needs:
  - the U-crude energy bound along bsCanon, premise `hE`, which is exactly the conclusion of `uCrude_statement`;
  - `hBh`.
- Everything else `qB3bc_le_052` needs is produced:
  - λ>0, λ≤λ₁, λ₁>0 and the continuity of λ;
  - |α(τ₁)| ≤ 1.5e-4;
  - `hv` and `hint`, via `smooth_input_bsOfMod` and `regularity_of_smooth`.
- **`improve_b3bc_bsCanon_of_uCrude`** gets `hE` from `uCrude_statement` + `NumU` + `hIn : UInputs`.
- **`uInputs_bsCanon`** produces 11 of the 13 `UInputs` conjuncts:
  - lam1Pos, alpha1, H2, H3, lamPos, frame, modAB, alphaMod, smooth_input, slopeEq;
  - `saData_input`, via `saData_of_SAHypT` from Theorem A (a),(b) at N2supR. This inherits the SAGaps below.
- The premises left are `zoneIIIBox_input` and `rampNorms_input` (D5a).
- **What depends on unproved Lemma U:** only `uCrude_statement` itself (Prop. U, the whole track U). U-fine is not needed. `NumU` is still a free Prop.

## (2) SAHypT producers (A3Base, A3Slope, A3SAHyp, A3Seg)
All of these work for every σ including τ₁.

**Produced:**

| field | producer |
|---|---|
| le | (direct) |
| smooth | `smoothSA_bsCanon` |
| u_smooth | `uSmooth_bsCanon`: U1Concl for τ₁<σ; for σ=τ₁, the new smooth representative `hrepU_bsCanon` |
| alpha_smooth | `alphaSmooth_bsCanon` |
| alpha_le | (produced) |
| lam_peak | (produced) |
| ab | `modSharp_bs_at` |
| alpha_mod | the solution-clause law + `modSharp_bs_at`; no window chart needed |
| slope | `slopeSA_bsOfMod`: the proof of `slopeEq_input_of_U1dV` restated for every point 14<e^s<Ymax |
| box_ramp | `SA_rampBoxT_holds` + one-time `rampChartC_of_Lam` + `rampSups_of_Lam` |
| box_core | members f0, f1, s0 + `SA_coreSobolev_holds` with the B2′ energy member: \|z1\| ≤ S1core(2Ê) ≤ 0.1466 |
| interp, **m=1 and m=3** | `interp_bsCanon`, from `EI.interp_statement_proof`. This answers HJW_L remaining item 2. |
| chart | (produced) |
| sigmaTip | (produced) |
| tip | (produced) |
| box_seg, zones I/II | `boxSeg_of_members`: B3U(b,c) + Lemma dU + `fD_eq_vA` |

- The assembly is **`saHypT_bsCanon`** / **`saHypT_bsCanon_gaps`**.

**Explicit premises (the gaps):**

| item | what it needs | size |
|---|---|---|
| box_seg, zone-III part (λy ≥ 253λ₁, so y ≥ 253) | D5a cylinder→ray conversion of B4 | ≈2–4k lines (LU_SCOPE Z0/Z1/Z3) |
| box_out on [350,700] | D5a | (part of the same block) |
| outer | Lemma N | 600–1000 lines (Z2) |
| hjw_int, hjw | Already produced by HJW_L as `hjw_bsCanon`. Not yet wired in; it needs the TrajObligationJB/BeBox window context. | glue only |
| `DProfFactsC (−σ_tip) D` | **New outer certificate premise.** It is not derivable from `DProfFacts D`: the k=3 row would need ψ̂₃⁽⁵⁾ and ĥ₂⁽⁵⁾ (SlowData is only C⁴), and there is no literal room. The b0_dprof certificate covers the tip ball. | certificate |

- These are bundled as the structures `SAGaps` (the five fields verbatim, with the converse `SAGaps.of_SAHypT`) and `SAGapsZ3` (with box_seg reduced to its zone-III part).

## (3) `.b2E`/`.b2core` (A3Improve, A3Seg)
- **`improve_b2_bsCanon`** (taking SAGaps) and **`improve_b2_bsCanon_Z3`** (taking SAGapsZ3) give the `.b2E j` and `.b2core` indices for every σ, including τ₁.
- They use `SA_theorem_holdsT`, which adds the outer premises NumD1 and NumD1L2, at N2 = N2supR. They also use:
  - the leaf `SA_leaf_holdsR`;
  - the 0.6× rows (`core_s0/f0/f1_06`, and a new `core_s1_06_kap` that carries the true-reading factor 1+1e-12, ratio 0.288);
  - `DProfFacts D` for row s0;
  - `coreChartT_bsCanon_all`, which is one-time at every τ, with no window chart;
  - H2/H2f at τ₁ from the hand-off;
  - K.Eh = EhdispR (`hairK_Eh_eq` for `bsConsts A15 τ₁ hairK`).
- The generic forms are `improve_b2_of_SAHypT` and `saData_of_SAHypT`.

## Notes
- The b3bc and b2 theorems take generic K with numeric premises (hAB, hLP, hKE, hBh, hK0). For `bsConsts A15 τ₁ hairK` these come from `abar_A15_le_alpha1`, `lbarPeak_A15`, `hairK_Eh_eq`, and the hairK literals, all by rfl or norm_num. No `_A15` wrapper was written.
- Not lake-built, not aggregated, not reviewed.
