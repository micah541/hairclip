# UNITM_S1: unit M stage 1 (M-S1) — report

29 Nov 2026. Opus. Lean: `CWFlow/Hairclip/ModM/` (15 new files, 12.9k lines incl. ~9k generated), all compiled
`lq.sh … 4000` rc=0, autoImplicit false, 47+2 axiom guards = `[propext, Classical.choice, Quot.sound]`, no
sorry/axiom/native_decide/implemented_by/maxHeartbeats, `int_lint` and `int_plus_lint` 0 hits, no commit, no lake.
Snapshot `snap/` (SHA256SUMS). Generators `tools/gen_modm.py` (+`modm_dsl.py`), `gen_assemble.py`, `gen_final.py`
(+`gen_final_ab.py`); two runs byte-identical (`out/run1/`). Nothing here says step 3 is closed.

## 1. Files

| file | content | kind |
|---|---|---|
| `Iv` | `Mem` interval calculus (corner products, inverse, squares), `quad2_le` (λ_max 2×2), `copos_of_ldl` (LDLᵀ + nonneg residual), 2-vector Minkowski | hand |
| `Const` | `ModC` (748 fields, parents ModC0..3), `modC`; 147 tagged ingredients, the rest derived checkpoints | generated |
| `Arith` | `ModArith` (1656 closed facts in 11 parents), `modArith_hair` (`show …; norm_num`, 30 s) | generated |
| `HDefs`, `Solve` | `GV`, block-formula `H = (G⁻¹)ᵀ` (Schur complement); `G·G⁻¹ = I` (9 entries), `solve3` | gen / hand |
| `Chain` | 214-step interval chain: boxes of `H`, `Mc rM/s`, the lead/forcing/Y_lead forms, true `c₁₃, c₂₃` | generated |
| `Core` | abstract record `MS`, `MPieces`, `MStripU/R`, `MBox`, `GramMem`, **`NlPairV`**, `neumann3` | hand |
| `Assemble` | per component and strip form: `tb_f_i`, `neumann_f`, `rest_f_i`, `fb_expand`, E-row lemmas | generated |
| `Final` | `beta_f`, `betaFine_f`, `ab_f`, `abFine_f` (f = U, R), `la_vec`, `lin_vec`, JT copositivity | generated |
| `Statement` | `gvOf`, `msOf`, **`NumMod`**, `EBox`, `NlBox`, **`NlPair`**, `ModHyp`, `modBounds_statement`, `modBoundsR2_statement`, `modFine_statement` | hand |
| `Exports` | `StatePieces`; `modBounds_of_pieces`, `modBoundsR2_of_pieces`, `modFine_of_pieces`; `qbl_le` | hand |
| `Pieces` | `gramMem_of`, `lin_of`, `eA_of`, `eB_of`, `eH_of`, `stripU_of`, `stripR_of`, `ipRho_cs` | hand |
| `Bridges` | `cells_literals`, `beta_cells` (→ `Cells.alpha_ode_of_modulation`), `contSet_modBound_statement` | hand |
| `E0Facts` | `NumModE0` (Qfull, gate sign form; h2c), `Nneed_mono/_E/_step`, `H33_thm`, `OFFD_thm` | hand |
| `All` | aggregator + guards | hand |

## 2. What is proved

* **ModArith at the literals** (deliverable 2): every closed node of the gate route, against the coded literals:
  `H` boxes, LOOPC, HOB, H12AB, H12B, DAB (exact cancellation), PI3T, FNEED, NEEDE with `N(α) = c₀+c₁α+c₂α²`
  (`c₁, c₂ ≥ 0`, incl. the Qfull-box excess term), H33, OFFD, all `EIC` modulation constants (`BETA0`, `BETA0_dlead`,
  `BETA1`, `BETAF`, `CAB0`, `CAB0_dlead`, `MAB`, `PHIAB`, `QB`, `QAB`, `SF_*`), `STRIP_BETA_R2`, `STRIP_AB_R2`,
  `K(58) ≤ qblSup`, Neumann `ν < 1`. Exact-rational Python precheck first (`out/precheck.json`), all facts hold.
  Smallest rooms: qbl 5.09e-5, SF_ab_al 9.0e-4, SF_beta_al 9.2e-4, FNEED 9.5e-4, NEEDE 1.36e-3, q_joint 1.98e-3,
  HOB 4.4e-3, CAB0 4.8e-3, QAB 7.6e-3, QB 9.0e-3, BETA0_dlead 9.4e-3; others ≥ 1.0e-2.
* **Algebra** (deliverable 3): `x = H(R − Eᵀx)` (`solve3`, `xsys`), each piece bounded (lead via G-b box, vector lead
  via λ_max, forcing, strip, E rows, Neumann with Lean's `d`).
* **The four numeric forms from the abstract pieces + `NlPairV` + Gram boxes + `ModArith`** (`Final`), both strip forms,
  and at the state level `modBounds_of_pieces` (= `EIS.ModBounds`), `modBoundsR2_of_pieces`, `modFine_of_pieces`.
* Bridges: `beta_cells` (closure form ⇒ `|β| ≤ AEq.ac.beta |α| Λ`, Table literals ≥ eiC checked), `qbl_le`
  (`(A+W₁+B)² ≤ qblSup·Λ` from `W₁² ≤ A(B+c₁A)`, `A²+εB² ≤ Λ`).

## 3. Findings

* **F-E (box, R-6).** `lem_integrals.py` (E-matrix fields) assumes `|w| ≤ 0.01` on the whole support (`α_g ≥ 0.98306`);
  the bootstrap gives only `|w| ≤ 0.02` on the strip `σ ∈ [29, 32]`. `ModHyp.ebox` carries the certificate's box. Effect
  [est] negligible (strip integrals ~1e-10, rescale ×1.016 / ×1.032), but a small recertification (or Lean derivation)
  is owed; a new stage needs Micah's OK.
* **F-C1 (chain bookkeeping).** The chain's `dlead` uses `τ_A0` only: the term strip×`τ_A1|α|A` is in no constant. Lean
  uses `τ_A0 + τ_A1·α_max` (BETA0_dlead room 9.4e-3).
* **F-C2.** The chain's `sQ` (feedback on Q) omits the strip parts `n3, n4`; Lean uses the full `γ_i` (QB room unchanged
  9.03e-3).
* **F-U.** `NumT.FN` (`F_n`) is certified for `|α| ≤ 2.5e-4` only; `ContSet.alphaBound` and the design's ModBoundsR2
  hypothesis use `5e-4`. The exports require `|α| ≤ 2.5e-4`.
* **F-T (tags).** `numerics_table.py` cannot read negative literals in `def … where` blocks (14 FAIL rows, all of that
  kind). `tools/numerics_table_signed.py` (one regex `-?`) gives 147/147 OK. Proposed upstream change, not applied.
  143 certificate files unpinned (R-7: a pin stage is owed).
* QAB is proved by componentwise copositivity (`q^T_a = 32.7203`, `q^T_b = 39.0539`) + Minkowski (room 7.6e-3), not the
  chain's quartic cell B&B.

## DESIGN (for the reviewer: statements needing review)

1. `NumMod` (Statement.lean): G-a boxes (pair_f3 `g0` box used; it lies inside the lemma box, so "intersection" =
   pair box); G-b as `∃ G′ ∈ box` with the box computed exactly from gram8 and widened over the gate floats;
   G-c strengthens `NumSpectral.u3res` with integrability/measurability of `u₃`; **G-e and G-f are pairing-level
   fields over the state class** (CS + core/strip split packaged), not fixed-function integrals as DESIGN §2 proposes —
   their derivation from `lem_integrals`' integrals is owed.
2. `NlPair` / `NlPairV` (stage-2 interface): α-linear part λ with the (a,b) Gram `[[m_a², off],[off, m_b²]]`,
   `|λ_β| ≤ m_β|α|A`, remainder `≤ J_i(A,W₁,B) + Σ_r nlS_ir S_r + sl_i|α|S₀`, where `J_i` = γ + η·C(M) and `nlS` the
   linearised strip form (S_r ≤ 0.02) — i.e. the cubic and strip linearisation are part of stage 2. Box `NlBox`
   = `final_5e-4.json hypotheses`. Uses `H` of the true `G`.
3. `NumModE0.qfull` in the gate sign form `−y₁⟨g_A⟩ + y₂⟨g_B⟩ + c₁₃y₁⟨g₀⟩ + c₂₃y₂⟨g₀⟩`, over the bloop coefficient box.
4. `msOf` sign conventions: `E_aj = −⟨χA₁(u), f_j⟩` (the `−⟨w̃,f_j⟩ = −c_j` term is removed by the constraint inside
   `eA_of`), `E_βj = 2α⟨χĥ₂, f_j⟩`, `R^S_j = −⟨[L,χ]w, f_j⟩`.
5. Export statement forms vs `EIS.ModBounds`, `closure.py:22`, E0L (v).

## 5. Left (stage 1 remainder, then stage 2)

* Stage-1 pieces not proved: `MPieces.sys*` (split of `ModEq`: `E02S.split_generic` + linearity of the `χM` pairing,
  continuity of `A₁(u)`, `B₁(u)` via `cont_MAt` at (1,0,0), (0,1,0)); `MPieces.forc` (linearity + CS); `lin3`
  (CS with the G-c integrability); `MBox` (derivWithin form of `ValidityBox.strip` ⇒ `deriv` form); then
  `modBounds_statement` etc. from `ModHyp` directly.
* G-e/G-f from fixed-function integrals (M1b).
* `E0_mod`, `E2_mod` (M3: E0 lemma (i)–(v), rank-one symmetrisation); `contSet_modBound_statement` (needs U-1 `w_eq`
  at fixed P, and F-U).
* Stage 2: `NlPair` (M-S2 definitions by derivatives + M6 proof).
* Records: pin stage (R-7); numerics_table negative-literal patch (F-T); F-E recertification (Micah).
