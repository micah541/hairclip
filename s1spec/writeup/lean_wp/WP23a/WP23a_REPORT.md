# WP-23a report: Lemma S(A), proofs against the RC1-reviewed statements (26 Nov 2026)

Status: **partial.** (D1) itself, `SA_level_statement`, is **not proved**. Everything listed below is proved against the
statements of `CWFlow/Hairclip/SA/Statement.lean`. Those statements are unchanged: SA/ was not edited.

Files: 10 new files in `CWFlow/Hairclip/SAProof/` (991 lines). Each compiles with `lq.sh … 4000`, one at a time, in
dependency order; the final run is F (`logs/raw_*_F.log`).
- No sorry, axiom, native_decide, implemented_by or maxHeartbeats.
- Axiom guards: [propext, Classical.choice, Quot.sound].
- heavy=[], at most 2885 MB. int_lint: 0 hits.

Nothing was committed. Hashes are in `snap/SHA256SUMS`; the log is `WP23a_LOG.md`. Time: about 0.6 agent-h (21:49–22:20).
Step 3 is not closed by this, in Lean or on paper.

## 1. What is proved
| Lean theorem | statement | text (`SA:` = `lemmaS_A_v44.tex`, `LU:` = `lemmaU_v44.tex`) | proof |
|---|---|---|---|
| `SA_int_holds` | `SA_int_statement` (Lemma A:lem:int, (R-sup)) | `SA:300–308` | `Toolkit2.rsup_bound` with `F = √F2` |
| `SA_lemmaD_holds` | `SA_lemmaD_statement` (Lemma D, window form, certified form T-1) | `LU:173–190`, `SA:317–322` | Young `2√E√F2 ≤ (γ/2)E + 2F2/γ`, `coup_k(τ) ≤ ĉ_k`, `Toolkit2.window_integral_le` |
| `SA_coreSobolev_holds` | `SA_coreSobolev_statement` | `SA:106–108`, `SA:331` | `ω ≥ 28/60`, `Toolkit2.abs_le_of_energy` on `[ln 28, ln 60]` |
| `SA_leaf_holds` | `SA_leaf_statement` (all 13 items, kind (a)) | `SA:99, 106, 139, 328, 331`, `LU:193` | exact rational witnesses (`tools/gen_leaf.py`, `leaf_witness.py`), `norm_num` |
| `SA_theorem_ab_of_level` | Theorem A:thm:A (a), (b), **from** `SA_level_statement K` + `hcont` + `hdat` (F-1) | `SA:130–139` | `SA_int_holds` level by level, then `SA_lemmaD_holds` |
| `phi_le` | Lemma A:lem:Phi (generic, time-integrated) | `SA:189–197` | `cubic_le_text` per time, `F ≤ F_max`, AM–GM `u³v ≤ ¾λu⁴ + ¼λ⁻³v⁴` at `λ = (J_G/J_F)^{1/4}` |
| `lemmaL_interp` | Lemma A:lem:L (ii) (generic; multiplied-out form) | `SA:165–171` | flux `R = ΞỸz₀z₁ − ½(ΞỸ)′z₀²`, then Young |

## 2. Not proved; this is the bulk of WP-23a
- **`SA_level_statement` ((D1) at every level, with the damped bound and (D2)).** Three of its ingredients are absent from Lean:
  1. the divergence-form identity (Lemma A:lem:id), i.e. the tables `tables_exact.pkl`, exact rationals, with monomials `(m, i, r)`;
  2. the Faà di Bruno coefficient expansion with the boxes;
  3. the classification and the inner-ramp cutoff tables (1200 cells, `ramp_rep.py`).
- Further pieces not yet written: Lemma P (point terms), the conversion lemma (Stirling `z_k = Σ S(k,m) y^m v^{(m)}` with the sliver factor), the tools on `O` (T1–T7), the forcing estimate, and the outer annulus.
- A route: the identity and the tables enter as a machine-checked identity plus a family of certified pointwise inequalities. This needs a design step (Fable) before more Lean.
- Lemma A:lem:Phi and Lemma A:lem:L (ii) are generic tools. They are not yet instantiated with `Θ = εωη_A²` and the certified `J^e`.

## 3. Findings
- **F-1 (statement interface; Micah/RC2's call; no statement was edited).** `SA_level_statement` does not give enough for `SA_theorem_statement` (a) and (b):
  - (i) It does not give continuity of `E^A_j` on the **closed** `[τ₁, τ′]`. It gives `HasDerivAt` only on `(τ₁, τ′)`, while `SA_int_statement` and `SA_lemmaD_statement` need `ContinuousOn … (Icc τ₁ τ′)`.
  - (ii) The theorem's datum hypotheses are `shellE (vA τ₁) j 14 60 ≤ H2thr j` and `… 60 700 ≤ H2fthr j`. Turning them into `E^A_j(τ₁) ≤ H2thr j + H2fthr j` needs `ω(z^A_j)²` integrable on `[ln 14, ln 700]` at `τ₁`; otherwise a Lean integral could be 0.
  - Both follow from (P1) (`SAHyp.smooth`) through a parametric-integral lemma that is not written. Caveat: `B.f τ` is a derivative within `[14, Ymax]`, so the two-sided `sDer` is junk at `s = ln 14`, and the lemma must use a.e. dominated convergence.
  - `SA_theorem_ab_of_level` takes (i) and (ii) as the hypotheses `hcont` and `hdat`.
  - Suggested fix (v2 statements, new files): add `ContinuousOn (EA B j) (Icc B.τ₁ τ′)` to the conclusion of `SA_level_statement`, and prove a lemma "(P1) ⇒ integrability + datum split" (WP-19/23b).
- **F-2 (Theorem (c)).** The core-sup part of `SA_theorem_statement` (c) also needs two (P1) facts: `ContDiffOn ℝ 2 (s ↦ vA τ (e^s))` on `(ln 14, ln 700)`, and `∫_{ln28}^{ln60} ω z² ≤ E^A` (integrability again). Its verifier-chart part (`yOf x·|w″|`) needs `CoreChart` and the junk-value guard. Not done; same lemma as F-1.
- **F-3 (statement, harmless).** `S1core` uses `√(E^u_1(E^u_1 + E^u_2))` (as `SA:108`), where the Sobolev step gives `√(E^u_1E^u_2)`. It dominates, so `SA_coreSobolev_holds` proves the statement as written; the bound is weaker than needed by a factor of at most `1 + E₁/E₂` inside the root.
- **F-4 (leaf, record).** `SA_leaf_holds` uses crude analytic bounds: `ln(60/28) > 0.6931471803 + 1/15` and Bernoulli `x^p ≤ x(1 + 0.0246(x−1))`.
  - Ratios on these bounds [exact rational, `leaf_witness.py`]: B2′ ×2.122, ×5.785, ×3.058, ×3.905; z1 **×1.0098**; ramp box ×4.856, ×17.09, ×1.2011, ×1.1758.
  - Items 1–2 reproduce the RC1_FIX margins: C0₂ ×1.00000059, C1₂ ×1.000000093, Ê ×1.00008/×1.000066/×1.000012.
  - The witness literals in `LeafBox.lean` and `Leaf.lean` are proof witnesses, not certified constants, so they carry no `@cert` tags. Each is checked by `norm_num` against the tagged literals of `SA/Consts.lean`.

## 4. Fidelity table (Lean ↔ text ↔ script ↔ key)
| Lean term | text | script / record | key |
|---|---|---|---|
| `rsup γ F2 A` (in `SA_int_holds`) | `SA:304` (R-sup) | `C/t2_A/rigor/assembly_rep.py:214–218` | `EA_of_N2` |
| `damped γ 𝔰 τ₁ τ ≤ Dsrc` (hyp.) | `SA:301` | `assembly_rep.py:216` `data.d` | `Dsrc` |
| `C0of`, `C1of` (Lemma D conclusion) | `LU:186`, `SA:320` (T-1) | `assembly_rep.py:235–236`, `export_t2.py:69` | `supersolution.C0/C1`, `r2_export.C0_ref4/C1_ref4` |
| `coupOf Gh Ê k` | `SA:125`, `SA:301` | `assembly_rep.py:210` | `interface28.Ghat_core` (`G10, G20, G21`) |
| `ohOf kap N2 k` | `SA:126` | `outer_L2.py` | `kappa_o` |
| `S0core`, `S1core`, `ellCore` | `SA:108, 331` | `assembly_rep.py` `conv`, `ell`, `S0`, `S1` | `S1` (asm_design_N2ref4) |
| `eh_box_sup`, `C0_k_sup`, `C1_k_sup` | `SA:139`, `LU:193` | `WP23a/tools/gen_leaf.py` (exact) | `UC supersolution.EA/C0/C1` |
| `C0_2_ref4`, `C1_2_ref4` | `SA:328` | `gen_leaf.py` | `res.tight.r2_export.C0_ref4/C1_ref4` |
| `HOdat j = H2thr j + H2fthr j` | `SA:312` | `step4` manifest_v33 | `IC` |
| `phi_le` constants `m, ℓ, F_max, J_F, J_G` | `SA:191–195` | `asm_*.json` | `info.Phi` (not instantiated) |
| `lemmaL_interp` `c = B_c a` | `SA:167` | `weights_t2.py` (`zone`, `Bc`) | `levels.j.core` (not instantiated) |

## 5. Records
`WP23a_LOG.md`; `tools/compile.sh`, `tools/leaf_witness.py`, `tools/gen_leaf.py` (→ `leaf_lits.json`), `tools/gen_leaf_lean.py` (→ `SAProof/LeafBox.lean`); `logs/raw_*_{1,2,3,F}.log`; `snap/` + `SHA256SUMS`.
