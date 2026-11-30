# WP-23a, units U1–U5 (levels 0 and 1): report

26–27 Nov 2026, 23:13–00:20 PT (about 1.1 agent-h). Design: `lean_wp/WP23a_DESIGN/DESIGN_D1.md`. Gate G0 had passed (`WP23a_U0/U0_REPORT.md`).

Scope and status:
- **(D1) is not proved.** `SA_level_at SAlit 0` and `SA_level_at SAlit 1` are open. Nothing here says step 3 is closed, in Lean or on paper.
- Units U1–U4 are done, plus the cutoff calculus and the transport step of U5.

Files: 8 new files in `CWFlow/Hairclip/SAD1/` (1994 lines). No existing file was edited. SA/ and SAProof/ are byte-identical.
- Each file compiles with `lq.sh … 4000`. The final pass F ran in dependency order: all rc=0, 0 errors. The only warnings are linter warnings (3 unused simp arguments and 1 unused binder name).
- `SAD1/All.lean`: heavy=[], 2896 MB.
- int_lint: 0 hits in 8 files. Token scan (sorry / axiom / native_decide / implemented_by / maxHeartbeats / admit / bare `import Mathlib`): 0.
- `#guard_msgs` axiom checks pass: [propext, Classical.choice, Quot.sound].
- `numerics_table.py --strict`: 0 rows, 0 FAIL. No `Num` field was declared, because F1 has no exported certificate (see §3).
- Nothing was committed. Hashes are in `snap/SHA256SUMS`; the log is `L_LOG.md`, the compile logs are in `logs/raw_*_F.log`.

## 1. What is proved

| file | Lean | content |
|---|---|---|
| `Jets` (U1) | `Fv_smooth`, `zeta`, `zetaT`, `zeta_eq`, `zeta_hasDerivAt_s/t`, `pdt_pdx_iterate`, `zetaT_eq_pdx_pdt`, `zetaT_hasDerivAt_s`, `vA_hasDerivAt_t` | Jets of `v_A(τ, e^s)` on the closed rectangle, built from `LemmaO.Partials` after a time shift. `sDer = ζ` at interior `s` (junk values at `ln 14` and `ln 700` are avoided). Mixed partials commute k times. |
| | `EA_continuousOn` | **F-1 (i)**: E^A_j is continuous on the closed [τ₁, τ′], including τ₁ = τ′. |
| | `EA_hasDerivAt`, `EAd_continuousOn`, `EAd_intervalIntegrable` | d/dτ E^A_j = ∫ωη²·2ζ_j∂_τζ_j, with a derivative continuous on the closed interval. |
| | `XA_continuousOn`, `XA_intervalIntegrable` | X_j is continuous. |
| | `weighted_intervalIntegrable`, `EA_datum_split` | **F-1 (ii)**: E^A_j(τ) ≤ shell(14,60) + shell(60,700). |
| | `core_contDiffOn`, `core_energy_le` | **F-2**, the two (P1) facts of Theorem (c). |
| `LevelAt` (U1) | `SA_level_at K j` (**new statement**), `SA_level_statement_iff` | the body of `SA_level_statement` for one j, verbatim; ↔ ∀ j. |
| | `SA_level_at_of_D1` | the regularity conjuncts are discharged with E′ = EAd. What remains is 𝔰 with (D1), the damped bound and (D2). |
| | `N2_nonneg`, `EA_datum`, `level_bound_at`, **`SA_theorem_ab_upto`** | Theorem (a), (b) for levels ≤ k from `SA_level_at K i`, i ≤ k, under **exactly** the hypotheses of `SA_theorem_statement`. F-1 is closed: hcont, hdat and N̄² ≥ 0 are all derived. |
| | `S0core_mono`, `S1core_mono`, **`SA_theorem_core`** | Theorem (c), core-sup part, from (a) (F-2 closed). The `CoreChart` part is not done. |
| `Coef` (U3) | `coefA3`, `coefB3`, `hasDerivAt_coefA2`, `hasDerivAt_coefC4` | 𝔞‴, 𝔟‴ (sympy-checked) |
| | `dqA`, `dqB`, `qB`, `coefA_sub`, `coefB_sub`, `dqA_eq_integral`, `contDiff_dqA/B` | Explicit rational difference quotients (the R-3 alternative), the exact identities, the integral form ∫₀¹𝔞′, and smoothness on ℝ². |
| | `A2j`, `A1j`, `hasDerivAt_A2j`, `hasDerivAt_A1j` | Faà di Bruno to order 2 by hand; D A_i^{(r)} = A_i^{(r+1)} for r ≤ 1. |
| | `slopeG_sub` | G(V) − G(U) = A₂u₂ + A₁u₁ + A₀u₀ at a point, by `linear_combination`. |
| `DivAlg` (U4, generated) | `divAlg_j_i` (the six U0 statements, `ring`), `idAlg_j_i`, `Phi_j_i`, `DPhi_j_i` | (Id-j) split by A_i, in scalar and indexed jets. |
| | `hasDerivAt_Phi_j_i` | The flux derivative along jets obeying De = −4e, DΞ_m = Ξ_{m+1}, Da_r = a_{r+1}, Dz_k = z_{k+1}. |
| | `divForm_j_i` | ∫T_j_i = ∫ΣC_ab z_a z_b on [lo, hi], with a finite break set and Ξ_m = 0 at both ends (`K6.integral_eq_of_flux`). |
| `UEq` (U2) | `u_equation` | (A:eq:u) at interior (τ, s): u_τ = −c u_s − εL(G(V) − G(U)) + R, from `SAHyp.slope` and (P1). |
| | `calG_decomp` | G(V) − G(U) = A₂z₂ + A₁z₁ + A₀z₀ with jets from `sDer`. |
| | `forcing_nonEps` | The non-ε forcing identity of SA:284, exact for every λ̃. |
| `Cutoff` (U5) | `etaA_exp`, `eta1`, `eta2`, `Xi1`, `Xi2`, `hasDerivAt_Xi0/1`, `Xi_end_14/700`, `rem_core` | Ξ^{(m)} = (−1)^mΞ + ω·rem_m for m ≤ 2, everywhere (S ∈ C²). Ξ₀ = Ξ₁ = Ξ₂ = 0 at ln 14 and ln 700. rem = 0 on the core. |
| `Transport` (U5) | `transport_id_0/1`, `rem1_ramp_nonneg`, `rem1_out_nonpos`, `c_bounds`, `transport_le` | Step 1: the identities and the bound −(c_min − \|1−2j\|b̄/14)E + c̄∫_ramp ω rem₁ z². |

## 2. Fidelity table (Lean ↔ text ↔ script ↔ key)

`SA:` = `lemmaU/bulk/fix27_texts_v44/lemmaS_A_v44.tex`.

| Lean term | text | script / record | key / check |
|---|---|---|---|
| `wA s = 28/e^s·η_A(e^s)²` (= the weight of `energyA`); `Cut.wA_eq`: `= ω η²` | `SA:55–61` | `weights_t2.py` (Θ = εωη²) | `Defs2Far.energyA` unchanged |
| `Cut.tin`, `Cut.tout`, `eta = S(t)(1−S(t′))` | `SA:59` (y = 14·2^t, y = 350·2^{t′}) | `ramp_rep.py` (t-variable) | `etaA_exp`, exact; log 2 is symbolic |
| `rem1 = 2ηη′`, `rem2 = −4ηη′ + 2η′² + 2ηη″` | design §2.6 (`Ξ^{(m)} = (−1)^mΞ + ω rem_m`) | `ramp_rep` `D[m,q]` (not replayed here) | proved from `hasDerivAt_sstep/1` |
| `zeta k (τ,s)` | `SA:61` z^A_k = ∂_s^k v_A | – | `zeta_eq` (interior s) |
| `EAd` | `SA:117` E′ | – | `EA_hasDerivAt` |
| `EA_datum_split` | `SA:312` | step-4 (H2), (H2f) shells | `HOdat = H2thr + H2fthr` |
| `SA_level_at` | `SA:114–127, 301, 318` | `assembly_rep.py:210–219` | verbatim body of `SA_level_statement` (`#print` in `L_LOG.md`) |
| `Coef.coefA3`, `coefB3` | `SA:94` (𝔞^{(k)}, k ≤ 3 for F1) | `weights_exact.sup_rat_arb` (F1 functions) | sympy `diff(a,p,3)` = `−24p(5p²−3)/(1+p²)^5`, `18(35p⁴−42p²+3)/(1+p²)^6` |
| `dqA`, `dqB` | `SA:92` (Δ̄𝔞, Δ̄𝔟) | `weights_exact` (`faa` on ∫₀¹𝔞′) | `coefA_sub`, `coefB_sub` exact; `dqA_eq_integral` = the chain's form |
| `A2j`, `A1j` (r ≤ 2) | `SA:92, 94` | `weights_exact.build_At_sym` | `(𝔞∘V)″ = 𝔞″V_s² + 𝔞′V_ss`; 𝔟 likewise |
| `T_j_i`, `CZ_j_i`, `Phi_j_i`, `DPhi_j_i` | `SA:145–160` (A:lem:id) | `WP23a_U0/tools/gen_divform.py` → `divform_L01.json`, `divAlg_L01.lean.txt` | `gen_divalg.json`: T = CZ + DΦ, DΦ = D(Φ) by the jet rules, T = −2Ξ₀z_jD^j(εL(a_iz_i)), one Ξ factor per Φ monomial; all true for the six (j,i) |
| `cOf`, `c1Of` | `SA:92` c = ¼ − a − b cosθ e^{−s} | `assembly_rep` `cmin`, `cbar` | `c_bounds`: c ∈ [¼−ā−b̄/14, ¼+ā+b̄/14] |
| `Rforc`, `forcing_nonEps` | `SA:282–284` | `fix4_r3/r3/r3_symcheck.py` | `ring` |
| `transport_le` | `SA:206` | `assembly_rep` damping `cmin`, inflow `infl_tab` | the loss `\|1−2j\|b̄/14` is **at most** the text's `(\|1−2j\|+1)b̄/14` (j ≤ 1 has no cross term); the assembly must check which the chain uses |

## 3. Findings

- **L-1 (statement review owed).** `SA_level_at` is a new statement file (`LevelAt.lean`). It is the verbatim body of the RC1-reviewed `SA_level_statement`; `SA_level_statement_iff` proves the equivalence, but a reviewer should still check the `#print` against SA/Statement.lean. `SA_theorem_ab_upto` uses only the hypotheses of `SA_theorem_statement`.
- **L-2 (F-1, F-2 closed).** The WP23a interface gaps are resolved by lemmas from (P1), as the design recommended.
  - `SA_theorem_ab_of_level`'s extra hypotheses `hcont`, `hdat` and `N̄² ≥ 0` are derived (`EA_continuousOn`, `EA_datum`, `N2_nonneg`).
  - So "`SA_level_at SAlit i` for i ≤ k" implies Theorem (a), (b) at levels ≤ k, and with all three levels also (c)'s core part.
- **L-3 (Num fields not declared).** F1 (`NumFab`, 32 sups) is "not exported" (U0 §4), so it has no certified file to tag. The other families (F2–F7) are consumed only by units U6–U11, which were not started. So no `Num` structure was declared. `d1_export` still needs Micah's OK.
- **L-4 (∫-notation trap, for reviewers and lint).** In Lean, the body of `∫ x in a..b, …` is parsed at precedence 60. Hence `X * ∫ s in a..b, f s + Y` means `X * ∫ (f s + Y)`.
  - I hit this once in `transport_le` and fixed it with parentheses; the bad statement was caught only because a `rw` failed. No other statement in SAD1 has the pattern.
  - SA/Statement.lean parenthesises all its integrals (checked by grep).
  - Recommendation: add a lint for `∫ … , … + …` after a `*`.
- **L-5 (transport constant).** The text's loss is `(|1−2j|+1)b̄/14` for every j; Lean proves `|1−2j|·b̄/14` at j = 0, 1, which is stronger. The replay tree (U0) used the chain's constant, so this is not a deficit. The assembly unit must use the chain's (weaker) form, or show that the difference is absorbed.
- **L-6 (A₀ jets).** A₀ = Δ̄𝔞(U_ss − U_s) + Δ̄𝔟U_s² is smooth (`contDiff_dqA/B`). Its jets are not written out explicitly: the divergence form only needs `HasDerivAt (a r) (a (r+1))`, which iterated derivatives of a smooth function supply. Explicit bounds by the F1 sups need the integral form (`dqA_eq_integral`) and differentiation under ∫₀¹. That is part of the boxes (R-3), which are not done.

## 4. Not done (next units)

- Ξ₃, the third jet: it occurs in C_{j,j+1} and exists only off {ln 14, ln 28, ln 350, ln 700}. Its integrability is needed to instantiate `divForm_j_2`, `divForm_1_1`, `divForm_1_2` with `Cut.Xi*`.
- The `D[m,q]` polynomials.
- The level-j energy identity E′ = transport + Σ_i ∫T_j_i + forcing. Its pieces are all here (`EA_hasDerivAt`, `vA_hasDerivAt_t` / `zetaT_eq_pdx_pdt`, `u_equation`, `calG_decomp`, `divForm`, `transport_id`). Missing: the j-th s-derivative of the equation at level 1, and within-jets of V for the A-coefficient continuity at the closed ends.
- U6–U13: the base classes, Lemma L instances, the conversion lemma (G1 review first), ramp, outer, forcing bound, time integration, `SA_level_at SAlit 0/1`.
- Hypotheses still in force (design R-9): `SAHyp.slope`, `RampChart`, `SAHyp.interp`, `hjw`.

## 5. Records

- `L_LOG.md`: timestamps, and the `#print SA_level_at`.
- `tools/compile.sh`: lint, `lq.sh 4000`, and the log with sha256 at start and end.
- `tools/gen_divalg_lean.py` → `SAD1/DivAlg.lean` and `tools/gen_divalg.json` (args, input sha256, sympy checks).
- `logs/raw_*_{1..7,F}.log`; `snap/` + `SHA256SUMS` (8 Lean files and `gen_divalg.json`).

Regenerate with:
```
(ulimit -v 800000; nice -n 19 python3 -B tools/gen_divalg_lean.py)
```
