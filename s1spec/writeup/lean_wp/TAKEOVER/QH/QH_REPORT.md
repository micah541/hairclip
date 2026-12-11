# QH report: true-quantity definitions of the NumUHair fields, `QLink`, `QHair`, and Ĝ/Y_next/footw/W33/K in Lean

Dec 10, 2026. Repo `/mnt/c/Users/micahw/hairclip` (HEAD 8043db9). Nothing committed; `Spec.lean`, `NumUHair*.lean`, `LaunchDefs.lean` not edited.
Compiles only via `hc_tools/lq_hc.sh` (1 thread, autoImplicit=false). No sorry/admit/axiom/native_decide/implemented_by/maxHeartbeats.
Guards: `[propext, Classical.choice, Quot.sound]`.

## Verdict
- **All 136 meaning fields except `outer_0..2` now have a Lean true-quantity definition and a link conjunct.**
  - 97 new fields, plus the 36 launch fields through the existing `LaunchLink` (U12).
  - `outer_0..2` are **stopped as ambiguous** (see "Stop" below).
- **The closed-arithmetic intermediates are Lean theorems, not fields.** This covers Ĝ ×6, Y_next ×3, footw ×2, W₃₃, K_jk ×10, c₂₂₃ and c₃₃.
- **Float sanity check** (dense grids, not a certificate): all 97 definitions sit at or below their literals. Max ratio 1.0 (Γ₁(Θ) = 4 in float); tight fields agree to 1e-5–1e-9.
- **Symbolic replay** of the export's Ĝ pipeline reproduces the export enclosures to 1e-30 relative. Where η′_max or sup|χ′| enter, the gap is 1e-10–1e-11, from their rational upper bounds. All 12 outputs are ≤ their literals.

## New files (`lean/CWFlow/Hairclip/LemmaU/`, untracked; hashes in `TAKEOVER/QH/SOURCES_SHA256.txt`)

| file | lines | content | compile |
|---|---|---|---|
| QHDefs.lean | ~300 | kernels, domains, `T_*` true quantities, `supOn`/`PwLe` and their lemmas, domain nonemptiness, BddAbove for the compact sups (A-coef, C_A^D), `kFa0_le_one` | 25 s |
| QHLink.lean (generated) | 706 | `QLink Q`, `QHair`, `SweepCert`, `numUHair_QHair`, `sweepCert_of_numUHair`, `NumUCanon`, `numUCanon_iff`, 61 `T_*_le`, `qlink_Fa_0_{base,ramp}_QHair` | 25 s |
| QHFold.lean | 85 | `Kf_jk Q`, `c223f`, `c33f` (fold of `notes.K_fold`), with `Kf_jk_le`/`c223f_le`/`c33f_le` from `NumUHair Q` | 55 s |
| QHGhat.lean (generated) | ~2080 | `PE` language (+, ×, nonneg rational constants), `PE.eval_mono` / `eval_nonneg` (proved once), 726-node DAG, `E_Ghat_jk`, `E_Ynext_j`, `E_footw_j`, `E_W33`, exact values at `xLit` bottom-up, `*_le_lit` for all 12, `etap_le`, `chip_le` | 190 s (first), 35 s (final sequential) |

Generators (`TAKEOVER/QH/tools/`): `gen_qhlink.py` and `gen_ghat_pe.py`. Each double run is byte-identical (`gen1_*` = `gen2_*`).

Final sequential compile log: `compile_seq_final.log`.

## Design
1. **Supremum fields.** True quantity: `supOn k D = sSup (k '' D)` for an explicit kernel and domain.
   - Several domains are unbounded: all centres `w ≥ 0`, and `s ≥ ln 28` for the weight constants.
   - So the link is **pointwise**: `PwLe k D field := ∀ p ∈ D, k p ≤ field`. It implies `BddAbove` and `supOn ≤ field` (`T_*_le`).
   - It can never be satisfied by a junk `sSup` value.
   - It is what the consumers use.
2. **Closed forms** are plain expressions:
   - `T_D28phi28`, `T_phi28`, `T_ell1_lo`;
   - `T_qD`, with a `Summable` conjunct;
   - `T_Delta_in j`, with exact `Profile.cdU`;
   - `T_deltaU j`;
   - `T_int_W_em2s`, with an `Integrable` conjunct;
   - `T_exp_0p6`, `T_U1at y`, `T_pU1_3795`.
3. **Derivatives.**
   - `iteratedDeriv` of the smooth weights.
   - η is the polynomial extension `uS((s−ln28)/ln2)`, which equals η on the ramp and gives the script's one-sided derivatives (`tpoly`).
   - The A-coefficients are `LemmaO.coefA/coefB`, the same coefficients as `SA.slopeG`.
   - The forcing Φ is `coefA(U)(p²−p)U + coefB(U)p²U²`, i.e. `slopeG` at `V = U₁`. This equals the script's rational function.
4. **Kraw/Kz.** The kernel is `Σ_{(m,c)∈comps} c|rem_m| + Y|ρ̂|`, with the **literal comps** (`NumUHairComps`) and `Y = lit_Ynext_j` for the diagonal entries.
   - The domain is the script box: s ∈ [ln28, ln56], w ≥ 0, g ∈ [3e5, 6.4e5].
   - The production g = 361147 is a point of the box.
5. **Canonical record.**
   - `QHair` = the literal record.
   - `NumUHair QHair` ⇔ `SweepCert`: the meaning fields hold by `le_rfl`; only the 8 sweep facts remain.
   - **`NumUCanon := NumUHair QHair ∧ QLink QHair`** is the Prop to substitute for Spec's free `NumU`.
   - ⚠ **Do not use `NumU := NumUHair QHair` alone.** It is true by `le_rfl` up to the sweeps, so it carries none of the meaning-field certificate content. That content is `QLink QHair`.
   - `launch_holds` (U12) already takes `LaunchLink Q` separately; `QLink.launch` supplies it.
6. **Ĝ route.**
   - Every output is `PE.eval x E` with `E` built from + and × with nonnegative constants.
   - So `PE.eval_mono` gives: true inputs (Fa/Fb base sups, Γ, κ̃, κ̃₂, η′_max = (15/8)/ln2, sup|χ′| = (15/8)/ℓ₁) ≤ `xLit` (field literals and the rational bounds) ⟹ value ≤ value at `xLit` ≤ `lit_*`.
   - `etap_le` uses `Real.log_two_gt_d9`. `chip_le` needs `0.4054651 ≤ ℓ₁`, which is the field `ell1_lo`, route [L].
   - The DAG fixes the exact formula that unit U7 must derive. The input order is in `PE.inputNames`.

## Link conjuncts and proof routes
[C] = certificate premise (export B&B / acb.integral); [L] = closed form, provable in Lean. Per-field statements, paper/script lines and routes are in the QLink docstrings and in `gen1_QHLink.lean.routes.json`.

| group | definition (paper; script) | route |
|---|---|---|
| Γ₁(Θ), Γ₁..₃(Θφ), κ̃, κ̃₂ (6) | sup over s ≥ ln28, s_ρ ≥ ln56 of \|Θ′/Θ\|, \|(Θφ)^(m)/Θφ\|, \|Ξ′/Ξ\|, (Ξ″/Ξ)₊ (LU:118, 139, 295–298; GW:22–91) | [C]. Lean is possible via the P_k(p,q) identities, but large |
| D(28)φ(28), φ(28), ℓ₁ ≥ (3) | closed forms (LU:93–94, 261; EXP:181–183) | [L] exp/log bounds |
| Fa/Fb k=0..8 base/ramp (36) | sup_{\|f\|≤M} \|a^(k)\|, \|b^(k)\| (LU:295, 320; GG:41–56) | [C]; Fa_0 ×2 **proved here** for QHair |
| L_max | sup \|Ξ′/Ξ\| on the ramp at g = gU (LU:329; gate_core:177) | [C] |
| R_ratio | sup Ξ(s₁)/Ξ(s₂) (LU:235, 329) | [L] from the L_max conjunct (mean value on ln Ξ) and exp(3.43119 ln2) ≤ 10.7868; the float value is 5.73 (loose literal) |
| C_eta | sup \|Lηη′+η′²+ηη″\| (LU:331; GK:87) | [C] |
| Kraw ×9, Kz ×11 | kernel above (LU:320–326; GK:132–139, EXP:287–306) | [C] for the B&B. **Separate Lean obligation (unit U8):** true coefficient (tables × ramp A-sup fields, `GK:coef_arrays/coef_Z`) ≤ each comps literal, then monotonicity of the kernel in the comps |
| C_A^D | sup_{[28,350]} c2Fun 56 (LU:153; GP:94) | [C] |
| q^D (+ summability) | D(350)φ(350) Σ W(σ₀+iℓ₁)/wminU (LU:153; GP:97–101) | [C]; Lean feasible. Uses wminU = 0.73492, as the script and the consumer do |
| Δ^in_j ×3 | p^{2j} c_δU² ∫ W D φ e^{2ps} (LU:153; GP:104–107) | [C] |
| δU_j ×3 | (p^j c_δU 56^p)² ln2, exact c_δU (LU:261) | [L]: `cdU_le`, rpow bound, log 2 |
| ∫W e^{−2σ} (+ integrability) | (LU:275, 359; GP:61–66) | value [C]; integrability [L] |
| e^{0.6} | (LU:275) | [L] |
| c′_j ×3 | sup_{0<U≤0.1} \|(D−4)^j(D−2)(D−3)Φ\|/U, D = pU d/dU (LU:275, 359; GP:170–200) | [C]; plus a Lean derivative-calculus obligation (cpF j = rational function) |
| U₁ at windows ×15, pU₁(379.5) | cU α₁ y^p (LU:379, 250, 303) | [L] rpow bounds |
| launch c₂, c₃ ×36 | U12 `LaunchLink` | [C] |

**Proved here:**
- Ĝ ×6, Y_next ×3, footw ×2 and W₃₃ ≤ literals, at `xLit`, plus monotonicity;
- K_jk ×10 and c₂₂₃ from `NumUHair Q`;
- c₃₃ from `NumUHair Q` and a W₃₃ bound;
- Fa_0_base/ramp at QHair.

**Rooms at xLit:**
- tightest: Ĝ₂₂, Ĝ₂₁ and W₃₃ at about 2e-10 relative (literals are 9 or 12 digits);
- Y_next ×1.00001 / ×1.00005 / ×1.0088;
- footw ×1.00018 / ×1.00015.

## Stop: ambiguous fields
**`outer_0`, `outer_1`, `outer_2` (Δ_j).** These are not meaning fields. Each is a closed formula, `u_export.py:385–394` = LU:337–357:

`Δ_j = q·253⁻⁴·sup(Dφ)[Σ K^o_jk N²_k + g^(222)_j C₂₂₂ + g^(223)_j C₂₂₃ + ⅓W₃₃ C_ξ C₂₂₂ + footw^out_j N²₂]·D(253)φ(253) + Δ^{R,b}_j`

The formula is over:
- the gate's outer-ramp B&B enclosures `K^o`, `Kz^o` and `C_ξ`. These are **not exported** and have no comps. The outer kernel also takes φ as a ball, not as a function;
- the zone-III pad data N², b_z and Z1R. These are hypotheses of Prop. U (D5a), not certified numbers;
- mixed g conventions: sup(Dφ) at g = 6e5, D(253)φ(253) at gU.

A faithful true quantity needs, first, the outer kernels exported as fields with comps (the same form as `kerK` with χ = 1 − S on r ∈ [253, 379.5]λ₁), and then Δ_j re-derived as a Lean theorem like Ĝ. **Not linked; the main session should decide** (recommended: a small export addendum `outer_K` with comps, then a QH-style fold).

## Notes / findings
- `UHairTrue` is not instantiated by a record of `sSup` values (`QTrue`), on purpose. Junk `sSup` on the unbounded domains would make `NumUHair QTrue` vacuous. The pointwise `QLink QHair` is the certificate form.
- Kraw/Kz are defined with the **literal** comps (as certified). The true-coefficient ≤ literal step belongs to the consumer unit U8. It cannot be a field, because the true coefficients are closed arithmetic over the ramp A-sup fields.
- `ell1_lo` is a lower-bound field. Its link is `Q.ell1_lo ≤ ℓ₁` (reversed), and `chip_le` consumes it.
- No meaning ambiguity was found in the 97 linked fields. The float check confirms each definition against its literal, including the w-box, the g-range, the one-sided η derivatives and the wminU convention in q^D.

## Records (`TAKEOVER/QH/`)
- `LOG.md`
- `tools/{gen_qhlink.py, gen_ghat_pe.py, float_check_qh.py}`
- `gen{1,2}_QHLink.lean`, `gen{1,2}_QHGhat.lean`, `gen1_QHLink.lean.routes.json`, `QHGhat_values.json` (exact-vs-export cross-check)
- `float_check_qh.{txt,json}`, `compile_seq_final.log`, `SOURCES_SHA256.txt`

## Open
1. `outer_0..2` (above).
2. The [L] links (about 25 closed forms), R_ratio from L_max, and the integrability/summability conjuncts.
3. U8: true comps ≤ literal comps. U7: derive the base terms in exactly the `E_Ghat_*` DAG form, with `x = true inputs`.
4. Aggregator and lake build (QH files not in any All*.lean); pin u_export (manifest v40).
