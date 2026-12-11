# LU_M2 report: units M2 (v-equation), M3 (forcing), M10 (box) of LU_PLAN

Dec 10, 2026. All files NEW under `lean/CWFlow/Hairclip/LemmaU/`, compiled one at a time via `lq_hc.sh`
(1 thread), rc=0, no sorry/admit/axiom/native_decide/maxHeartbeats, 19 axiom guards = [propext, Classical.choice,
Quot.sound]. Light imports only (Prelude closure + existing LemmaU/SAD1/Toolkit). Not aggregated, not committed.
Hashes: `SOURCES_SHA256.txt`. Full `#check`/`#print` of every statement: `statements.txt` (from `M2Print.lean`, a
print-only file, not for aggregation). 1548 lines.

## Files and main statements

| file | content |
|---|---|
| `VEqJets.lean` | generic: `VJ.hasDerivAt_iteratedDeriv_slice` (∂_τ ∂_s^j F = ∂_s^j ∂_τ F on an open set where F is C^∞), `VJ.pT_pS` (mixed partials) |
| `VEq.lean` | `U1s` (U₁ in s at scale λ(τ)), `U1s_eq` (= C_τ e^{ps}), `iteratedDeriv_U1s` (p^k U₁), `slopeG_U1s` (G(U₁)=Φ(U₁)), `Rhat`, `vRHS`, **`v_equation`** |
| `VEqZ.lean` | `A2U/A1U/A0U`, **`calG_decompU`**, `AU_contDiffOn`, `vRHS_eq_coef`, `RgnU`, `rgnU_mem_nhds`, `SlopeOn`, `vRHS_contDiffAt`, **`zT_hasDerivAt`**, `zT_of_inputs` |
| `Forcing.lean` | D=pU d/dU calculus, **`Rhat_jet`**, `cpF_odd`, `cpF_abs_le`, `Rhat_jet_abs_le` |
| `ForcingNorm.lean` | `PsiU_le_W`, `WU_mul_exp_le`, `phiForc`, `PhiForc`, **`forc_wl2_le`**, `lam_le_exp`, `int_lam_pow_le`, **`forc_time_le`**, **`forc_pair_le`**, `U1s_abs_le` (≤ 9/100), `U1s_abs_le_ramp` (≤ 1/80) |
| `UBox.lean` | `UBox` (the box 𝓑 of LU:102), **`uBox`** (whole support), `uBox_core`, `uBox_zone12`, `uBox_zone3`, `uBox_zone3_Z1R` |

Key statements (abridged; exact text in `statements.txt`):

* `v_equation`: `0<λ₁, 0<λ(τ), FrameLaw B τ`, `Vsl B τ` C^∞ on an open `I ∋ s`, `SlopeEqAt a b cθ F τ s` ⟹
  `HasDerivAt (t ↦ B.v t (eˢ)) (vRHS B cθ τ s) τ`, `vRHS = −c z₁ − e^{−4s} L[G(V) − G(U₁)] + R̂`,
  `R̂ = b cθ e^{−s} pU₁ − e^{−4s} L G(U₁)`, `c = SA.D1.cOf a b cθ s = ¼ − a − b cθ e^{−s}`.
* `zT_hasDerivAt`: `lamPos_input, frame_input, smooth_input, SlopeOn B σ cθ` ⟹ for all j, τ ∈ (τ₁,σ),
  s ∈ (ln 28, ln(379.5λ₁/λ(τ))): `HasDerivAt (t ↦ sDer j (B.v t) s) (iteratedDeriv j (vRHS B cθ τ) s) τ`.
  `zT_of_inputs`: the same from `UInputs` (∃ cθ, |cθ| ≤ 1).
* `calG_decompU`: `G(V) − G(U₁) = A2U z₂ + A1U z₁ + A0U z₀` (V C^∞ on open I ∋ s).
* `Rhat_jet`: `∂_s^j R̂ = b cθ p (p−1)^j e^{−s} U₁ − e^{−4s} cpF_j(U₁)` (`cpF` = `NumUHair.cpF`, the function of `QLink.cprime_j`).
* `forc_wl2_le`: `‖∂_s^j R̂‖_{Ψ,[ln28,b]} ≤ phiForc b̄ c' U_m DP IW E6 (λ/ρ)` under `|b| ≤ b̄`, `|cθ| ≤ 1`,
  `PwLe (kCprime j) (0,1/10] c'`, `|U₁| ≤ U_m ≤ 1/10`, `T_D28phi28 ≤ DP`, `W e^{−2σ}` integrable, `T_int_W_em2s ≤ IW`,
  `e^{3/5} ≤ E6` — exactly the QLink conjuncts `cprime_j`, `D28phi28`, `int_W_integrable`, `int_W_em2s`, `exp_0p6`.
* `forc_time_le`: `∫_{t₀}^{τ} phiForc SA.abar … (λ(t)/ρ) dt ≤ PhiForc cp Um DP IW E6 (ρ/λ(t₀))`; `PhiForc` is
  `replay_v2.py:95–98` `Phi_exact` verbatim (b̄ = SA.abar, c⁻ = ¼ − SA.abar, U_m → 9/100).
* `forc_pair_le`: `|∫ Ψ z_j ∂_s^jR̂| ≤ √𝔈_j · ‖∂_s^jR̂‖_Ψ` (Step 0 pairing).
* `uBox`: `BS σ`, `UInputs B K σ`, `K.Bh 1 ≤ 5.64998e-4 ∧ K.Bh 2 ≤ 0.370787` ⟹ for τ ∈ [τ₁,σ], 28 ≤ y,
  λy ≤ 379.5λ₁: `|f| ≤ 0.15, |y f_y| ≤ 0.52, |z₀| ≤ 0.16, |z₁| ≤ 0.534, |U₁| ≤ 9/100`.
  Refinements: core [28,60]: `|f| ≤ 0.11, |z₀| ≤ 0.0154, |z₁| ≤ 0.534`, `|U₁| ≤ 1/80` on y ≤ 56; zones I/II:
  `|z₁| ≤ S₁(2B̂) ≤ 0.29` (Lemma W covering with B3U(a)); zone III: Z1 values, `|z₁| ≤ 0.508289` with `QLink QHair`.

## Coefficient list for G-K

`COEFF_LIST.md` + `tools/gk_coeff_list.py` + `out/gk_coeff_list.json` (exact `d_s^r A_i`, r ≤ 3). Checks C1–C6 all
PASS: calG identity; difference quotients; Faà di Bruno structure of `A(2,r)`; Leibniz structure of `A(1,r)` and
`A(0,r)` identical to `g_ghat.build_At`; numeric integral representation of the `dq` jets (max rel err 7e-31).

## Flags (mismatches / points for review — no statement was bent)

1. **G-K structural point (A₀ jets).** The chain's `A(0,r)` uses Faà di Bruno of `a'`, `b'` at the jets of `V`
   (`faa(IFA, q, 1)`). This is a valid majorant of `d^q dqA(U₁,V)` only through `dqA = ∫₀¹ a'(W_t)dt` (Lean has
   `SA.D1.Coef.dqA_eq_integral`), with `|dW_t| ≤ max(p|U|,|V₁|) ≤ M₁` (needs `pU_max ≤ M₁`, true) and
   `|d^kW_t| ≤ p^k|U| + |z_k|`. M5/M6a must take this route (or re-prove the same majorant); a direct bound of the
   rational function would not reproduce the chain's numbers. Recorded in COEFF_LIST.md.
2. **Text Step 9 (LU:359) wording.** The text writes `β_s ∂_s^{j+1}U₁`; the exact jet of the b-part is
   `b cθ p (p−1)^j e^{−s}U₁` (Lean `Rhat_jet`). The bound `b̄pU_max` used by text and replay holds for both
   (`|p−1| ≤ 1`); text round only.
3. **Inner-ramp fold uses z₀ sup 0.11** (u_export l.317 `SUPLq[0] = 0.11`), while the Lean box gives the sharper
   `|z₀| ≤ 0.0154` on [28,60] — consistent (0.0154 ≤ 0.11); and the base box `z₀ ≤ 0.16` holds everywhere.
4. **U₁ sign.** `α(τ₁)` may be negative; all Lean bounds use |U₁|; `cpF_abs_le` uses oddness of Φ (proved) to
   extend the certificate on (0, 1/10] to |U| ≤ 1/10. The QOuterConsumer `z1_abs_le_pad` needs `0 ≤ pU₁`; `UBox`
   avoids it (uses |pU₁| ≤ pU₁(379.5) from |α(τ₁)| ≤ α₁).
5. `uBox_zone12` needs the certified `B̂` (premise `K.Bh 1 ≤ 5.64998e-4 ∧ K.Bh 2 ≤ 0.370787`, holds at hairK);
   the z₁ bound there is 0.29, well below 0.534 (text 0.28593/0.28735).
6. `BoxSpec`/`ForcSpec` of PU-S are not known to this unit: `UBox`/`uBox*`, `phiForc`/`PhiForc`/`forc_*` are stated
   in their own terms; PU-S/M8 needs a thin bridge (or should adopt these names).
7. Not done here (by design, other units): Leibniz expansion of `∂_s^j vRHS` with DivAlg tables and the energy
   identity (M4b); time continuity of `∂_τz_j` on rectangles (M4b uses `zT_hasDerivAt` + `VJ` tools).
