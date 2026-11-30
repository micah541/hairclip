# WP-11 report: the M1 obligations from BS (24 Nov 2026)

## Bottom line
- **Compiled, sorry-free, axiom-clean.** Six new light files in `CWFlow/Hairclip/` (repo
  /mnt/c/Users/micahw/agents/lean/CWFlow, nothing committed, no existing file edited). Each was linted
  (`heavy=[]`, ≤ 2885 MB) and compiled alone via `lq.sh … 4000` (rc=0). 18 `#guard_msgs in #print axioms`
  checks pass with `[propext, Classical.choice, Quot.sound]`. Text scan: no sorry/axiom/native_decide/
  implemented_by/maxHeartbeats/admit/unsafe/opaque.
- **Headline.** `M1.trappedL_of_BS` builds M1's `TrappedL` (EndgameCore) for the frame path of `Step3.BSData`.
  `M1.endgame_of_BS` then gives `endgame_core_hairclip`'s conclusions: T_f = T_max = T < ∞, T − t₁ ≤ 2.1e-17,
  |κ| ≥ 0.33 (T−t)^{-1/4}, and ∫κ² ds ≥ 2.24/λ. Both are conditional on the open hypotheses listed below.
- **Not independently reviewed.** The faithfulness check against the texts is still owed (AT).

## Files (snap/SHA256SUMS; logs/raw_<file>_<n>.log, last log = snapshot sha)
| file | lines | sha256 (16) | content |
|---|---|---|---|
| M1FrameLaw.lean | 372 | 6748f89e8e870f22 | (a)+(e): `ModLaw` (the modulation ODE on J=[τ₁,τ₁+D_m), derivatives within J), `frameOut_of_modLaw`, `frame_end_of_modLaw`, `ModLaw.physEnd_le`, `lam_decay`, `lam_small_of_top` |
| M1Angle.lean | 216 | d9535febf81a5e72 | `eq_cexp_integral` (angle = ∫ curvature), `eq_of_cexp_eq` (continuous-lift uniqueness), `Shrinker.k_neg`/`turning_neg`/`T_eq_exp`, `abs_arg_le`, `sub_le_two_pi_of_far` |
| M1TipArc.lean | 306 | 83f429a24eda839e | (b), general constants: `tipArc_of_GS` |
| M1Tip.lean | 139 | 4f034f00a1f395b5 | (b), numbers: `Hairclip.Num.TipS S`, `tipArc_hairclip`, `exists_far_of_GRay`, `tip_phys` |
| M1Regions.lean | 174 | 12dee04779c386a6 | (c) `FarCover`, `far_phys`; (d) `EnergyRegions`, `bendingEnergy_le_of_split`, `energy_of_regions` |
| M1Assemble.lean | 179 | 3eba7981adf99735 | `hairclipConsts`, `modLaw_of_BS`, `M1Inputs`, `trappedL_of_BS`, `endgame_of_BS` |

## What is proved (no hypotheses beyond the stated ones)
- **(a) Frame law.** Assume, on J, t′ = λ⁴, λ′ = −(¼−a)λ, ξ′ = −λb, λ > 0, |a| ≤ ā, |b| ≤ b̄ and 4ā < 1. Then the
  following hold in physical time, with λ(t), p(t) = ξ(t) defined through the inverse of t and T_f = sup_J t:
  - frameDom t₁ T_f = t(J), by the IVT;
  - λ > 0;
  - (1∓4ā)(t−s) ≶ λ(s)⁴ − λ(t)⁴;
  - ‖p(t)−p(s)‖ ≤ C_p(λ(s)−λ(t)) for every C_p ≥ b̄/(¼−ā), with no extra constant C;
  - p is on the axis, t₁ < T_f, and λ(τ) ≤ λ₁e^{−(¼−ā)(τ−τ₁)}.

  No derivative of an inverse function is needed: monotone combinations in τ do the work.
- **(e)** `Tf_le` follows from t(J) ⊆ [0, T_max). `frame_end`: if D_m = ∞, λ is not bounded below (proved); if
  D_m < ∞, the frame ends at T_max (hypothesis `P2cEnd`).
- **(b) Tip arc**, author_items Thm 9(b) proof, formalised. The angle of c′ along the chart is θ₁ + arg((1−ku)+iu′)
  up to a constant. Applying lift uniqueness to twice the angle difference removes the sign of θ′. k is even (from
  `Shrinker.sym`). Results:
  - turning ≥ 2|∫₀^{X₀}k| − 2c₂/(1−c₁) ≥ 6.782;
  - length ≤ 2X₀·1.00138 ≤ 20.53, by substitution (the paper's ℓ = 20.53, not 20.6);
  - |Γ| ≤ D + X₀ + c₁/k(0) + c₂X₀ ≤ 13.2.

  **b − a ≤ 2π is proved**, from one point of Γ at distance > 33.73. That point comes from member G's ray chart:
  |Γ(ϑ(Y_max))| ≥ Y_max = 700λ₁/λ ≥ 700. Constants are GS-2 typed (5.40e-4, 0.0410), as in `GS.of_improved`.
  The result is transferred to physical variables with WP-14's `curv_rescale`/`norm_deriv_rescale`.
- **(c) Far field.** Given `FarCover`, for |γ−ξ| ≥ 130λ: |κ| ≤ 3C_ray/|γ−ξ| + K_far. The distance comparison is
  proved: on the ray part |Γ| ≤ 1.5y + 65, so y ≥ |Γ|/3. This settles the "R ≈ 66" item of REVIEW_M1 §5; here R = 130.
- **(d) Energy.** `EnergyRegions` gives ∫κ²ds ≤ E_tip/δ + (C_rest/δ+K_far)²L₁ whenever λ ≥ δ. The proof uses
  periodicity of κ and |c′|, a shifted period, and splitting.

## Open hypotheses (arguments of `trappedL_of_BS` / `endgame_of_BS`)
1. `M1Inputs.lam_pos`, `.frame`: along the path, λ > 0 and the frame ODE `Step3.FrameLaw` hold (Proposition (P2′),
   U1_regularity_v44.tex:123,137–139) [hand].
2. `M1Inputs.Dm_pos`: the modulation interval is nonempty.
3. `M1Inputs.gs2`: GS-2 on J, `GSWith S Γ_τ θ₀ 60 5.40e-4 0.0410`. This is the strict improvement of member GS
   (GS_lemma_v44.tex:81–85), certified 5.3903e-4 and 0.040936 in fix15_review/c/GS_boot_v4c.json [hand+cert].
4. `M1Inputs.far`: `FarCover` at each τ, which contains:
   - a ray graph h on [Y₀,Y₁] with Y₀ ≥ 0 and |h′| ≤ ½;
   - the anchor |h(Y₀)| ≤ 65;
   - the covering (S4)+(S5): each point with |Γ| ≥ 130 is either on the ray part with |κ_Γ| ≤ C_ray/y (the
     (f,yf_y)→κ conversion, continuation_v44:68, from B2′, B3U(b), Z1), or has physical |κ| ≤ K_far = 0.3/(50λ₁)
     (Lemma O middle third, B4, Lemma O4 covering).

   C_ray is finite and not certified. [hand]
5. `M1Inputs.energy`: `EnergyRegions` at each τ: the tip arc carries ∫κ²ds ≤ E_tip/λ (from B1), the rest has
   |κ| ≤ C_rest/λ + K_far, and the length is L(t) ≤ L₁ (length decrease) (continuation_v44:89,94–97) [hand/P].
6. `hBS`: `Step3.Mem` (all members) at every τ ∈ J, i.e. BS on [τ₁, τ_mod) (WP-10/12). The proofs use only
   MemG (for the far point) and MemF2 (giving ā = b̄ = 1e-6).
7. `hin`: t(τ) < T_max on J (P2′).
8. `hP2c : P2cEnd`: if τ_mod < ∞ then T_f = T_max ((P2′)(c) plus closure of BS, bootstrap_v44:88,106).
9. `ht1 : 0 < t₁` and `hl1 : λ₁ ≤ 6.75e-5` (Num.Endgame `NLambdaOneUpper`).
10. `Hairclip.Num.TipS S`: |∫₀^{X₀}k| ≥ 3.4321, 0 ≤ X₀ ≤ 10.2491, k(0) ≥ 1.5398, D ≤ 2.5009, with @cert tags as in
    Numerics `Tip`. Kind (c); `X0_nonneg` is a new field, cited from X₀ ≈ 10.249.
11. Trivial sign conditions: 0 ≤ E_tip, C_rest, C_ray, K_far.

## Notes for R3 / WP-8/9 definitions (not redefined here)
- **N1. `GRayWith`'s tip chart is not GS's chart.** `GRayWith` carries its own `(u, θ)` with no bounds, so the
  anchor of the ray graph at the tip arc (|h(Y₀)| ≤ 65) cannot be derived from member G + GS: `GSUnique` needs
  GS° bounds on both charts. Suggestion: require the GS (or GS°) bounds on G's chart, or reuse the GS chart. Here the
  anchor is part of `FarCover`.
- **N2. `IsTipChart.θ_injOn` is injectivity in ℝ (the lift), not mod 2π.** So GS alone does not say "a proper
  sub-arc"; the text's "b − a ≤ 2π" reading is not in the definition. WP-11 does not need it: it is proved from
  G's far point.
- **N3. `Step3.FrameLaw` has no λ > 0**, and neither does `FramePt`. Positivity is taken as a separate hypothesis.
- **N4. `Num.Tip` (WP-13) has bare reals.** `Num.TipS S` (in M1Tip.lean, since Numerics.lean must not be edited)
  states the same four certified numbers about S, plus X₀ ≥ 0. It should be merged into Numerics, with
  `numerics_table.py` picking up the tags.
- **N5. `EndgameConstsL.abar` is "sup|a|"** (certified 2.14e-7). `hairclipConsts` uses ā = 1e-6 (member F2's typed
  bound), consistent with M1 v2 F-4. C_p = 1e-6/(¼−1e-6): the text's C b̄ has C = 1, since |ξ′| = λ|b| exactly.

## Caveats
- `norm_rhoChart_le` has an unused hypothesis `hc₁` (linter warning). Removing it would strengthen the lemma but
  forces recompiling 4 files, so it was left.
- No `XStatement.lean` (R5). WP-12 can import `M1Assemble` directly, since it is light.
- Owed: independent line-by-line review; nightly `lake build CWFlow.Hairclip.All` (no All file covers these yet).
