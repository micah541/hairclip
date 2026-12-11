# Z6P report: `b4Open_v2c_statement` PROVED (conditional on the far part of Z5)

Dec 9, 2026. Repo `/mnt/c/Users/micahw/hairclip`, HEAD `8043db9`. Four new untracked files in
`lean/CWFlow/Hairclip/Zone3V2/`, 957 lines. No existing file was edited and nothing was committed.

| file | content |
|---|---|
| Z6Jets.lean | `jets_comp`: the jets of `y ↦ Im c(ψ y)`, where ψ inverts Re c. `dx_graphFn_eq`: `dx h k τ x = Fk γ e L k (t, u)` for k = 1, 2, 3, at every closed point of the cylinder, with `a_k = ∂_u^k γ · ē`. The k = 2, 3 formulas are explicit (`h_xx = L(Im a₂ Re a₁ − Im a₁ Re a₂)/Re a₁³`, and similarly `h_xxx`), and `Re a₁ > 0` there. |
| Z6Unif.lean | `Gk`: the jets with the denominator clipped at c. `Gk_eq` (Gk = Fk when Re a₁ ≥ c), `cont_Gk`, `Gk_per`. `unif_periodic`: a function continuous on ℂ × (I × ℝ) and 2π-periodic in u is uniformly continuous on {‖e‖ = 1} × [a, b] × ℝ. |
| Z6Member.lean | `member_jets_close`: for one graph arc on `[t₁, t]` whose slope is ≤ ¼ at time T, with explicit constants (minimum speed m; modulus ρ for Re a₁ (< m/4) and for Gk (< ε); and δ ≤ ρ with ‖γ(s,u) − γ(T,u)‖ < mρ/8): `|∂ₓᵏh(s,x) − ∂ₓᵏh(T,x)| ≤ ε` for s ∈ [T, T+δ], x ∈ [−X, X], k = 1, 2, 3. |
| Z6Open.lean | **`b4Open_v2c_statement`**: the v2b text with `hϑc : ContinuousOn B.ϑ (U1P.regionV B.τ₁ σ yG0 B.Ymax)` inserted after `PathData` (R_LNZ Z4-1). `Z6.dx_eq_of_arcs`, `Z6.oApriori_open`, `Z6.t_mono`, and **`b4Open_v2c_of_far : h6GeomFar_v2_statement → b4Open_v2c_statement`**. The module docstring marks `b4Open_v2_statement` (v2b) and the v2b Z4/closure chain as superseded (R_LNZ Z4-2). |

## The proof
1. **Strict bounds at σ.** `memB4_closure_v2c_Z4 Cone.h6GeomCone_v2_holds hZ5f …` is applied at σ. Its window
   `[t₁, t(σ)] ⊆ I` comes from `t` being monotone: FrameLaw gives t′ = λ⁴ ≥ 0 on [τ₁, σ] (from PathData) and on [σ, ρ].
   The bounds are cone (0.163, 0.07074, 0.07549) and far (0.08756, 0.1315, 0.1662).
2. **One family, uniform over all centres (`oApriori_open`).** One δ > 0 is chosen before the centre.
   - Its ingredients are the minimum speed (`Gauge.exists_min_speed` on [t₁, t(ρ)]) and moduli from `unif_periodic`
     for Re a₁, G₁, G₂, G₃ and γ. These depend only on the axis e (unit circle), L, and [t₁, t(ρ)]. They do not depend
     on the origin z₀ or on the arc.
   - For t′ ∈ [T, T+δ] and each member, the arc on [t₁, t′] comes from `OGraph`, i.e. from MemReg(τ).
   - On [t₁, T] that arc is identified with the OBounds arc by `Glue.monoArc_eq` (`dx_eq_of_arcs`), so the strict
     bounds hold for cylinder times ≤ s_T.
   - For later times, `member_jets_close` is applied with ε = 1/50. Slope and curvature move by ≤ ε. The L² term moves
     by ≤ ε√(2X) ≤ 3ε, by Minkowski (`Z4.l2_mink`).
   - Margins: cone 0.183 ≤ ¼, 0.0907 ≤ 0.18, 0.1355 ≤ 0.18; far 0.1076 ≤ ¼, 0.1515 ≤ 0.3, 0.2262 ≤ 0.3.
3. **Core of the member lemma (mathematics).**
   - Re a₁ ≥ m/2 on J(T), from slope ≤ ¼. It is ≥ m/4 on the ρ/2-neighbourhood, by the modulus.
   - The arc ends cannot move outward by more than ρ/2. If they did, the IVT on the end gives a first time s* at which
     the end sits at up(T)+ρ/2. There ξ(s*,·) = XL, while the MVT gives ξ(T,·) ≥ XL + (m/4)(ρ/2), and
     |ξ(s*) − ξ(T)| < mρ/8. Contradiction.
   - The roots over x at times s and T are ρ/2-close, by the MVT.
   - Then Re a₁(s,u) ≥ m/4, so Gk = Fk at both points, and the modulus finishes.
4. **Eventually in 𝓝[≥] σ.** τ ∈ [σ, ρ] (MemReg gives the arcs) and t(τ) < t(σ) + min(δ_c, δ_f), by continuity of t
   at σ (`FrameLaw.t_deriv`). Monotonicity gives t(σ) ≤ t(τ) ≤ t(ρ).

## Checks
- Final in-order rebuild of the 4 files with `lq_hc.sh`: all rc=0. Logs are `final/final_Z6*.log`; each file takes
  25–40 s.
- Token scan (sorry/admit/axiom/native_decide/implemented_by/maxHeartbeats): 0 hits.
- `#guard_msgs` axiom guards give `[propext, Classical.choice, Quot.sound]` for `dx_graphFn_eq`,
  `member_jets_close`, `Z6.oApriori_open` and `b4Open_v2c_of_far`.
- Warnings: only 2 unused simp args in Z6Jets.lean:119 (harmless).
- Hashes: `SOURCES_SHA256.txt`.
- No new numeric literals and no Python pre-check: the only numbers are ε = 1/50 and `norm_num` margins against the
  committed literals.

## Notes for the review and the glue
- **Remaining hypothesis:** `h6GeomFar_v2_statement` (Z5CP, in parallel). Once it is proved,
  `b4Open_v2c_of_far Z5c.holds : b4Open_v2c_statement`.
- **What the proof uses:**
  - from Z6's premises: IsCDF, the window [t₁, t(ρ)] ⊆ I, `PathData σ` (only `.frame`, `.le` and the closure's needs),
    FrameLaw on [σ, ρ], and MemReg on [σ, ρ] (only its `OMembersAt` part);
  - all other premises only through `memB4_closure_v2c_Z4`;
  - `λ > 0` on [σ, ρ] is not used, since λ⁴ ≥ 0 regardless.
- **Glue at `late_open`:** discharge `hϑc` with `hϑc_bsCanon` from `BS σ`. `PathData`, `StripReg` and `UFine` still
  have no producers (R_LNZ §4 item 4).
- **Records:**
  - The v2b `b4Open_v2_statement` remains unproved and is now superseded. This is recorded in the Z6Open docstring;
    Statements.lean is not edited.
  - Z6Open.lean is not yet in an aggregator (All*). Add it when the far part lands.
