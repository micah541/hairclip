# A2 report: improve's `.b1c` member (all 12 `qB1c` rows ≤ 0.9), plus `ModHyp2`/`.f2` at τ₁ (Dec 9 2026)

**Status: DONE.** Three new files in `lean/CWFlow/Hairclip/Glue/`, each compiled with `lq_hc.sh`, rc=0, no messages.
No sorry/admit/axiom/native_decide/implemented_by/maxHeartbeats; every `#guard_msgs` axiom check is
`[propext, Classical.choice, Quot.sound]`. No existing file edited; nothing committed.

| file | lines | sha256 | compile |
|---|---|---|---|
| B1cPeak.lean | 252 | 48683eea8013bb33… | 35 s |
| B1cPeakCanon.lean | 97 | 626f68f60e79c9f0… | 25–85 s |
| ModHypRep.lean | 278 | f48662a52bcfa6c8… | 30 s |

## Gate (Python, exact `Fraction`, before coding) — `A2/gate/a2_gate.py`, `out/a2_gate.json`
ALL PASS (40 rows). Ratios relative to 0.9 × row bound. Tightest: peak box `B ≤ 1.679e-5` 0.99964 (exact, used
only through `nlinarith`), `W₁ ≤ 9.5e-7` 0.9894, `|w|` on [34.25,60] 0.8778 (0.3950 vs 0.45), strip `w″` 0.8588
(certified wR2), `|w′|` on [34.25,60] 0.8506 (0.015311 vs 0.018). Final row ratios (vs bound): IR 0.7485 (A1),
[0,8] ≤ 0.48 (sset1 4.33e-5), [0,34.25] 0.034, [34.25,60] |w| 0.790, |w′| 0.766, [16.25,31.25] 0.116,
strip 0.773, α rows 0.6/0.15/0.3, shape rows ~0. No row failed.

## Lean results
**`B1cPeak.qB1c_le_09_rep`** (one state, representative form, any τ incl. τ₁): from `NumEIW`, `SigmaTipBox`, a
regular rep `w̄` (`EIReg`, `E02Tip`, `w̄ = w(τ)` on [−60,60]), `Λ ≤ peak²`, `|α| ≤ α₁`, and
`|wD1 w(τ)| ≤ 0.0153 + 1.1e-5` on [34.25,60]  ⇒  `qB1c ≤ 0.9`. Routes: ramp box `rampBox_of_Lam` (rows d1≤34.25,
d2a, strip, w(34.25)), `be0` bound + MVT (w60, d1 ≥ 34.25), `Sall34` at peak (w34), `E02S.regSups` with new peak
norm boxes `peak_norms` (tip [0,8]), A1 `b1c_ir_rep` (IR), `shapeRhoSq` via `Λ`. Bookkeeping `qB1c_le_09_of_rows`.

**`B1cPeak.qB1c_le_09_bsCanon_at` / `improve_b1c_bsCanon`** (`bsCanon`): exactly the `.b1c` index of
`improve_statement` — `∀ σ < τmod, BS σ → ∀ τ ∈ [τ₁,σ], bsQ .b1c τ ≤ bsC' K .b1c` — for every σ incl. σ = τ₁.
Rep from `Traj.hrep_bsCanon` (member GS + `P τ ∈ 𝒪`; no U1ConclX needed), `Λ ≤ peak²` from B1(b) + `LbarPeakK K τ₁`,
`|α| ≤ α₁` from B1(a) + `K.alphaBar ≤ α₁`, the [34.25,60] derivative from `Traj.be0_window_bsOfMod` at r = 1
(members on [τ₁,τ]: GS, G, B1(c).α, B2′ f0/s0, (F2) for Ymax ≥ 700). Non-circular: only members at level c are used.
Premises: `IsCDF`, `SymAbout`, `SigmaTipBox`, `NumEIW`, `Num.TipS`, `ArmRampS`, `ArmCoreS`, `hτm`, `hsol`, and on K:
`LbarPeakK K τ₁`, `K.alphaBar ≤ α₁`. **`ModHypRep.improve_b1c_bsCanon_A15`**: K = `bsConsts A15.table τ₁ K₀`, both
K-premises discharged (`lbarPeak_A15`, `abar_A15_le_alpha1`).

**ModHyp2 at τ₁ (feasible, done)** — `ModHypRep.modHyp2_rep`: at any τ ≥ τ₁ on the path (incl. τ₁, where w̄ is the
hand-off/wAt representative), `∃ w̄, EIReg ∧ E02Tip ∧ w̄ = w(τ) on [−60,60] ∧ ModM.ModHyp2 … (P τ).α (𝒜₀,−𝒜₁,𝒜₂)(P τ) w̄`.
Same field list as `Traj.modHyp2_wSl`, with `exists_regular_wAt` instead of the window slice; premises: flow,
`SigmaTipBox`, `hsol`, fixed numbers `E02Num`, `NumSpectral`, `ModHairNum2`, hand-off `hP`, `H`, and `MemOthers`,
`Jet810` at τ. `jet810_of_peak` derives `Jet810` from `Λ ≤ peak²` (region [8,12], K ≤ 992.5, ≤ 2e-4, gate rows J810),
so **`modSharp_at`** needs only `MemOthers`, `Λ ≤ peak²`, `|α| ≤ α₁` at τ, and gives `|𝒜₂| ≤ β̄`, `|a|,|b| ≤ ā`.
Bonus: **`improve_f2_bsCanon` / `_A15`** = the `.f2` index of `improve_statement` for every σ incl. τ₁ (closes A1's
σ = τ₁ limit for `.f2`).

## Notes / limits
- `improve` still open for `.b2core`, `.b2E`, `.b3bc` (tracks A3/A4/U).
- Certificate-type premises used (unchanged, already on the endgame list): `Num.TipS`, `ArmRampS`, `ArmCoreS` (via
  `be0_of_s0`), `NumEIW`, `E02Num`, `NumSpectral`, `ModHairNum2`.
- The rep-level `B1cPeak` premise `hbe` is the r = 1 `be0` output; with the tighter `Be0` (0.0153) it also holds.
- Records: `TAKEOVER/A2/LOG.md`, gate `TAKEOVER/A2/gate/`.
