# LN (Lemma N -> SAHypT.outer for bsCanon) log

## Dec 9 — read-in
- Target: `SAHypT.outer : ∀ τ ∈ [τ₁,σ], ∀ k : Fin 3, outerL2 (B.vA τ) k ≤ N2 k` at `N2 = SA.N2supR` (A3 `saHypT_bsCanon`;
  `hairK_leaf` needs `N2 ≤ N2supR`).
- Paper LU:392–399: split O=[350,700] at r = 253λ₁; inner part (s-length ≤ ln2) covered by two launched windows,
  `∫win z_k² ≤ 2B̂_k/w_min` (B3U(a), β=2), `z^A = z + ∂^k δU`, `|∂^k δU| ≤ p^k c_δU 700^p`; zone-III part = n^III (D5a, Z2/Z3).
- Reuse: `LemmaU.window_energy_le`, `regularity_of_smooth`, `lemma_dU`, `deltaU_exp`, `Glue.smooth_input_bsOfMod`,
  A3 window facts (`lam_pos_win`, `lam_le_win`, `ab_bsCanon`, `alphaMod_bsCanon`, …). MemB3Ua at τ = `(hBS τ hτ).2.2.1.2`.

## Dec 9 — gate (gate/ln_gate.py, gate/ln_pad.py; arb 256 bit; runs ~1 s, < 50 MB, nice 19; no watchdog needed in practice)
- N2supR literals are the 17-digit outward roundings of Lemma N at B̂_new with EXACT w_min = W(0) and exact c_δU
  (bhat101 retune.py). Room literal − formula: 9.4e-19 / 2.4e-19 / 4.5e-18 (abs).
- Lean `wminU = 0.73492` route FAILS at N2supR: −5.8e-11 / −6.7e-9 / −4.4e-6 (abs). => Lean proof must use the exact
  window minimum `wExU = (e^{-6/5}(1+16/81)+1)^{-1}` (= WU 0).
- With wExU and the exact Lean `cdU`: zone-III budget `nIIIneed_k := N2supR_k − inner_k` exceeds the certified n^III_k
  by only 9.4e-19 / 2.4e-19 / 4.5e-18. Lemma N itself is fine; the D5a producer of the zone-III premise has ~zero room.
- ln_pad.py: the leaf literals (EhdispR, hairK.C0/C1) tolerate a uniform raise of N2supR by ≤ ~1e-6 rel (fails at 1e-5
  via C1_0, C1_1); single-component max 9.7e-6 / 3.3e-6 / 1.1e-5. A padded N2supR would need new LeafR proofs.
- Decision (within scope): state the zone-III part as an explicit premise with the exact number `nIIIneed k` (Lean def),
  so the conclusion is exactly `≤ N2supR k`. Flag the room issue in the report.

## Dec 9 — Lean
- Glue/LemmaNCore.lean (475 lines): wExU = W(0) exact, WU_ge_wEx, window_energy_le_w, sDer_vA_eq (z^A = z + ∂δU via
  iteratedDeriv_add), window_vA_le (weighted AM–GM, optimal t; no Cauchy–Schwarz), cover2 (two windows), launched_of_window
  (IVT for late centres), lemmaN_at (generic). rc=0, no messages, 4 guards.
- Glue/LemmaNCanon.lean (168 lines): BhLit, nIIIneed, nIIIneed_nonneg (crude), outer_bsCanon. rc=0, no messages, 2 guards.
- Compile fixes: ambiguous `LemmaU.cdU` (two namespaces) -> fully qualified names in Canon.
- Token scan clean; hashes SOURCES_SHA256.txt; copies snap/. Nothing committed, no existing file edited.
