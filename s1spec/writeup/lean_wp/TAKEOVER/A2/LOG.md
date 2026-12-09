# A2 log (Track A2: improve's `.b1c` member, all qB1c rows ≤ 0.9) — Dec 9 2026

- Read LU_SCOPE §2.3, A1_REPORT, G_ELL_REPORT, Glue/BootstrapInst.lean (qB1c, bsC' .b1c = 0.9), Glue/TipBoxNum,
  TipBoxLam, ModSharp, ModSharpCanon, TipRay/RampBoxDefs, RampSupNum, RampBoxFeed, CanonBox, CanonBS, Crude
  (`be0_of_s0`), Traj/BeBoxInduction (`be0_window_bsOfMod`), Traj/JetInduction (`hrep_bsCanon`), Traj/StateBoxes,
  Traj/ModState (`modHyp2_wSl`), ModM/NlPairGam (`ModHyp2`), Glue/GS2Boot (`LbarPeakK`).
- Route per row (12 rows of qB1c, target ratio 0.9):
  R1 |α|/2.5e-4, R8 /1e-3, R9 /5e-4: |α| ≤ α₁ = 1.5e-4.
  R2 IR [10.25,16.25]: A1 `b1c_ir_rep` (G_ELL cert, ratio 0.7485).
  R3 [16.25,60] |w′|/0.02: x ≤ 34.25 ramp box wR1; x ≥ 34.25 `be0_of_s0` r=1 (0.0153+1.1e-5).
  R4 [0,34.25] |w|/0.02: Sall34 at the peak (sset0 ≤ 1e-4 for K ≤ 30300, S0sV ≤ 1e-4+3139.22·1.8769e-7).
  R5 [34.25,60] |w|/0.5: wR0 + 25.75·(0.0153+1.1e-5) (MVT on the representative).
  R6 [0,8] max/1e-4: regSups (K ≤ 57) with peak norm boxes A ≤ peak, B ≤ 1.679e-5, W1 ≤ 9.5e-7.
  R7 [16.25,31.25] max/0.01: ramp box wR0, wR1.
  R10/R11 shapeRhoSq 0/1 /1e-6: A² ≤ peak², W1² ≤ (9.5e-7)².
  R12 strip [xChi0,xChi1] max(w,w′,w″)/0.02: ramp box (wR2 = 0.01546).
- New numerals not previously certified with room: peak norm boxes, R6 sset at K≤57, R4 combination, R5 sum, R3 split.
  -> exact-rational gate gate/a2_gate.py first.
- Gate a2_gate.py (exact Fractions, watch.sh nice 19 / 800 MB): ALL PASS (40 rows incl. J810 + MS rows added
  later). Tightest new: B box 0.99964 (exact), W1 box 0.9894, R5 0.8778 (=0.395/0.45), R12 0.8588, R3b 0.8506 (all
  relative to 0.9×bound). sha a2_gate.py caf7c240…, out/a2_gate.json 8359fee0….
- Glue/B1cPeak.lean: first version (one big theorem) hit the 200000-heartbeat limit + `abs_add` unknown; split into
  `qB1c_le_09_of_rows` (bookkeeping) + row lemmas (`rep_eqs`, `sall34_peak`, `w60_row`, `sset_tip_le`,
  `peak_norms`); implicit `x` of `rep_eqs` needed `(x := x)`. rc=0, 35–40 s, no warnings.
- Glue/B1cPeakCanon.lean: rc=0 first try (85 s). Rep at every τ via `Traj.hrep_bsCanon` (MemGS + OMod), so σ = τ₁
  works without U1ConclX; `be0_window_bsOfMod` at r = 1 for the [34.25,60] derivative.
- Glue/ModHypRep.lean: ModHyp2 at the representative at any τ ≥ τ₁ (`modHyp2_rep`), Jet810 from the peak
  (`jet810_of_peak`, region [8,12], K ≤ 992.5, ≤ 2e-4), modSharp at τ without window chart, `.f2` of improve, A15
  specialisations. One fix (`![..] 4` not reduced by simp only → `simp [regLo]` equalities). rc=0, 30 s.
- Token scan clean on all three; all #guard_msgs give [propext, Classical.choice, Quot.sound].
- sha256: B1cPeak 48683eea…, B1cPeakCanon 626f68f6…, ModHypRep f48662a5….
