import CWFlow.Hairclip.Flux2.Flux2

/-!
# Flux lemma v2: re-chosen outer-ramp constants (`flux2Consts_hairR`)

TAKEOVER gate PF (`s1spec/writeup/lean_wp/TAKEOVER/GATES/GATES_REPORT.md` §B, `out/flux_gate.json`,
`out/flux_cross.json`): six committed node literals of `Flux2/Consts.lean` (`N0bar`, `N1bar`, `n3c`, `n4c`,
`sig2c`, `K0bar`, `Dpt`, `Xpt`) lie below the Lean-shaped replay of the flux data (6-digit outward inputs, the Lean
`C0₂ = 116.3593`, `C1₂ = 0.2605999`). This file gives the re-chosen set: every node literal dominates the replay of
all three `K₀` variants (wide, cert6, hairK), and `Flux2Arith flux2Consts_hairR` holds (`flux2Arith_hairR`,
exact rationals; `2C′ ≤ twoC` room `3.02e-5`, window inflation used `8.3e-6` of the `3.98e-5` budget).
`x3`, `d110`, `a3`, `W57` are the committed `HairLit` literals (certified, unchanged).

`Flux2/Consts.lean` (`flux2Consts_hair`) and the generic `Flux2.NumFlux2` are left unchanged. `NumFlux2.k0_le` and
`k2_le` are FALSE for general `w` (GATES §C); nothing here asserts or uses `NumFlux2`.
-/

noncomputable section

namespace CWFlow.Hairclip.Flux2

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.EIS CWFlow.Hairclip.Cells

namespace HairLitR

/-- `N̄₀` (`flux2_lemma_v44.tex:78`); Lean-shaped replay (wide `K₀` variant, which dominates `cert6`, `hairK`: `flux_cross.json`).
  @cert file=s1spec/writeup/lean_wp/TAKEOVER/GATES/out/flux_gate.json key=replay.N0bar raw=1.992491883959e-11 lit=1.9925e-11 dir=up kind=c -/
def N0bar : ℝ := 1.9925e-11

/-- `N̄₁` (`flux2_lemma_v44.tex:78`); Lean-shaped replay (wide `K₀` variant, which dominates `cert6`, `hairK`: `flux_cross.json`).
  @cert file=s1spec/writeup/lean_wp/TAKEOVER/GATES/out/flux_gate.json key=replay.N1bar raw=3.257465494208e-12 lit=3.25747e-12 dir=up kind=c -/
def N1bar : ℝ := 3.25747e-12

/-- `N̄₂` (`flux2_lemma_v44.tex:78`); Lean-shaped replay (wide `K₀` variant, which dominates `cert6`, `hairK`: `flux_cross.json`).
  @cert file=s1spec/writeup/lean_wp/TAKEOVER/GATES/out/flux_gate.json key=replay.N2bar raw=1.461849470629e-12 lit=1.46185e-12 dir=up kind=c -/
def N2bar : ℝ := 1.46185e-12

/-- `n₃c` in `∫_I N₃² ≤ n₃c + n₃s T`; Lean-shaped replay (wide `K₀` variant, which dominates `cert6`, `hairK`: `flux_cross.json`).
  @cert file=s1spec/writeup/lean_wp/TAKEOVER/GATES/out/flux_gate.json key=replay.n3c raw=2.117243377963e-23 lit=2.11725e-23 dir=up kind=c -/
def n3c : ℝ := 2.11725e-23

/-- `n₃s` in `∫_I N₃² ≤ n₃c + n₃s T`; Lean-shaped replay (wide `K₀` variant, which dominates `cert6`, `hairK`: `flux_cross.json`).
  @cert file=s1spec/writeup/lean_wp/TAKEOVER/GATES/out/flux_gate.json key=replay.n3s raw=3.766136119836e-25 lit=3.76614e-25 dir=up kind=c -/
def n3s : ℝ := 3.76614e-25

/-- `n₄c` in `∫_I N₄² ≤ n₄c + n₄s T` (fixed point with the chosen `σ₂` literals inside `L4`); Lean-shaped replay (wide `K₀` variant, which dominates `cert6`, `hairK`: `flux_cross.json`).
  @cert file=s1spec/writeup/lean_wp/TAKEOVER/GATES/out/flux_gate.json key=replay.n4c raw=4.926803922523e-21 lit=4.92681e-21 dir=up kind=c -/
def n4c : ℝ := 4.92681e-21

/-- `n₄s` in `∫_I N₄² ≤ n₄c + n₄s T`; Lean-shaped replay (wide `K₀` variant, which dominates `cert6`, `hairK`: `flux_cross.json`).
  @cert file=s1spec/writeup/lean_wp/TAKEOVER/GATES/out/flux_gate.json key=replay.n4s raw=1.134182119733e-23 lit=1.13419e-23 dir=up kind=c -/
def n4s : ℝ := 1.13419e-23

/-- `σ₂c` in `∫_I s₂² ≤ σ₂c + σ₂s T`; Lean-shaped replay (wide `K₀` variant, which dominates `cert6`, `hairK`: `flux_cross.json`).
  @cert file=s1spec/writeup/lean_wp/TAKEOVER/GATES/out/flux_gate.json key=replay.sig2c raw=1.994656325816e-08 lit=1.99466e-8 dir=up kind=c -/
def sig2c : ℝ := 1.99466e-8

/-- `σ₂s` in `∫_I s₂² ≤ σ₂c + σ₂s T`; Lean-shaped replay (wide `K₀` variant, which dominates `cert6`, `hairK`: `flux_cross.json`).
  @cert file=s1spec/writeup/lean_wp/TAKEOVER/GATES/out/flux_gate.json key=replay.sig2s raw=1.263233826922e-03 lit=0.00126324 dir=up kind=c -/
def sig2s : ℝ := 0.00126324

/-- `K̄₀`, pointwise level-0 outer-ramp bound (`flux2_lemma_v44.tex:103`); Lean-shaped replay (wide `K₀` variant, which dominates `cert6`, `hairK`: `flux_cross.json`).
  @cert file=s1spec/writeup/lean_wp/TAKEOVER/GATES/out/flux_gate.json key=replay.K0bar raw=3.409815482804e-21 lit=3.40982e-21 dir=up kind=c -/
def K0bar : ℝ := 3.40982e-21

/-- `𝔇̄_pt` (`flux2_lemma_v44.tex:107`); Lean-shaped replay (wide `K₀` variant, which dominates `cert6`, `hairK`: `flux_cross.json`).
  @cert file=s1spec/writeup/lean_wp/TAKEOVER/GATES/out/flux_gate.json key=replay.Dpt raw=2.542246297340e-10 lit=2.54225e-10 dir=up kind=c -/
def Dpt : ℝ := 2.54225e-10

/-- `𝔛̄_pt` (`flux2_lemma_v44.tex:108`); Lean-shaped replay (wide `K₀` variant, which dominates `cert6`, `hairK`: `flux_cross.json`).
  @cert file=s1spec/writeup/lean_wp/TAKEOVER/GATES/out/flux_gate.json key=replay.Xpt raw=2.730288751742e-10 lit=2.73029e-10 dir=up kind=c -/
def Xpt : ℝ := 2.73029e-10

/-- `K₂^pt` (`flux2_lemma_v44.tex:110`); closed arithmetic: `Dpt·Xpt + Dpt²/2 + Xpt²/2 ≤ K2pt` (`Flux2Arith`). -/
def K2pt : ℝ := 1.38999e-19

/-- `C″` in `∫_I φ₂ ≤ C″ + S″ T` (`flux2_lemma_v44.tex:111`); closed arithmetic in `Flux2Arith`. -/
def Cpp : ℝ := 1.104965e-20

/-- `S″` in `∫_I φ₂ ≤ C″ + S″ T`; closed arithmetic in `Flux2Arith` (unchanged). -/
def Spp : ℝ := 4.395953e-23

/-- `C′ ≥ μ ε_I C″` (`flux2_lemma_v44.tex:114`); closed arithmetic in `Flux2Arith`. -/
def Cp : ℝ := 2.65192e-26

/-- `S′ ≥ μ ε_I S″`; closed arithmetic in `Flux2Arith` (unchanged). -/
def Sp : ℝ := 1.05503e-28

/-- flux slack `s ≤ F₀ − μ K̄₀ − μ ε_I K₂^pt` (`flux2_lemma_v44.tex:113–114`); closed arithmetic in `Flux2Arith` (unchanged). -/
def slackS : ℝ := 1.03907e-21

end HairLitR

/-- Re-chosen certified constants of the Flux lemma v2 (TAKEOVER gate PF). -/
def flux2Consts_hairR : Flux2Consts where
  lam1 := 1
  lam2 := 1
  x3 := HairLit.x3
  d110 := HairLit.d110
  a3 := HairLit.a3
  N0bar := HairLitR.N0bar
  N1bar := HairLitR.N1bar
  N2bar := HairLitR.N2bar
  W57 := HairLit.W57
  n3c := HairLitR.n3c
  n3s := HairLitR.n3s
  n4c := HairLitR.n4c
  n4s := HairLitR.n4s
  sig2c := HairLitR.sig2c
  sig2s := HairLitR.sig2s
  K0bar := HairLitR.K0bar
  Dpt := HairLitR.Dpt
  Xpt := HairLitR.Xpt
  K2pt := HairLitR.K2pt
  Cpp := HairLitR.Cpp
  Spp := HairLitR.Spp
  s := HairLitR.slackS
  Cp := HairLitR.Cp
  Sp := HairLitR.Sp

/-- Closed arithmetic holds at `flux2Consts_hairR` (`norm_num`, exact rationals). -/
theorem flux2Arith_hairR : Flux2Arith flux2Consts_hairR := by
  unfold Flux2Arith flux2Consts_hairR
  simp only [muL, epsI, EIS.eiC]
  norm_num [HairLit.W57, HairLit.d110, HairLit.x3, HairLit.a3, HairLitR.N0bar, HairLitR.N1bar,
    HairLitR.N2bar, HairLitR.n3c, HairLitR.n3s, HairLitR.n4c, HairLitR.n4s, HairLitR.sig2c, HairLitR.sig2s,
    HairLitR.K0bar, HairLitR.Dpt, HairLitR.Xpt, HairLitR.K2pt, HairLitR.Cpp, HairLitR.Spp, HairLitR.slackS,
    HairLitR.Cp, HairLitR.Sp, Cells.AEq.twoC]

/-- info: 'CWFlow.Hairclip.Flux2.flux2Arith_hairR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms flux2Arith_hairR

end CWFlow.Hairclip.Flux2
