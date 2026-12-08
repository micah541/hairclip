import CWFlow.Hairclip.U1P.U1CStatement

/-!
# M2 (Flux2): certified outer-ramp constants (`Flux2Consts`, `flux2Consts_hair`)

Constants from `flux2_cert.json`, `flux2_data.json`, and `flux2_coef.json`
(`s1spec/writeup/lemmaU/bulk/fix13_v37chain/flux/out/`), all SHA-256 pinned in `FINAL_manifest_v39.json` and
`FINAL_manifest_v38.json`.

The structure `Flux2Consts` packages the constants needed by `Flux2.Flux2` to prove `EIS.I3p` and the flux fields
of `Cells.TrajHyp`; `flux2Consts_hair` instantiates them with `@cert`-checked rational literals.
-/

open Set

noncomputable section

namespace CWFlow.Hairclip.Flux2

/-- Certified constants of the Flux lemma v2 (`flux2_lemma_v44.tex` Lemmas `F:lem:data`, `F:lem:flux`). -/
structure Flux2Consts where
  lam1 : ℝ
  lam2 : ℝ
  x3 : ℝ
  d110 : ℝ
  a3 : ℝ
  N0bar : ℝ
  N1bar : ℝ
  N2bar : ℝ
  W57 : ℝ
  n3c : ℝ
  n3s : ℝ
  n4c : ℝ
  n4s : ℝ
  sig2c : ℝ
  sig2s : ℝ
  K0bar : ℝ
  Dpt : ℝ
  Xpt : ℝ
  K2pt : ℝ
  Cpp : ℝ
  Spp : ℝ
  s : ℝ
  Cp : ℝ
  Sp : ℝ

/-- Extract the `U1P.Phi2C` parameter record for `phi2`. -/
def Flux2Consts.toPhi2C (FC : Flux2Consts) : U1P.Phi2C where
  lam1 := FC.lam1
  lam2 := FC.lam2
  x3 := FC.x3
  d110 := FC.d110
  N2bar := FC.N2bar
  a3 := FC.a3

namespace HairLit

/-- `N̄₀` (`flux2_lemma_v44.tex:78`).
  @cert file=s1spec/writeup/lemmaU/bulk/fix13_v37chain/flux/out/flux2_data.json key=res.Nbar.0.up raw=1.9924875552003486e-11 lit=1.99249e-11 dir=up kind=c -/
def N0bar : ℝ := 1.99249e-11

/-- `N̄₁` (`flux2_lemma_v44.tex:78`).
  @cert file=s1spec/writeup/lemmaU/bulk/fix13_v37chain/flux/out/flux2_data.json key=res.Nbar.1.up raw=3.2574538046865e-12 lit=3.25746e-12 dir=up kind=c -/
def N1bar : ℝ := 3.25746e-12

/-- `N̄₂` (`flux2_lemma_v44.tex:78`).
  @cert file=s1spec/writeup/lemmaU/bulk/fix13_v37chain/flux/out/flux2_data.json key=res.Nbar.2.up raw=1.4618486560460038e-12 lit=1.46185e-12 dir=up kind=c -/
def N2bar : ℝ := 1.46185e-12

/-- `W(57)` (`flux2_lemma_v44.tex:68`).
  @cert file=s1spec/writeup/lemmaU/bulk/fix13_v37chain/flux/out/flux2_coef.json key=res.W57.up raw=1.340304797627754e-18 lit=1.3403048e-18 dir=up kind=c -/
def W57 : ℝ := 1.3403048e-18

/-- `d₁₁₀` on `OR` (`flux2_lemma_v44.tex:64`).
  @cert file=s1spec/writeup/lemmaU/bulk/fix13_v37chain/flux/out/flux2_coef.json key=res.d110.up raw=0.4114236342720689 lit=0.411424 dir=up kind=c -/
def d110 : ℝ := 0.411424

/-- `x₃ = 4 z₁ j̄ + d₀₁₀ + d₁₁₀ s₁` (`flux2_lemma_v44.tex:108`).
  @cert file=s1spec/writeup/lemmaU/bulk/fix13_v37chain/flux/out/flux2_coef.json key=res.x3.up raw=2.9311635416560433 lit=2.93117 dir=up kind=c -/
def x3 : ℝ := 2.93117

/-- `𝔞₃ = sup_OR |coeff of g‴ in D₂v|` (`flux2_lemma_v44.tex:107`).
  @cert file=s1spec/writeup/lemmaU/bulk/fix13_v37chain/flux/out/flux2_coef.json key=res.frak_a.3.up raw=4.433172754879619 lit=4.43318 dir=up kind=c -/
def a3 : ℝ := 4.43318

/-- `n₃c` in `∫_I N₃² ≤ n₃c + n₃s T` (`flux2_data.json`).
  @cert file=s1spec/writeup/lemmaU/bulk/fix13_v37chain/flux/out/flux2_data.json key=res.n3c.up raw=2.1171259337875863e-23 lit=2.11713e-23 dir=up kind=c -/
def n3c : ℝ := 2.11713e-23

/-- `n₃s` in `∫_I N₃² ≤ n₃c + n₃s T` (`flux2_data.json`).
  @cert file=s1spec/writeup/lemmaU/bulk/fix13_v37chain/flux/out/flux2_data.json key=res.n3s.up raw=3.7661321545459015e-25 lit=3.76614e-25 dir=up kind=c -/
def n3s : ℝ := 3.76614e-25

/-- `n₄c` in `∫_I N₄² ≤ n₄c + n₄s T` (`flux2_data.json`).
  @cert file=s1spec/writeup/lemmaU/bulk/fix13_v37chain/flux/out/flux2_data.json key=res.n4c.up raw=4.92679908241968e-21 lit=4.92680e-21 dir=up kind=c -/
def n4c : ℝ := 4.92680e-21

/-- `n₄s` in `∫_I N₄² ≤ n₄c + n₄s T` (`flux2_data.json`).
  @cert file=s1spec/writeup/lemmaU/bulk/fix13_v37chain/flux/out/flux2_data.json key=res.n4s.up raw=1.1341819708721039e-23 lit=1.13419e-23 dir=up kind=c -/
def n4s : ℝ := 1.13419e-23

/-- `σ₂c` in `∫_I s₂² ≤ σ₂c + σ₂s T` (`flux2_data.json`).
  @cert file=s1spec/writeup/lemmaU/bulk/fix13_v37chain/flux/out/flux2_data.json key=res.sig2c.up raw=1.9945445754627132e-08 lit=1.99455e-8 dir=up kind=c -/
def sig2c : ℝ := 1.99455e-8

/-- `σ₂s` in `∫_I s₂² ≤ σ₂c + σ₂s T` (`flux2_data.json`).
  @cert file=s1spec/writeup/lemmaU/bulk/fix13_v37chain/flux/out/flux2_data.json key=res.sig2s.up raw=0.0012632331238346005 lit=1.26324e-3 dir=up kind=c -/
def sig2s : ℝ := 1.26324e-3

/-- `K̄₀`, pointwise level-0 outer-ramp bound (`flux2_lemma_v44.tex:103`).
  @cert file=s1spec/writeup/lemmaU/bulk/fix13_v37chain/flux/out/flux2_cert.json key=res.K0bar.up raw=3.409771795978392e-21 lit=3.40978e-21 dir=up kind=c -/
def K0bar : ℝ := 3.40978e-21

/-- `𝔇̄_pt` (`flux2_lemma_v44.tex:107`).
  @cert file=s1spec/writeup/lemmaU/bulk/fix13_v37chain/flux/out/flux2_cert.json key=res.D_pt.up raw=2.542219095269472e-10 lit=2.54222e-10 dir=up kind=c -/
def Dpt : ℝ := 2.54222e-10

/-- `𝔛̄_pt` (`flux2_lemma_v44.tex:108`).
  @cert file=s1spec/writeup/lemmaU/bulk/fix13_v37chain/flux/out/flux2_cert.json key=res.X_pt.up raw=2.730264681613367e-10 lit=2.73027e-10 dir=up kind=c -/
def Xpt : ℝ := 2.73027e-10

/-- `K₂^pt`, level-2 pointwise part (`flux2_lemma_v44.tex:110`).
  @cert file=s1spec/writeup/lemmaU/bulk/fix13_v37chain/flux/out/flux2_cert.json key=res.K2pt.up raw=1.3899542588746363e-19 lit=1.38996e-19 dir=up kind=c -/
def K2pt : ℝ := 1.38996e-19

/-- `C″` in `∫_I φ₂ ≤ C″ + S″ T` (`flux2_lemma_v44.tex:111`).
  @cert file=s1spec/writeup/lemmaU/bulk/fix13_v37chain/flux/out/flux2_cert.json key=res.Cpp.up raw=1.1049551611993277e-20 lit=1.10496e-20 dir=up kind=c -/
def Cpp : ℝ := 1.10496e-20

/-- `S″` in `∫_I φ₂ ≤ C″ + S″ T` (`flux2_lemma_v44.tex:111`).
  @cert file=s1spec/writeup/lemmaU/bulk/fix13_v37chain/flux/out/flux2_cert.json key=res.Spp.up raw=4.395923830378607e-23 lit=4.39593e-23 dir=up kind=c -/
def Spp : ℝ := 4.39593e-23

/-- Flux slack `s = F₀ − μ K̄₀ − μ ε_I K₂^pt` (lower bound, `flux2_lemma_v44.tex:113–114`).
  @cert file=s1spec/writeup/lemmaU/bulk/fix13_v37chain/flux/out/flux2_cert.json key=res.slack_s.dn raw=1.0390766672995984e-21 lit=1.03907e-21 dir=down kind=c -/
def slackS : ℝ := 1.03907e-21

/-- `C′ = μ ε_I C″` (`flux2_lemma_v44.tex:114`).
  @cert file=s1spec/writeup/lemmaU/bulk/fix13_v37chain/flux/out/flux2_cert.json key=res.Cp.up raw=2.6518923868783874e-26 lit=2.65191e-26 dir=up kind=c -/
def Cp : ℝ := 2.65191e-26

/-- `S′ = μ ε_I S″` (`flux2_lemma_v44.tex:114`).
  @cert file=s1spec/writeup/lemmaU/bulk/fix13_v37chain/flux/out/flux2_cert.json key=res.Sp.up raw=1.055021719290866e-28 lit=1.05503e-28 dir=up kind=c -/
def Sp : ℝ := 1.05503e-28

end HairLit

/-- Certified constants of Flux lemma v2 for the hairclip chain (`fix13_v37chain/flux/out`). -/
def flux2Consts_hair : Flux2Consts where
  lam1 := 1
  lam2 := 1
  x3 := HairLit.x3
  d110 := HairLit.d110
  a3 := HairLit.a3
  N0bar := HairLit.N0bar
  N1bar := HairLit.N1bar
  N2bar := HairLit.N2bar
  W57 := HairLit.W57
  n3c := HairLit.n3c
  n3s := HairLit.n3s
  n4c := HairLit.n4c
  n4s := HairLit.n4s
  sig2c := HairLit.sig2c
  sig2s := HairLit.sig2s
  K0bar := HairLit.K0bar
  Dpt := HairLit.Dpt
  Xpt := HairLit.Xpt
  K2pt := HairLit.K2pt
  Cpp := HairLit.Cpp
  Spp := 4.395953e-23 -- covers 6-sig-fig product of HairLit inputs (≤ 4.395953e-23) with muL * epsI * Spp ≤ HairLit.Sp
  s := HairLit.slackS
  Cp := HairLit.Cp
  Sp := HairLit.Sp

end CWFlow.Hairclip.Flux2
