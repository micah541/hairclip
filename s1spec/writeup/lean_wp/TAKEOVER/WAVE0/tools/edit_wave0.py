#!/usr/bin/env python3
"""WAVE0 batch E-A: exact-string edits of LemmaU/{B3bcStrict,Spec,Closure}.lean and Glue/BootstrapInst.lean.
usage: edit_wave0.py <root containing LemmaU/ and Glue/>   (each old string must occur exactly as counted)"""
import sys, os
root = sys.argv[1]
def ed(path, pairs):
    p = os.path.join(root, path); s = open(p, encoding='utf-8').read()
    for old, new, n in pairs:
        c = s.count(old)
        assert c == n, (path, old[:60], c, n)
        s = s.replace(old, new)
    open(p, 'w', encoding='utf-8').write(s)
OLD_BH = "(hBh : K.Bh 0 ≤ 4.8735e-6 ∧ K.Bh 1 ≤ 5.5941e-4 ∧ K.Bh 2 ≤ 0.36712)"
NEW_BH = "(hBh : K.Bh 0 ≤ 4.92217e-6 ∧ K.Bh 1 ≤ 5.64998e-4 ∧ K.Bh 2 ≤ 0.370787)"
ed('LemmaU/B3bcStrict.lean', [
 ("""* Uniform `B̂ = (4.8735e-6, 5.5941e-4, 0.36712)` alone: `S₀(B̂) ≈ 0.01259`, `S₁(B̂) ≈ 0.20218`. At
  `r → 253 λ₁`, `p U₁ + S₁ ≈ 1.0246·0.056774 + 0.20218 = 0.26035`, i.e. ratio **0.5007** for `|y f_y|/0.52`
  (the `|f|/0.15` ratio is `0.4624`). So **0.48 is not reachable with the uniform crude bound alone**; with the
  Lean bounds used here we prove ratio `0.51` (`b3bc_strict_crude`).
* With U-fine (`B̂^fine = (4.8722e-6, 2.6267e-4, 0.025848)` on the centres `[150, 168.67] λ₁`, whose windows""",
  """* Uniform `B̂ = (4.92217e-6, 5.64998e-4, 0.370787)` alone (re-tune bhat101: `B̂ = 1.01 · B̂_cert`,
  `s1spec/step3nl_v4c_lemmaU_bhat101/RETUNE_REPORT.md`; before: `(4.8735e-6, 5.5941e-4, 0.36712)`, true ratio
  `≈ 0.5007`): with the Lean bounds `S₀ ≤ 0.0128`, `S₁ ≤ 0.204196` we prove ratio `0.52` (`b3bc_strict_crude`;
  `0.51` fails: `p·0.06 + 0.204196 = 0.265672 > 0.51·0.52`). So **0.48 is not reachable with the uniform crude
  bound alone**.
* With U-fine (certified `B̂^fine = (4.87165e-6, 2.62614e-4, 0.02582)`; the hypotheses below allow any
  `Bf ≤ (4.8722e-6, 2.6267e-4, 0.025848)`) on the centres `[150, 168.67] λ₁`, whose windows""", 1),
 ("/-- Numeric: `S₀(B) ≤ 0.0128`, `S₁(B) ≤ 0.2035` for `0 ≤ B ≤ B̂ = (4.8735e-6, 5.5941e-4, 0.36712)`. -/",
  "/-- Numeric: `S₀(B) ≤ 0.0128`, `S₁(B) ≤ 0.204196` for `0 ≤ B ≤ B̂ = (4.92217e-6, 5.64998e-4, 0.370787)`\n(re-tune bhat101). -/", 1),
 ("""    (hB0 : Bc 0 ≤ 4.8735e-6) (hB1 : Bc 1 ≤ 5.5941e-4) (hB2 : Bc 2 ≤ 0.36712) :
    S0U Bc ≤ 0.0128 ∧ S1U Bc ≤ 0.2035 := by""",
  """    (hB0 : Bc 0 ≤ 4.92217e-6) (hB1 : Bc 1 ≤ 5.64998e-4) (hB2 : Bc 2 ≤ 0.370787) :
    S0U Bc ≤ 0.0128 ∧ S1U Bc ≤ 0.204196 := by""", 1),
 ("(m := 5.222e-5)", "(m := 5.27354e-5)", 1),
 ("(m := 0.014331)", "(m := 0.014474)", 1),
 ("/-- Numeric: `S₀(B) ≤ 0.0109`, `S₁(B) ≤ 0.0905` for `0 ≤ B ≤ B̂^fine = (4.8722e-6, 2.6267e-4, 0.025848)`. -/",
  "/-- Numeric: `S₀(B) ≤ 0.0109`, `S₁(B) ≤ 0.0905` for `0 ≤ B ≤ (4.8722e-6, 2.6267e-4, 0.025848)`; this covers the\ncertified `B̂^fine = (4.87165e-6, 2.62614e-4, 0.02582)` (`BhFine`, `Bfine`). -/", 1),
 ("""(`≤ B̂^fine` on `[150, 168.67] λ₁`). The numeric premises on `K.Bh` and `Bf` are the certified values
(`BSMembers.lean:65`, `Bfine` in `LemmaU/Closure.lean:34`; `numbers_A_v44.tex`). -/""",
  """(`≤ B̂^fine` on `[150, 168.67] λ₁`). The numeric premises on `K.Bh` and `Bf` are the certified values
(`K.Bh ≤ B̂ = 1.01 · B̂_cert`, re-tune bhat101; `Bf ≤ (4.8722e-6, 2.6267e-4, 0.025848)`, which covers the certified
`BhFine`/`Bfine = (4.87165e-6, 2.62614e-4, 0.02582)`). -/""", 1),
 (OLD_BH, NEW_BH, 3),
 ("""/-- **Uniform U-crude alone** (no U-fine): ratio `0.51`. (The true worst ratio of this route is `≈ 0.5007`,
`|y f_y|` at `r → r_χ λ₁`; `0.48` is not reachable from the uniform `B̂` alone.) -/""",
  """/-- **Uniform U-crude alone** (no U-fine): ratio `0.52` at the re-tuned `B̂` (`0.51` fails after the re-tune:
`p·0.06 + 0.204196 = 0.265672 > 0.2652`; `0.48` is not reachable from the uniform `B̂` alone). -/""", 1),
 ("      |B.f τ y| ≤ 0.51 * 0.15 ∧ |B.fD τ y| ≤ 0.51 * 0.52 ∧ |B.v τ y| ≤ 0.51 * 0.16 := by",
  "      |B.f τ y| ≤ 0.52 * 0.15 ∧ |B.fD τ y| ≤ 0.52 * 0.52 ∧ |B.v τ y| ≤ 0.52 * 0.16 := by", 1),
 ("  exact b3bc_strict_of_energy (r := 0.51) h1 hl hle hτ hlamc hα hE hEc hv hint",
  "  exact b3bc_strict_of_energy (r := 0.52) h1 hl hle hτ hlamc hα hE hEc hv hint", 1),
 ("""/-- **The `.b3bc` component of `improve_statement`**: `Q .b3bc τ = qB3bc B τ ≤ 0.48 = c' .b3bc`. -/""",
  """/-- **The `.b3bc` component of `improve_statement`, sharp form**: `Q .b3bc τ = qB3bc B τ ≤ 0.48` (below
`c' .b3bc = 0.52`, see `b3bc_improve_of_uCrude`). -/""", 1),
 ("""    Glue.bsQ S Ds B .b3bc τ ≤ Glue.bsC' K .b3bc := by
  have H := b3bc_strict_048 h1 hl hle hτ hlamc hα hBh hBf hE hEf hv hint""",
  """    Glue.bsQ S Ds B .b3bc τ ≤ 0.48 := by
  have H := b3bc_strict_048 h1 hl hle hτ hlamc hα hBh hBf hE hEf hv hint""", 1),
 ("""/-- info: 'CWFlow.Hairclip.Step3.LemmaU.qB3bc_le_048' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms qB3bc_le_048
""",
  """/-- info: 'CWFlow.Hairclip.Step3.LemmaU.qB3bc_le_048' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms qB3bc_le_048

/-- info: 'CWFlow.Hairclip.Step3.LemmaU.qB3bc_le_052' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms qB3bc_le_052
""", 1),
])
# insert qB3bc_le_052 before the guard block (after qB3bc_le_048's proof)
p = os.path.join(root, 'LemmaU/B3bcStrict.lean'); s = open(p, encoding='utf-8').read()
anchor = "\n/-- info: 'CWFlow.Hairclip.Step3.LemmaU.b3bc_strict_of_energy' depends on axioms"
assert s.count(anchor) == 1
NEWTHM = '''
/-- **The `.b3bc` component of `improve_statement` from U-crude alone**: `Q .b3bc τ = qB3bc B τ ≤ 0.52 = c' .b3bc`
(`b3bc_strict_crude`; no U-fine premise). -/
theorem qB3bc_le_052 {S : Shrinker} {Ds : SlowData} {B : BSData} {K : BSConsts} {τ : ℝ}
    (h1 : 0 < B.lam1) (hl : 0 < B.lam τ) (hle : B.lam τ ≤ B.lam1) (hτ : B.τ₁ ≤ τ)
    (hlamc : ContinuousOn B.lam (Icc B.τ₁ τ))
    (hα : |B.alpha B.τ₁| ≤ 1.5e-4)
    (hBh : K.Bh 0 ≤ 4.92217e-6 ∧ K.Bh 1 ≤ 5.64998e-4 ∧ K.Bh 2 ≤ 0.370787)
    (hE : ∀ ρ, Launched B.lam1 B.lam B.τ₁ τ ρ → ∀ j < 3,
      energyU B.lam1 (B.lam τ) ρ (B.v τ) j ≤ K.Bh j)
    (hv : ∀ s ∈ Icc (Real.log 56) (Real.log (rChi * B.lam1 / B.lam τ)),
      ContDiffAt ℝ 3 (fun s => B.v τ (Real.exp s)) s)
    (hint : ∀ ρ, Launched B.lam1 B.lam B.τ₁ τ ρ → ∀ j < 3,
      IntervalIntegrable (fun s => PsiU B.lam1 (B.lam τ) ρ s * sDer j (B.v τ) s ^ 2) volume
        (Real.log 28) (Real.log (379.5 * B.lam1 / B.lam τ))) :
    Glue.bsQ S Ds B .b3bc τ ≤ Glue.bsC' K .b3bc := by
  have H := b3bc_strict_crude h1 hl hle hτ hlamc hα hBh hE hv hint
  show Glue.qB3bc B τ ≤ 0.52
  unfold Glue.qB3bc
  rw [Glue.supR_le_iff (by norm_num) (by norm_num)]
  rintro y ⟨hy, hr⟩
  obtain ⟨a, b, c⟩ := H y hy hr
  simp only [max_le_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [div_le_iff₀ (by norm_num)]; linarith
  · rw [div_le_iff₀ (by norm_num)]; linarith
  · rw [div_le_iff₀ (by norm_num)]; linarith
'''
s = s.replace(anchor, NEWTHM + anchor)
open(p, 'w', encoding='utf-8').write(s)
ed('LemmaU/Spec.lean', [
 ("""/-- `B̂^fine = (4.8722e-6, 2.6267e-4, 0.025848)` (`LU:475`; CERT-U `ufine.Bhat`). Same values as `LemmaU.Bfine`
(`LemmaU/Closure.lean:34`, not imported: heavy imports). -/
def BhFine : ℕ → ℝ
  | 0 => 4.8722e-6
  | 1 => 2.6267e-4
  | _ => 0.025848""",
  """/-- `B̂^fine = (4.87165e-6, 2.62614e-4, 0.02582)`: the certified per-cell maxima (re-tune bhat101,
`s1spec/step3nl_v4c_lemmaU_bhat101/out/lemmaU_bhat101_cert.json` `facts.ufine`; was `(4.8722e-6, 2.6267e-4,
0.025848)`, `LU:475`). Same values as `LemmaU.Bfine` (`LemmaU/Closure.lean:34`, not imported: heavy imports).
@cert file=s1spec/step3nl_v4c_lemmaU_bhat101/out/lemmaU_bhat101_cert.json key=facts.ufine.{0,1,2} raw=(4.8716452883806515617e-6,0.00026261304598309062738,0.025819965621368158593) lit=(4.87165e-6,2.62614e-4,0.02582) dir=up kind=c -/
def BhFine : ℕ → ℝ
  | 0 => 4.87165e-6
  | 1 => 2.62614e-4
  | _ => 0.02582""", 1),
 ("""`Q .b3bc τ ≤ c' .b3bc = 0.48` on `[τ₁, σ]`, via `qB3bc_le_048`.""",
  """`Q .b3bc τ ≤ 0.48 ≤ c' .b3bc = 0.52` on `[τ₁, σ]`, via `qB3bc_le_048`.""", 1),
 ("    (hBh : K.Bh 0 ≤ 4.8735e-6 ∧ K.Bh 1 ≤ 5.5941e-4 ∧ K.Bh 2 ≤ 0.36712) :\n    ∀ τ ∈ Icc B.τ₁ σ, Glue.bsQ S Ds B .b3bc τ ≤ Glue.bsC' K .b3bc := by",
  "    (hBh : K.Bh 0 ≤ 4.92217e-6 ∧ K.Bh 1 ≤ 5.64998e-4 ∧ K.Bh 2 ≤ 0.370787) :\n    ∀ τ ∈ Icc B.τ₁ σ, Glue.bsQ S Ds B .b3bc τ ≤ Glue.bsC' K .b3bc := by", 1),
 ("""  exact qB3bc_le_048 (Bf := BhFine) h1 hl hle hτ.1 ((lam_continuousOn hF).mono (Icc_subset_Icc_right hτ.2))
    (le_of_le_of_eq hα (by norm_num [alpha1])) hBh (by norm_num [BhFine]) (hUc hNum σ hBS hIn τ hτ) (hUf hNum σ hBS hIn τ hτ) hv hint""",
  """  refine (qB3bc_le_048 (S := S) (Ds := Ds) (Bf := BhFine) h1 hl hle hτ.1
    ((lam_continuousOn hF).mono (Icc_subset_Icc_right hτ.2))
    (le_of_le_of_eq hα (by norm_num [alpha1])) hBh (by norm_num [BhFine]) (hUc hNum σ hBS hIn τ hτ)
    (hUf hNum σ hBS hIn τ hτ) hv hint).trans ?_
  show (0.48 : ℝ) ≤ 0.52
  norm_num""", 1),
])
ed('LemmaU/Closure.lean', [
 ("""* `Bfine`: certified `B̂^fine = (4.8722·10⁻⁶, 2.6267·10⁻⁴, 0.025848)` (`BSMembers.lean:265`,
  `numbers_A_v44.tex:109`).""",
  """* `Bfine`: certified `B̂^fine = (4.87165·10⁻⁶, 2.62614·10⁻⁴, 0.02582)` (per-cell maxima, re-tune bhat101,
  `s1spec/step3nl_v4c_lemmaU_bhat101/out/lemmaU_bhat101_cert.json` `facts.ufine`; was `(4.8722·10⁻⁶,
  2.6267·10⁻⁴, 0.025848)`, `BSMembers.lean:265`, `numbers_A_v44.tex:109`).""", 1),
 ("""/-- Certified `B̂^fine` (`BSMembers.lean:265`, `numbers_A_v44.tex:109`). -/
def Bfine : ℕ → ℝ
  | 0 => 4.8722e-6
  | 1 => 2.6267e-4
  | _ => 0.025848""",
  """/-- Certified `B̂^fine` (per-cell maxima, re-tune bhat101; was `(4.8722e-6, 2.6267e-4, 0.025848)`,
`BSMembers.lean:265`, `numbers_A_v44.tex:109`).
@cert file=s1spec/step3nl_v4c_lemmaU_bhat101/out/lemmaU_bhat101_cert.json key=facts.ufine.{0,1,2} raw=(4.8716452883806515617e-6,0.00026261304598309062738,0.025819965621368158593) lit=(4.87165e-6,2.62614e-4,0.02582) dir=up kind=c -/
def Bfine : ℕ → ℝ
  | 0 => 4.87165e-6
  | 1 => 2.62614e-4
  | _ => 0.02582""", 1),
])
ed('Glue/BootstrapInst.lean', [
 ("""/-- The improved bounds `c' i`: certified worst ratios. B1(c): `0.7892` (`\\BdV`, `box_hypotheses.max_ratio`);
(F2): `ā = 2.14039·10⁻⁷` against `10⁻⁶`; B2′ core: `×2.116` (worst of `×2.116, 5.745, 4.407, 5.450`); B2′ energy:
`E^A ≤ Ê^A` ((K1)); B3U(b,c): `0.48` (provisional; certificate U_cert_v36_pass2.json gives 0.449411 per-cell, ≈0.462 with uniform B̂ — see GAPS.md);
the per-cell margins were `×2.225` (worst of (K3): `2.353, 4.893, 2.770, 2.225`, M0z `12.99`). -/
def bsC' (K : BSConsts) : BSIdx → ℝ
  | .b1c => 0.79
  | .f2 => 0.2141
  | .b2core => 0.473
  | .b2E j => K.Eh j
  | .b3bc => 0.48""",
  """/-- The improved bounds `c' i`. Only `c' < c` is used (`bs_gap`), so `c'` is chosen with room (TAKEOVER DESIGN1
decision D6, Dec 8 2026): B1(c) `0.9`, (F2) `0.5`, B2′ core `0.6`, B2′ energy `E^A ≤ Ê^A` ((K1)), B3U(b,c) `0.52`
(`LemmaU.qB3bc_le_052` proves it from U-crude alone; with U-fine `≤ 0.48`, `LemmaU.qB3bc_le_048`). The certified
worst ratios are smaller: B1(c) `0.7892` (`\\BdV`, `box_hypotheses.max_ratio`); (F2) `ā = 2.14039·10⁻⁷` against
`10⁻⁶`; B2′ core `×2.116` (worst of `×2.116, 5.745, 4.407, 5.450`); B3U(b,c) `0.449411` per cell (certificate
U_cert_v36_pass2.json; see GAPS.md). (Before D6: `0.79, 0.2141, 0.473, 0.48`.) -/
def bsC' (K : BSConsts) : BSIdx → ℝ
  | .b1c => 0.9
  | .f2 => 0.5
  | .b2core => 0.6
  | .b2E j => K.Eh j
  | .b3bc => 0.52""", 1),
 ("""/-- **Open (improve), the implication step.** Under `BS(σ)`: every B1(c) box quantity `≤ 0.79 ×` its bound,
`|a|, |b| ≤ 2.141·10⁻⁷`, B2′ core `≤ 0.473 ×`, `E^A_j ≤ Ê^A_j`, B3U(b,c) `≤ 0.48 ×`.""",
  """/-- **Open (improve), the implication step.** Under `BS(σ)`: every B1(c) box quantity `≤ 0.9 ×` its bound,
`|a|, |b| ≤ 0.5·10⁻⁶`, B2′ core `≤ 0.6 ×`, `E^A_j ≤ Ê^A_j`, B3U(b,c) `≤ 0.52 ×` (the `c'` of `bsC'`).""", 1),
])
print('edits applied under', root)
