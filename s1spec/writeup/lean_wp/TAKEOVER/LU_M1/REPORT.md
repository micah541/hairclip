# LU_M1 REPORT: Lemma U unit M1 (weight jets), Dec 10

Status: DONE. 6 new files in `lean/CWFlow/Hairclip/LemmaU/WJ/` (1119 lines), each compiled with `lq_hc.sh` rc=0,
no sorry/admit/axiom/native_decide/implemented_by/maxHeartbeats, 17 `#guard_msgs` axiom guards = [propext,
Classical.choice, Quot.sound]. Untracked, not committed, no existing file edited. Full statements: `print.log`.

| file | content |
|---|---|
| Jet3.lean | generic `IsJ3 J B` (C² jets, J₃ off finite break set, measurable + bounded on compacts); `mulJ` (Leibniz ≤3, `mulJ_eq_sum`), `IsJ3.mul/.affine/.oneSub/.smooth`, smoothstep jets `isJ3_sJ` (breaks {0,1}), `iteratedDeriv_eq_jet` |
| WeightJets.lean | `etaJ, chiJ v, thJ s_ρ, psiJ λ₁ λ ρ`, `BkU = {ln28, ln56, ln(253λ₁/λ), ln(379.5λ₁/λ)}`; `isJ3_psiJ`, `psiJ_zero_eq` (X₀ = PsiU), `psiJ_divForm`, vanishing outside support, `psiJ_split`, support facts |
| WeightMisc.lean | `WU_monotoneOn` (Iic ℓ₁/2), `WU_antitoneOn` (Ici ℓ₁/2), `hasDerivAt_DUphiU` / `logDeriv_DUphiU` ((Dφ)′/(Dφ) = −4θ − K_b e^{−s}), `hasDerivAt_PsiU_tau` (LU:121) |
| WeightBridge.lean | Θφ = ThetaPhiW = ThPhiIn(s_ρ−ln56, gU) = ThPhiOut(ln(253λ₁/ρ), gU, ln(λ₁/λ)); η bridge (clamped = etaP on closed ramp, all derivatives equal on open ramp, etaSqJ l = (etaSqP)^{(l)}); χ bridge (chiU(λe^s) = chiC v, chiSqJ l = (chiSqO v)^{(l)}); `remEtaJ_eq_remIn`, `remChiJ_eq_remOut` (kernel form, m ≤ 3); `rho_ge56_of_launched`, `wtDom_of_launched` |
| All.lean | aggregator |
| Print.lean | #check/#print only (records; may be dropped from any aggregator) |

## Key statements (verbatim from print.log)

- `isJ3_psiJ : 0 < lam1 → 0 < lam → IsJ3 (psiJ lam1 lam ρ) (BkU lam1 lam)`
- `psiJ_divForm : 0 < lam1 → 0 < lam → lam ≤ lam1 →` with `X := psiJ lam1 lam ρ`, `lo = log 28`, `hi = log(379.5 lam1/lam)`:
  `lo ≤ hi ∧ (∀ s ∈ Ioo lo hi, s ∉ BkU → ∀ m < 3, HasDerivAt (X m) (X (m+1) s) s) ∧ (∀ m < 3, ContinuousOn (X m) (Icc lo hi)) ∧ (∀ m < 3, X m lo = 0) ∧ (∀ m < 3, X m hi = 0) ∧ IntegrableOn (X 3) (Icc lo hi) ∧ ∀ s, X 0 s = PsiU lam1 lam ρ s`
  (exactly the X-premises hX/hcX/hXlo/hXhi of `SA.D1.Div.divForm_j_i`, Bk built per τ, F-7).
- `psiJ_split : … lam ≤ lam1 → m ≤ 3 → psiJ m s = η²χ²·thJ m + χ²·remEtaJ m + η²·remChiJ m`
  (`remEtaJ s_ρ m s = Σ_{l∈Icc 1 m} C(m,l)(η²)^{(l)}(Θφ)^{(m−l)}`, likewise remChiJ) — LU:289; rem here = text rem × Θφ.
- `hasDerivAt_PsiU_tau : 0<λ₁ → 0<ρ → 0<λ τ → HasDerivAt λ (−c·λ τ) τ → HasDerivAt (τ' ↦ PsiU λ₁ (λ τ') ρ s) (−c·(η(e^s)²·deriv(x ↦ χ(λ(τ)e^x)²·W(x − ln(ρ/λ τ))) s·D s·φ s)) τ`
  (FrameLaw gives c = 1/4 − a).
- `remEtaJ_eq_remIn : m ≤ 3 → s ∈ Ioo (ln28) (ln56) → remEtaJ s_ρ m s = remIn m (s_ρ−ln56) gU s · ThPhiIn (s_ρ−ln56) gU s`
- `remChiJ_eq_remOut : 0<λ₁ → 0<λ → 0<ρ → m ≤ 3 → (open outer ramp in t) → remChiJ v (ln(ρ/λ)) m s = remOut m (ln(253λ₁/ρ)) gU v s · ThPhiOut … s`, v = ln(λ₁/λ).
- `wtDom_of_launched : Launched λ₁ λ τ₁ τ ρ → AntitoneOn λ (Icc τ₁ τ) → λ τ ≤ λ₁ → 0 < λ τ → ln28 ≤ s → (s, ln(ρ/λ τ)) ∈ WtDom`
  (Spec.lam_antitoneOn / lam_le_lam1 supply the two λ premises).

## Fidelity notes / flags (no mismatch with the certified chain found)

- F-a (plan wording): divForm's `X m` are the jets of the energy weight (D1 used `wA = ωη_A²`, ε separate as `e`).
  For Lemma U: `X = psiJ` (jets of Ψ), `e = e^{−4s}`; LU_PLAN M4b's "X = jets of εΨ" should read Ψ.
- F-b: `BkU` contains ln28 and ln(379.5λ₁/λ) besides the two jump points of LU:283 (y=56, r=r_χλ₁); at those
  two ends every jet vanishes (`psiJ_eq_zero_of_le/ge`), so this only enlarges the finite break set (harmless).
- F-c: the ramps are disjoint under `λ ≤ λ₁` (used: ln56 < ln(253λ₁/λ)); `psiJ_split` takes it as premise.
- F-d: Θφ kernel identifications are at the production g = gU (inner InnerDom covers a g-range containing gU).
- F-e: η/χ jet = polynomial-derivative bridges are on the OPEN ramps (endpoints null, REVIEW_QH §1 / QHO (e));
  closed-ramp equality of jets was not needed and not proved.
- Not stated separately: Mathlib `ContDiff ℝ 2 PsiU` / `ContDiffAt ∞` off Bk (the IsJ3 jet form carries the same
  content in the shape the consumers use); add if M4b asks for it.
- No new numbers; no certified literal used.

## Hashes
```
ec7cb56d4a30c82b8ecf3d275e4b35b02eaba73e5efc497296f94ba4a36d740e  All.lean
83ce5c25a413e15804e6c53fe02ac59bce8cd2f93d59a89f0313d53b464dcad8  Jet3.lean
d9384c51e50282302c6e4fee7e17d1655d78c2174b9411ea37a14d22f88316c3  Print.lean
12c56cabd400e0d7bda817fa36e2b9e0a777a59ffc58ea5ba5cd273f0207b9f0  WeightBridge.lean
62c28f8f2a3f60f86788b0e5319cdf251f108696aa470f887d9ef285ac103476  WeightJets.lean
911e70c984a949b7436869da9f6718708e536ef182eedf2ca86f6420e4938bee  WeightMisc.lean
```
