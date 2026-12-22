# Splitting Cert4: finite data against analytic theorems

Sizes are estimates in lines of Lean. Names in backticks exist in `lean/CWFlow` unless marked (new). Nothing here has been compiled.

## 0. First: the marked point
Do C1_AUDIT F-1 before any split: tip parameter pi, two transport lemmas, 40-100 lines. Any split built on the current statement inherits a false
premise.

## 1. Target shape

```lean
/-- (new) finite data of one P1 sub-interval: dyadic numbers only -/
structure P1Slab where
  M Nc K : ℕ;  h : ℚ
  c : Fin (K+1) → Fin M → ℚ          -- Chebyshev coefficients of the centre
  Z : Fin Nc → ℚ;  TZ : ℚ            -- sup bounds on the slab, tail TZ·n⁻⁶
  Zend : Fin Nc → ℚ;  Tend : ℚ       -- bounds at the end
  -- block generators G, P (rational matrices) and their defects

/-- (new) decidable-in-principle statement on that data: residual, isolation, tail, block step. No flow, no PDE. -/
def P1Slab.Ok (d : P1Slab) (entry : EntrySet) : Prop := …

/-- (new) the premise that replaces P1 inside Cert4: explicit numbers only -/
structure Cert4P1 where
  slabs : List P1Slab;  chain : ChainOk slabs gamma0Entry
  L96 t96 X96 : Interval

/-- (new) P2 in a-priori form: any smooth symmetric CDF flow that starts at t96 inside the P1 end set satisfies
    the corrected hand-off, or leaves its lifetime -/
def Cert4P2 (S D) : Prop :=
  ∀ T' γ, MaxCDF T' γ → t96 < T' → P1EndSet (γ (t96, ·)) →
    (∃ C, ∀ t ∈ Ico t96 (min T' tEnd), bendingEnergy (γ (t, ·)) ≤ C) ∧ (tEnd < T' → Step4HandOff S D T' γ)

theorem cert4_of_split : ClosureSigns → Cert4P1 → Cert4P2 S D → Cert4_Step4Handoff S D
```

(i) `ClosureSigns`, `Cert4P1` are statements about explicit finite objects. (ii) The analytic theorems are the links below. `Cert4P2` stays an analytic
premise. It is honest because it no longer mentions Gamma_0 or P1.

## 2. Links to prove

| link | content | reuse | size | risk |
|---|---|---|---|---|
| A0 | tip at pi | `U1.SymAbout`, `Step3.H6` | 0.04-0.1k | low |
| A1 | statements above | `P1RHS`, `P1Nl`, `X0Curve` | 0.4-0.8k | fidelity: needs review |
| A2 | gauge: from `IsCDF` to the tangent-angle equation in normalised arclength, with slaved L, t, X0 | `pt_cTan`, `pt_cSpd`, `pt_cKap` (`Curve/Arclength.lean:290-349`), `hasDerivAt_integral_of_contDiffOn`, `kinematic_angle_eq_P1RHS`, `cdf_symmetric`. New: angle lift jointly smooth in (t, theta), inverse of the arclength map | 1.5-3k | medium |
| A3 | first-exit enclosure for a smooth solution (C1_AUDIT section 4): Fourier coefficients of a smooth periodic function, absolutely convergent convolutions for N, Duhamel, tail, block variables | Mathlib Fourier series; `GaugePDE` parity lemmas | 2-4k | medium; the block (Lohner) coordinates are the fiddly part |
| A4 | `T* > t96` | `Tstar_gt_of_bendingEnergy_bdd`, monotone L | 0.2-0.5k | low |
| A5 | from `Cert4P2` and `cdf_exists_maximal` to the hand-off; shift with `cdf_maximal_shift` | as named | 0.2-0.4k | low |
| B1 | P2-a: path of graphs, IFT, open and closed | `Bmod_closed` pattern, `chart_family`, `gsGap` open (U1P, Lift) | 4-8k | high |
| B2 | P2 Steps 2-6 and the T9 transfers | almost nothing (the base is numerical, not S1) | 20-50k | very high |
| C | kernel check of the P1 slab data | none | 97 slabs, 1000-3200 modes, degree 48 in time, 128-bit: not feasible with `norm_num` or `decide` | do not attempt |

Notes
* With A3 in the first-exit form, `p1_uniqueness` is not needed. If instead the premise keeps "a solution exists in the enclosure", then A3 is replaced
  by `p1_uniqueness` plus 0.3-0.6k lines, but the premise is again an analytic statement about a PDE solution.
* A smaller variant of A1 and A3: state the premise as `EnclosureCert`: "every smooth odd periodic solution of `P1RHS` from th0 stays in the listed
  box". Then only A2, A4 and A5 are needed (2.3-4.7k). The premise is still not finite data, but it lives in step 4's own gauge.

## 3. How far to go
1. **A0 now.** Mandatory.
2. **A1 (EnclosureCert variant), A2, A4, A5: worth doing**, about 2.3-4.7k lines. After it, everything between Gamma_0 and t96 in Lean is a theorem,
   except one enclosure premise in the P1 gauge, and C-1's hand part shrinks to P2-a.
3. **A3: worth doing if you want the P1 premise to be pure numbers.** This is the only place where a validated integration can become a data premise at
   moderate cost. Do it after an independent check exists (INDEP_SOLVER.md).
4. **B1: optional**, only with a reviewed `Cert4P2` statement. It moves one hand continuity argument and leaves the energy estimates outside.
5. **B2 and C: no.** Spend the effort on an independent check of P2 instead.

Order of trust gained per line: A0, then INDEP_SOLVER tier 1, then A2 with A4 and A5, then A3.
