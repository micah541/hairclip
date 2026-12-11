### PUForm
```
def CWFlow.Hairclip.Step3.LemmaU.PU.UData.tot : UData → ((ℕ → ℝ) → (ℕ → ℝ)) :=
fun U Bp j =>
  (((((((((((U.c.launch j) + (U.inflowT j)) + (U.rampET j)) + (U.rampXT j)) + (U.rsT j)) + (U.footT j)) + (U.S33T j)) +
          (U.T223T j)) +
        (U.coupT Bp j)) +
      (U.bT Bp j)) +
    (U.P.outer j))
def CWFlow.Hairclip.Step3.LemmaU.PU.UData.Bj : UData → ((ℕ → ℝ) → (ℕ → ℝ)) :=
fun U Bp j => ((√(U.tot Bp j) + (U.c.Phi j)) ^ 2)
def CWFlow.Hairclip.Step3.LemmaU.PU.centreB : UData → (ℕ → ℝ) :=
fun U x =>
  (match x with
  | 0 => U.B0
  | 1 => U.B1
  | x => U.B2)

== CWFlow/Hairclip/LemmaU/PUForm.lean: rc=0 killed=False time=25s lowest_commit=11761MB
```
### PUSpec
```

  [apply] _B


  [apply] _ρ


  [apply] _B


  [apply] _ρ

def CWFlow.Hairclip.Step3.LemmaU.PU.PropULevel : UData → (BSData → (ℝ → (ℝ → (ℝ → (ℕ → Prop))))) :=
fun U B ρ τρ τ j =>
  ((((EU B ρ j τ) + ((retS j) * (∫ (t : ℝ) in τρ..τ, (dDamp B ρ j t)))) +
      ((absCoef j) * (∫ (t : ℝ) in τρ..τ, (dAbs B ρ j t)))) ≤
    (centreB U j))
def CWFlow.Hairclip.Step3.LemmaU.PU.sDens : UData → (BSData → (ℝ → (USide → (ℕ → (ℝ → ℝ))))) :=
fun U B ρ Sd j t =>
  ((((((((cplusB * (dInfl B ρ j t)) + (colD U B ρ j t)) + (rsD B ρ j t)) + (footD U B ρ j t)) + (cubD U B ρ j t)) +
        (cpD B ρ j t)) +
      (bcD B ρ j t)) +
    (Sd.o j t))
def CWFlow.Hairclip.Step3.LemmaU.PU.hDens : BSData → (ℝ → (ℕ → (ℝ → ℝ))) :=
fun B ρ j t => (((retS j) * (dDamp B ρ j t)) + ((absCoef j) * (dAbs B ρ j t)))
def CWFlow.Hairclip.Step3.LemmaU.PU.PointSpec : UData → (BSData → (ℝ → (ℝ → (ℝ → (USide → (ℕ → Prop)))))) :=
fun U B ρ τρ σ Sd j =>
  (∀ t ∈ (Ioo τρ σ), (((Sd.Ed j t) + (hDens B ρ j t)) ≤ ((sDens U B ρ Sd j t) + ((2 * (Sd.phi j t)) * √(EU B ρ j t)))))
structure CWFlow.Hairclip.Step3.LemmaU.PU.ConvSpec (U : UData) (B : BSData) (ρ τρ σ : ℝ) : Prop
number of parameters: 5
fields:
  CWFlow.Hairclip.Step3.LemmaU.PU.ConvSpec.infl : ∀ τ ∈ (Icc τρ σ),
      (∀ j < 3, ((∫ (t : ℝ) in τρ..τ, (dInfl B ρ j t)) ≤ (U.c.SigIn * (U.Ek j))))
  CWFlow.Hairclip.Step3.LemmaU.PU.ConvSpec.rampE : ∀ τ ∈ (Icc τρ σ),
      (∀ k < 3, ((∫ (t : ℝ) in τρ..τ, (dRamp B ρ k t)) ≤ (U.J * (U.Ek k))))
  CWFlow.Hairclip.Step3.LemmaU.PU.ConvSpec.ramp2X : ∀ τ ∈ (Icc τρ σ), ((∫ (t : ℝ) in τρ..τ, (dRamp B ρ 2 t)) ≤ U.x2b)
  CWFlow.Hairclip.Step3.LemmaU.PU.ConvSpec.ramp3X : ∀ τ ∈ (Icc τρ σ), ((∫ (t : ℝ) in τρ..τ, (dRamp B ρ 3 t)) ≤ U.X3)
  CWFlow.Hairclip.Step3.LemmaU.PU.ConvSpec.rs : ∀ τ ∈ (Icc τρ σ),
      ((∫ (t : ℝ) in τρ..τ, (dRs B ρ t)) ≤ (U.c.SigRs * (U.Ek 2)))
constructor:
  CWFlow.Hairclip.Step3.LemmaU.PU.ConvSpec.mk {U : UData} {B : BSData} {ρ τρ σ : ℝ}
    (infl : (∀ τ ∈ (Icc τρ σ), (∀ j < 3, ((∫ (t : ℝ) in τρ..τ, (dInfl B ρ j t)) ≤ (U.c.SigIn * (U.Ek j))))))
    (rampE : (∀ τ ∈ (Icc τρ σ), (∀ k < 3, ((∫ (t : ℝ) in τρ..τ, (dRamp B ρ k t)) ≤ (U.J * (U.Ek k))))))
    (ramp2X : (∀ τ ∈ (Icc τρ σ), ((∫ (t : ℝ) in τρ..τ, (dRamp B ρ 2 t)) ≤ U.x2b)))
    (ramp3X : (∀ τ ∈ (Icc τρ σ), ((∫ (t : ℝ) in τρ..τ, (dRamp B ρ 3 t)) ≤ U.X3)))
    (rs : (∀ τ ∈ (Icc τρ σ), ((∫ (t : ℝ) in τρ..τ, (dRs B ρ t)) ≤ (U.c.SigRs * (U.Ek 2))))) : (ConvSpec U B ρ τρ σ)
structure CWFlow.Hairclip.Step3.LemmaU.PU.CubicSpec (U : UData) (B : BSData) (ρ τρ σ : ℝ) : Prop
number of parameters: 5
fields:
  CWFlow.Hairclip.Step3.LemmaU.PU.CubicSpec.s33 : ∀ τ ∈ (Icc τρ σ),
      ((∫ (t : ℝ) in τρ..τ, (dS33 B ρ t)) ≤ (√U.P2 * ((U.JF / √(log 2)) + (√2 * √√((U.JF ^ 3) * U.JG)))))
  CWFlow.Hairclip.Step3.LemmaU.PU.CubicSpec.t223 : ∀ τ ∈ (Icc τρ σ),
      ((∫ (t : ℝ) in τρ..τ, (dT223 B ρ t)) ≤ (√(U.P2 * ((U.JF / (log 2)) + (2 * √(U.JF * U.JG)))) * √U.X3))
constructor:
  CWFlow.Hairclip.Step3.LemmaU.PU.CubicSpec.mk {U : UData} {B : BSData} {ρ τρ σ : ℝ}
    (s33 :
      (∀ τ ∈ (Icc τρ σ),
        ((∫ (t : ℝ) in τρ..τ, (dS33 B ρ t)) ≤ (√U.P2 * ((U.JF / √(log 2)) + (√2 * √√((U.JF ^ 3) * U.JG)))))))
    (t223 :
      (∀ τ ∈ (Icc τρ σ),
        ((∫ (t : ℝ) in τρ..τ, (dT223 B ρ t)) ≤ (√(U.P2 * ((U.JF / (log 2)) + (2 * √(U.JF * U.JG)))) * √U.X3)))) :
    (CubicSpec U B ρ τρ σ)
def CWFlow.Hairclip.Step3.LemmaU.PU.CoupSpec : BSData → (ℝ → (ℝ → (ℝ → Prop))) :=
fun B ρ τρ σ => (∀ k < 2, (∀ t ∈ (Icc τρ σ), ((dCoup B ρ k t) ≤ (D28pL * (dDamp B ρ k t)))))
def CWFlow.Hairclip.Step3.LemmaU.PU.TransportSpec : BSData → (ℝ → (ℝ → (ℝ → (UTerms → (ℕ → Prop))))) :=
fun B ρ τρ σ Tm j =>
  (∀ t ∈ (Ioo τρ σ),
    ((Tm.trans j t) ≤
      (((((cplusB * (dInfl B ρ j t)) - (((1 - (4 * SA.abar)) * gU) * (dDamp B ρ j t))) -
            ((absCoef j) * (dAbs B ρ j t))) +
          (bcD B ρ j t)) +
        (Tm.oT j t))))
def CWFlow.Hairclip.Step3.LemmaU.PU.BaseSpec : BSData → (ℝ → (ℝ → (ℝ → (UTerms → (ℕ → Prop))))) :=
fun B ρ τρ σ Tm j =>
  (∀ t ∈ (Ioo τρ σ),
    (((Tm.qB j t) - (((1 - (4 * SA.abar)) * gU) * (dDamp B ρ j t))) ≤
      (((((cpD B ρ j t) - ((retS j) * (dDamp B ρ j t))) + (rsD B ρ j t)) + (Tm.rIn j t)) + (Tm.rOut j t))))
def CWFlow.Hairclip.Step3.LemmaU.PU.InnerSpec : UData → (BSData → (ℝ → (ℝ → (ℝ → (UTerms → (ℕ → Prop)))))) :=
fun U B ρ τρ σ Tm j =>
  (∀ t ∈ (Ioo τρ σ), (((Tm.qI j t) + (Tm.rIn j t)) ≤ (((colD U B ρ j t) + (footD U B ρ j t)) + (cubD U B ρ j t))))
structure CWFlow.Hairclip.Step3.LemmaU.PU.UReg (B : BSData) (ρ τρ σ : ℝ) (Sd : USide) : Prop
number of parameters: 5
fields:
  CWFlow.Hairclip.Step3.LemmaU.PU.UReg.le : τρ ≤ σ
  CWFlow.Hairclip.Step3.LemmaU.PU.UReg.E_cont : ∀ j < 3, (ContinuousOn (EU B ρ j) (Icc τρ σ))
  CWFlow.Hairclip.Step3.LemmaU.PU.UReg.E_deriv : ∀ j < 3, (∀ t ∈ (Ioo τρ σ), (HasDerivAt (EU B ρ j) (Sd.Ed j t) t))
  CWFlow.Hairclip.Step3.LemmaU.PU.UReg.E_nonneg : ∀ j < 3, (∀ t ∈ (Icc τρ σ), (0 ≤ (EU B ρ j t)))
  CWFlow.Hairclip.Step3.LemmaU.PU.UReg.infl_cont : ∀ j < 3, (ContinuousOn (dInfl B ρ j) (Icc τρ σ))
  CWFlow.Hairclip.Step3.LemmaU.PU.UReg.ramp_cont : ∀ k < 4, (ContinuousOn (dRamp B ρ k) (Icc τρ σ))
  CWFlow.Hairclip.Step3.LemmaU.PU.UReg.rs_cont : ContinuousOn (dRs B ρ) (Icc τρ σ)
  CWFlow.Hairclip.Step3.LemmaU.PU.UReg.s33_cont : ContinuousOn (dS33 B ρ) (Icc τρ σ)
  CWFlow.Hairclip.Step3.LemmaU.PU.UReg.t223_cont : ContinuousOn (dT223 B ρ) (Icc τρ σ)
  CWFlow.Hairclip.Step3.LemmaU.PU.UReg.coup_cont : ∀ k < 2, (ContinuousOn (dCoup B ρ k) (Icc τρ σ))
  CWFlow.Hairclip.Step3.LemmaU.PU.UReg.abs_cont : ∀ k < 3, (ContinuousOn (dAbs B ρ k) (Icc τρ σ))
  CWFlow.Hairclip.Step3.LemmaU.PU.UReg.damp_cont : ∀ k < 3, (ContinuousOn (dDamp B ρ k) (Icc τρ σ))
  CWFlow.Hairclip.Step3.LemmaU.PU.UReg.o_cont : ∀ j < 3, (ContinuousOn (Sd.o j) (Icc τρ σ))
  CWFlow.Hairclip.Step3.LemmaU.PU.UReg.phi_cont : ∀ j < 3, (ContinuousOn (Sd.phi j) (Icc τρ σ))
  CWFlow.Hairclip.Step3.LemmaU.PU.UReg.infl_nonneg : ∀ j < 3, (∀ t ∈ (Icc τρ σ), (0 ≤ (dInfl B ρ j t)))
  CWFlow.Hairclip.Step3.LemmaU.PU.UReg.ramp_nonneg : ∀ k < 4, (∀ t ∈ (Icc τρ σ), (0 ≤ (dRamp B ρ k t)))
  CWFlow.Hairclip.Step3.LemmaU.PU.UReg.rs_nonneg : ∀ t ∈ (Icc τρ σ), (0 ≤ (dRs B ρ t))
  CWFlow.Hairclip.Step3.LemmaU.PU.UReg.s33_nonneg : ∀ t ∈ (Icc τρ σ), (0 ≤ (dS33 B ρ t))
  CWFlow.Hairclip.Step3.LemmaU.PU.UReg.t223_nonneg : ∀ t ∈ (Icc τρ σ), (0 ≤ (dT223 B ρ t))
  CWFlow.Hairclip.Step3.LemmaU.PU.UReg.coup_nonneg : ∀ k < 2, (∀ t ∈ (Icc τρ σ), (0 ≤ (dCoup B ρ k t)))
  CWFlow.Hairclip.Step3.LemmaU.PU.UReg.abs_nonneg : ∀ k < 3, (∀ t ∈ (Icc τρ σ), (0 ≤ (dAbs B ρ k t)))
  CWFlow.Hairclip.Step3.LemmaU.PU.UReg.damp_nonneg : ∀ k < 3, (∀ t ∈ (Icc τρ σ), (0 ≤ (dDamp B ρ k t)))
  CWFlow.Hairclip.Step3.LemmaU.PU.UReg.o_nonneg : ∀ j < 3, (∀ t ∈ (Icc τρ σ), (0 ≤ (Sd.o j t)))
  CWFlow.Hairclip.Step3.LemmaU.PU.UReg.phi_nonneg : ∀ j < 3, (∀ t ∈ (Icc τρ σ), (0 ≤ (Sd.phi j t)))
constructor:
  CWFlow.Hairclip.Step3.LemmaU.PU.UReg.mk {B : BSData} {ρ τρ σ : ℝ} {Sd : USide} (le : (τρ ≤ σ))
    (E_cont : (∀ j < 3, (ContinuousOn (EU B ρ j) (Icc τρ σ))))
    (E_deriv : (∀ j < 3, (∀ t ∈ (Ioo τρ σ), (HasDerivAt (EU B ρ j) (Sd.Ed j t) t))))
    (E_nonneg : (∀ j < 3, (∀ t ∈ (Icc τρ σ), (0 ≤ (EU B ρ j t)))))
    (infl_cont : (∀ j < 3, (ContinuousOn (dInfl B ρ j) (Icc τρ σ))))
    (ramp_cont : (∀ k < 4, (ContinuousOn (dRamp B ρ k) (Icc τρ σ)))) (rs_cont : (ContinuousOn (dRs B ρ) (Icc τρ σ)))
    (s33_cont : (ContinuousOn (dS33 B ρ) (Icc τρ σ))) (t223_cont : (ContinuousOn (dT223 B ρ) (Icc τρ σ)))
    (coup_cont : (∀ k < 2, (ContinuousOn (dCoup B ρ k) (Icc τρ σ))))
    (abs_cont : (∀ k < 3, (ContinuousOn (dAbs B ρ k) (Icc τρ σ))))
    (damp_cont : (∀ k < 3, (ContinuousOn (dDamp B ρ k) (Icc τρ σ))))
    (o_cont : (∀ j < 3, (ContinuousOn (Sd.o j) (Icc τρ σ))))
    (phi_cont : (∀ j < 3, (ContinuousOn (Sd.phi j) (Icc τρ σ))))
    (infl_nonneg : (∀ j < 3, (∀ t ∈ (Icc τρ σ), (0 ≤ (dInfl B ρ j t)))))
    (ramp_nonneg : (∀ k < 4, (∀ t ∈ (Icc τρ σ), (0 ≤ (dRamp B ρ k t)))))
    (rs_nonneg : (∀ t ∈ (Icc τρ σ), (0 ≤ (dRs B ρ t)))) (s33_nonneg : (∀ t ∈ (Icc τρ σ), (0 ≤ (dS33 B ρ t))))
    (t223_nonneg : (∀ t ∈ (Icc τρ σ), (0 ≤ (dT223 B ρ t))))
    (coup_nonneg : (∀ k < 2, (∀ t ∈ (Icc τρ σ), (0 ≤ (dCoup B ρ k t)))))
    (abs_nonneg : (∀ k < 3, (∀ t ∈ (Icc τρ σ), (0 ≤ (dAbs B ρ k t)))))
    (damp_nonneg : (∀ k < 3, (∀ t ∈ (Icc τρ σ), (0 ≤ (dDamp B ρ k t)))))
    (o_nonneg : (∀ j < 3, (∀ t ∈ (Icc τρ σ), (0 ≤ (Sd.o j t)))))
    (phi_nonneg : (∀ j < 3, (∀ t ∈ (Icc τρ σ), (0 ≤ (Sd.phi j t))))) : (UReg B ρ τρ σ Sd)

== CWFlow/Hairclip/LemmaU/PUSpec.lean: rc=0 killed=False time=25s lowest_commit=11746MB
```
### PUAssembly
```

  [apply] _hU

@propU_of_specs : ∀ {U : UData} {B : BSData} {ρ τρ σ : ℝ} {Sd : USide},
  ((UPos U) →
    ((UReg B ρ τρ σ Sd) →
      ((∀ j < 3, (PointSpec U B ρ τρ σ Sd j)) →
        ((ConvSpec U B ρ τρ σ) →
          ((CubicSpec U B ρ τρ σ) →
            ((CoupSpec B ρ τρ σ) →
              ((OuterSpec U τρ σ Sd) →
                ((ForcSpec U τρ σ Sd) →
                  ((LaunchSpec U B ρ τρ) → (∀ τ ∈ (Icc τρ σ), (∀ j < 3, (PropULevel U B ρ τρ τ j))))))))))))
def CWFlow.Hairclip.Step3.LemmaU.PU.uCrudeHolds : Prop :=
∀ (S : Shrinker) (Ds : SlowData) (γ : ((ℝ × ℝ) → ℂ)) (θ₀ : ℝ) (B : BSData) (K : BSConsts),
  ((HairKEq K) → (uCrude_statement NumUHair.NumUCanonO S Ds γ θ₀ B K))
def CWFlow.Hairclip.Step3.LemmaU.PU.uFineHolds : Prop :=
∀ (S : Shrinker) (Ds : SlowData) (γ : ((ℝ × ℝ) → ℂ)) (θ₀ : ℝ) (B : BSData) (K : BSConsts),
  ((HairKEq K) → (uFine_statement NumUHair.NumUCanonO S Ds γ θ₀ B K))
def CWFlow.Hairclip.Step3.LemmaU.PU.HairKEq : BSConsts → Prop :=
fun K =>
  ((∀ (j : ℕ), ((K.Eh j) = (Glue.hairK.Eh j))) ∧
    ((∀ (j : ℕ), ((K.Bh j) = (Glue.hairK.Bh j))) ∧
      ((∀ (k : ℕ), ((K.C0 k) = (Glue.hairK.C0 k))) ∧ (∀ (k : ℕ), ((K.C1 k) = (Glue.hairK.C1 k))))))

== CWFlow/Hairclip/LemmaU/PUAssembly.lean: rc=0 killed=False time=25s lowest_commit=11356MB
```
