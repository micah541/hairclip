### PUTerms
```
lock busy, waiting
lock busy, waiting
lock busy, waiting
lock busy, waiting
lock busy, waiting
lock busy, waiting
def CWFlow.Hairclip.Step3.LemmaU.PU.czSum : ℕ → (ℝ → ((ℕ → ℝ) → ((ℕ → (ℕ → ℝ)) → ((ℕ → ℝ) → ℝ)))) :=
fun j e X a z =>
  (match j with
  | 0 => (((SA.D1.Div.CZ_0_0 e X (a 0) z) + (SA.D1.Div.CZ_0_1 e X (a 1) z)) + (SA.D1.Div.CZ_0_2 e X (a 2) z))
  | 1 => (((SA.D1.Div.CZ_1_0 e X (a 0) z) + (SA.D1.Div.CZ_1_1 e X (a 1) z)) + (SA.D1.Div.CZ_1_2 e X (a 2) z))
  | x => (((SA.D1.Div.CZ_2_0 e X (a 0) z) + (SA.D1.Div.CZ_2_1 e X (a 1) z)) + (SA.D1.Div.CZ_2_2 e X (a 2) z)))
def CWFlow.Hairclip.Step3.LemmaU.PU.qGen : BSData → (ℕ → (ℝ → ((ℕ → (ℝ → ℝ)) → ℝ))) :=
fun B j t X =>
  (∫ (s : ℝ) in (log 28)..(supTop B t),
    (czSum j (epsU s) (fun m => (X m s)) (fun i r => (aJ B t i r s)) fun k => (zU B k t s)))
def CWFlow.Hairclip.Step3.LemmaU.PU.XBase : BSData → (ℝ → (ℝ → (ℕ → (ℝ → ℝ)))) :=
fun B ρ t m s => (((etaSqJ 0 s) * (chiSqJ (vSh B t) 0 s)) * (thJ (sRho B ρ t) m s))
def CWFlow.Hairclip.Step3.LemmaU.PU.XIn : BSData → (ℝ → (ℝ → (ℕ → (ℝ → ℝ)))) :=
fun B ρ t m s => ((chiSqJ (vSh B t) 0 s) * (remEtaJ (sRho B ρ t) m s))
def CWFlow.Hairclip.Step3.LemmaU.PU.XOut : BSData → (ℝ → (ℝ → (ℕ → (ℝ → ℝ)))) :=
fun B ρ t m s => ((etaSqJ 0 s) * (remChiJ (vSh B t) (sRho B ρ t) m s))
def CWFlow.Hairclip.Step3.LemmaU.PU.rInPU : PUConsts → (BSData → (ℝ → (ℕ → (ℝ → ℝ)))) :=
fun P B ρ j t =>
  ((((YnL j) *
        (∫ (s : ℝ) in (log 28)..(log 56),
          ((((epsU s) * (thPhi B ρ t s)) * |(rhoIn ((sRho B ρ t) - (log 56)) gU s)|) * ((zU B j t s) ^ 2)))) +
      ((P.footw j) * (dRamp B ρ 2 t))) +
    (match j with
    | 0 => 0
    | 1 => 0
    | x =>
      ((lit_W33 / 3) *
        (∫ (s : ℝ) in (log 28)..(log 56),
          ((((epsU s) * (thPhi B ρ t s)) * |(cetaIn ((sRho B ρ t) - (log 56)) gU s)|) * (|(zU B 2 t s)| ^ 3))))))
def CWFlow.Hairclip.Step3.LemmaU.PU.rOutPU : BSData → (ℝ → (ℕ → (ℝ → ℝ))) :=
fun B ρ j t =>
  ((((YnL j) *
        (∫ (s : ℝ) in (outLo B t)..(supTop B t),
          ((((epsU s) * (thPhi B ρ t s)) * |(rhoOut (log ((253 * B.lam1) / ρ)) gU (vSh B t) s)|) *
            ((zU B j t s) ^ 2)))) +
      ((footwOutL j) * (∫ (s : ℝ) in (outLo B t)..(supTop B t), (((epsU s) * (thPhi B ρ t s)) * ((zU B 2 t s) ^ 2))))) +
    (match j with
    | 0 => 0
    | 1 => 0
    | x =>
      ((W33Out / 3) *
        (∫ (s : ℝ) in (outLo B t)..(supTop B t),
          ((((epsU s) * (thPhi B ρ t s)) * |(cxiOut (log ((253 * B.lam1) / ρ)) gU (vSh B t) s)|) *
            (|(zU B 2 t s)| ^ 3))))))
def CWFlow.Hairclip.Step3.LemmaU.PU.oTPU : BSData → (ℝ → (ℕ → (ℝ → ℝ))) :=
fun B ρ j t =>
  (SA.abar *
    (∫ (s : ℝ) in (log 28)..(supTop B t),
      (((((rexp (-s)) * |(deriv (fun s' => ((chiU B.lam1 ((B.lam t) * (rexp s'))) ^ 2)) s)|) * ((etaU (rexp s)) ^ 2)) *
          (thPhi B ρ t s)) *
        ((zU B j t s) ^ 2))))
def CWFlow.Hairclip.Step3.LemmaU.PU.transPU : BSData → (ℝ → (ℝ → (ℕ → (ℝ → ℝ)))) :=
fun B ρ cθ j t =>
  ((∫ (s : ℝ) in (log 28)..(supTop B t), ((deriv (fun t' => (PsiU B.lam1 (B.lam t') ρ s)) t) * ((zU B j t s) ^ 2))) +
    (2 *
      (∫ (s : ℝ) in (log 28)..(supTop B t),
        (((PsiU B.lam1 (B.lam t) ρ s) * (zU B j t s)) *
          (-(iteratedDeriv j (fun s' => ((SA.D1.cOf (B.a t) (B.b t) cθ s') * (sDer 1 (B.v t) s'))) s))))))
def CWFlow.Hairclip.Step3.LemmaU.PU.forcPU : BSData → (ℝ → (ℝ → (ℕ → (ℝ → ℝ)))) :=
fun B ρ cθ j t =>
  (2 *
    (∫ (s : ℝ) in (log 28)..(supTop B t),
      (((PsiU B.lam1 (B.lam t) ρ s) * (sDer j (B.v t) s)) * (iteratedDeriv j (Rhat B cθ t) s))))
def CWFlow.Hairclip.Step3.LemmaU.PU.puTerms : PUConsts → (BSData → (ℝ → (ℝ → UTerms))) :=
fun P B ρ cθ =>
  { trans := (transPU B ρ cθ), qB := fun j t => (qGen B j t (XBase B ρ t)), qI := fun j t => (qGen B j t (XIn B ρ t)),
    qO := fun j t => (qGen B j t (XOut B ρ t)), rIn := (rInPU P B ρ), rOut := (rOutPU B ρ), oT := (oTPU B ρ),
    forc := (forcPU B ρ cθ) }

== CWFlow/Hairclip/LemmaU/PUTerms.lean: rc=0 killed=False time=30s lowest_commit=11129MB
```
### PUFacts
```

== CWFlow/Hairclip/LemmaU/PUFacts.lean: rc=0 killed=False time=25s lowest_commit=11032MB
```
### PUBridge
```

  [apply] _hI





@forcPairSpec_of : ∀ {B : BSData} {σ : ℝ},
  ((QLink QHair) →
    ((0 < B.lam1) →
      ((|(B.alpha B.τ₁)| ≤ alpha1) →
        ((lamPos_input B σ) →
          ((frame_input B σ) →
            ((modAB_input B σ) →
              ((smooth_input B σ) →
                (∀ {P : PUConsts} {ρ τρ cθ : ℝ} {Sd : USide},
                  ((B.τ₁ ≤ τρ) →
                    ((0 < ρ) →
                      ((|cθ| ≤ 1) →
                        ((∀ (j : ℕ) (t : ℝ), ((Sd.phi j t) = (phiPU B ρ j t))) →
                          (∀ {j : ℕ}, ((j < 3) → (ForcPairSpec B ρ τρ σ Sd (puTerms P B ρ cθ) j)))))))))))))))
@forcSpec_of : ∀ {B : BSData} {σ : ℝ},
  ((frame_input B σ) →
    ((lamPos_input B σ) →
      ((modAB_input B σ) →
        (∀ {U : UData} {ρ τρ : ℝ} {Sd : USide},
          ((B.τ₁ ≤ τρ) →
            ((0 < ρ) →
              ((∀ (j : ℕ) (t : ℝ), ((Sd.phi j t) = (phiPU B ρ j t))) →
                ((∀ j < 3, ((PhiOf puLit (ρ / (B.lam τρ)) j) ≤ (U.c.Phi j))) → (ForcSpec U τρ σ Sd)))))))))
launch_of_canonO : ∀ (B : BSData) {K : BSConsts}, ((HairKEq K) → (launch_statement NumUCanonO B K))
def CWFlow.Hairclip.Step3.LemmaU.PU.phiPU : BSData → (ℝ → (ℕ → (ℝ → ℝ))) :=
fun B ρ j t => (phiForc SA.abar (puLit.cprime j) UmaxU D28pL puLit.intW puLit.exp06 ((B.lam t) / ρ))

== CWFlow/Hairclip/LemmaU/PUBridge.lean: rc=0 killed=False time=30s lowest_commit=10848MB
```
