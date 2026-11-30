# WP-23a units U1–U4 (levels 0, 1): log

Resumable. Times PT. Files under `CWFlow/Hairclip/SAD1/` (new only). Compile: `tools/compile.sh SAD1/X.lean RUN` (lq.sh 4000).

- 2026-11-26 23:08 start. Read CLAUDE.md, PLAN_CORE_v2 §1, DESIGN_D1, U0_REPORT, WP23a_REPORT, SA/{Defs,Hyp,Statement}, SAProof/ThmAB, LemmaO/{Partials,CutoffEnergy}.
- 23:19 U1: SAD1/Jets.lean rc=0 (run 3), SAD1/LevelAt.lean rc=0 (run 2). F-1 (i),(ii), F-2 closed; SA_theorem_ab_upto, SA_theorem_core. #print SA_level_at in logs/raw_LevelAt_2.log.
- 23:31 U3: SAD1/Coef.lean rc=0 (run 6). sympy: 𝔞‴=-24p(5p²-3)/(1+p²)^5, 𝔟‴=18(35p⁴-42p²+3)/(1+p²)^6, qB polynomial (all re-derived by sympy 1.14 in-session). U4: tools/gen_divalg_lean.py -> SAD1/DivAlg.lean (all 6 sympy checks true, gen_divalg.json).
- 23:38 U2: SAD1/UEq.lean rc=0 (run 2): u_equation, calG_decomp, forcing_nonEps. U4: SAD1/DivAlg.lean rc=0 (run 3).
- 23:40 U5a: SAD1/Cutoff.lean rc=0 (run 2): Ξ jets m ≤ 2 (rem₁, rem₂), end values at ln14/ln700, core rem = 0.
- 23:53 U5b: SAD1/Transport.lean rc=0 (run 7): transport_id_0/1, transport_le. Finding: ∫-notation body has precedence 60, so `X * ∫ s in a..b, f s + Y` swallows `+ Y` into the integrand; fixed by parentheses (caught by a failed rw).
- 23:57 Final pass F (dependency order, all rc=0, 0 errors; linter warnings only: 3 unused simp args, 1 unused name). SAD1/All.lean heavy=[], 2896 MB. int_lint 0/8, token scan 0, numerics_table --strict: 0 rows, 0 FAIL (no Num fields declared). Snapshot snap/ + SHA256SUMS.

## #print SA_level_at (pp.parens; logs/raw_LevelAt_F.log)
```
def CWFlow.Hairclip.Step3.SA.D1.SA_level_at : SAConsts → ((Fin 3) → Prop) :=
fun K j =>
  (∀ (S : Shrinker) (D : SlowData) (B : BSData) (τ' : ℝ) (N2 : ((Fin 3) → ℝ)),
    ((SAHyp S D B τ' N2) →
      (∃ E' 𝔰,
        ((∀ τ ∈ (Ioo B.τ₁ τ'), (HasDerivAt (EA B j) (E' τ) τ)) ∧
          ((IntervalIntegrable E' volume B.τ₁ τ') ∧
            ((IntervalIntegrable (XA B j) volume B.τ₁ τ') ∧
              ((IntervalIntegrable 𝔰 volume B.τ₁ τ') ∧
                ((∀ τ ∈ (Icc B.τ₁ τ'), (0 ≤ (𝔰 τ))) ∧
                  ((∀ τ ∈ (Ioo B.τ₁ τ'),
                      ((((E' τ) + ((K.gp j) * (EA B j τ))) + (((rExp j) * ac) * (XA B j τ))) ≤
                        ((((𝔰 τ) + ((2 * √(EA B j τ)) * √(K.F2 j))) + (coupOf K.Gh (fun i => (EA B i τ)) j)) +
                          (ohOf K.kap N2 j)))) ∧
                    ((∀ τ ∈ (Icc B.τ₁ τ'), ((damped (K.gp j) 𝔰 B.τ₁ τ) ≤ (K.Dsrc j))) ∧
                      (∀ (τa T : ℝ),
                        ((Window B.τ₁ τ' τa T) →
                          ((∫ (τ : ℝ) in τa..(τa + T), (𝔰 τ)) ≤ ((K.Dsrc j) + ((K.Ds j) * T)))))))))))))))
```
