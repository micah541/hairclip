import CWFlow.Hairclip.Zone3V2.Statements
import CWFlow.Hairclip.U1P.RayFamilyV

/-!
# Zone III v2c: `ufineStrip2c_statement` (Z4 with the ray-chart continuity premise)

Unit Z4P (`TAKEOVER/Z4P/Z4P_REPORT.md`). `ufineStrip2_statement` (v2b) cannot be derived from its premises: arc
identification at `τ > τ₁` needs the chart parametrisation `B.ϑ` to move continuously in `τ` (or chart uniqueness,
which needs shrinker numerics). v2c adds exactly the premise that `Glue.cover_core` / `Glue.zone3Cover_late_of`
take, `hϑc : ContinuousOn B.ϑ (regionV B.τ₁ τ' yG0 B.Ymax)` (discharged for `bsOfMod`/`bsCanon` by
`Glue.contOn_ϑ_bsOfMod`). Everything else is the v2b text. `Statements.lean` is not edited.
-/

open Set Real

noncomputable section

namespace CWFlow.Hairclip.Zone3V2

open CWFlow.Curve Step3 H6

/-- **Z4, v2c**: `ufineStrip2_statement` plus the joint continuity of the ray-chart parametrisation `B.ϑ` on the
moving region `{(τ, y) : τ ∈ [τ₁, τ'], 14 ≤ y ≤ Ymax(τ)}`. -/
def ufineStrip2c_statement : Prop :=
  ∀ (S : Shrinker) (I : Set ℝ) (γ : ℝ × ℝ → ℂ) (θ₀ : ℝ) (B : BSData) (τ' : ℝ),
    IsCDF I γ → Icc B.t1 ((B.P τ').t) ⊆ I → PathData S γ θ₀ B τ' →
    ContinuousOn (fun p : ℝ × ℝ => B.ϑ p) (U1P.regionV B.τ₁ τ' yG0 B.Ymax) →
    |B.alpha B.τ₁| ≤ alpha1 →
    H5 γ B.t1 B.lam1 B.ϑ₁ B.θend → MemB4 γ B τ' →
    AxisAngles (B.f B.τ₁) →
    StripReg B τ' →
    UFine B Bf τ' →
    UFineStrip γ B.t1 B.lam1 B.ϑ₁ ((B.P τ').t) (stripSet2 S.rayY (B.P B.τ₁).xi B.lam1) sSLit kSLit nSLit

/-- v2b implies v2c (v2c has one more premise). -/
theorem ufineStrip2c_of_v2b (h : ufineStrip2_statement) : ufineStrip2c_statement :=
  fun S I γ θ₀ B τ' hγ hI hP _ hα h5 hB4 hax hreg hU => h S I γ θ₀ B τ' hγ hI hP hα h5 hB4 hax hreg hU

end CWFlow.Hairclip.Zone3V2
