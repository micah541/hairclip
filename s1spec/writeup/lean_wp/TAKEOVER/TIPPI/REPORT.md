# TIPPI: main theorem with the hand-off at the true tip θ = π

Both new files compile per file (rc=0, no messages; axiom guards propext, Classical.choice, Quot.sound). No lake build, no aggregator, no
commit. Not independently reviewed.

## New
- `CWFlow/Hairclip/Main/StatementPi.lean`: `Step4HandOffPi`; `SymAbout.zero_to_pi` (needs 2π-periodicity), `H6.zero_to_pi`;
  sanity lemmas `theta0_pi` (the clip tangent at π is +i at t = 0), `far_end_pi_of_decreasing` (θend = 0), `far_end_pi_zero`.
- `CWFlow/HairclipMainPi.lean`: `Cert4_Step4HandoffPi`, `hairclip_blowupPi_gen` (premises of `hairclip_blowup`),
  `hairclip_blowupPi` (premises of `hairclip_blowupC`).

## Does the chain assume tip 0?
No. `endgame_of_cert123` and `endgame_handOff₈` quantify over θtip with no condition on it. It enters only through `hsymT`,
`HandOffWith` and the internal modulation path. `EndgameConclusion(L)` and `endgameConclusion_of_L` do not mention it.
Tree grep: tip 0 is fixed only in `Step4HandOff` (`Main/Statement.lean:178`) and the call in `HairclipMain.lean` (θtip argument `0`).
The other hits (C1Main:71,88; FlowIend:41; SymInst:27; U1P/Join:85; C1/Gamma0:271) state symmetry about 0, which is true.
`H6.sym_zero` had no user; it is now used in `H6.zero_to_pi`.

## Orientation and far end (by reading)
- `IsTipChart`/`IsRayChart` need θ, ϑ injective, C¹, nonzero derivative; `dir` needs both to run the same way. Decreasing is allowed.
- S1 has tangent -i at the tip, the clip +i at π, so the x > 0 arm has θ decreasing. `far_end` gives θend = π - π = 0, which is the
  far axis point `Circle.exp 0`. π + π = 2π is the same point but belongs to an increasing arm.
- `IsMemberCyl` takes its axis from c′, whatever the arm direction. `farCentres` uses `uIcc`, so order does not matter.

## Caveats
- That Cert4 at tip 0 is false for the real clip is a hand argument (C1_AUDIT §2), not a Lean theorem.
- `Cert4_Step4HandoffPi` is still a premise containing C-1. No script evaluates its clauses on the actual curve at θ = π from the Lean
  text; C1_AUDIT §2 asks for that regression test.
- `hairclip_blowup`, `_exists`, `L`, `C` and their docstrings are unchanged and still present the tip-0 premise as the step-4 result.

## Diffs
```
== conclusion C vs Pi (empty = identical)
IDENTICAL, 9 lines
== conclusion hairclip_blowup vs Pi_gen
IDENTICAL
== full statement C vs Pi
1c1
< theorem hairclip_blowupC (S : Shrinker) (f3 : ℝ → ℝ)
---
> theorem hairclip_blowupPi (S : Shrinker) (f3 : ℝ → ℝ)
6c6
<     (hC4 : Cert4_Step4Handoff S (SDDef.slowData6F S SDDef.slowLAMT f3 hTE hdef)) :
---
>     (hC4 : Cert4_Step4HandoffPi S (SDDef.slowData6F S SDDef.slowLAMT f3 hTE hdef)) :
== Step4HandOff vs Step4HandOffPi
1c1
< def Step4HandOff (S : Shrinker) (D : SlowData6) (Tstar : ℝ≥0∞) (γ : ℝ × ℝ → ℂ) : Prop :=
---
> def Step4HandOffPi (S : Shrinker) (D : SlowData6) (Tstar : ℝ≥0∞) (γ : ℝ × ℝ → ℂ) : Prop :=
5c5
<     (Step3.H6 (fun θ' => γ (P₁.t, θ')) 0 → HandOffWith S D.toSlowData γ 0 P₁ u θ h ϑ θend)
---
>     (Step3.H6 (fun θ' => γ (P₁.t, θ')) π → HandOffWith S D.toSlowData γ π P₁ u θ h ϑ θend)
== Cert4_Step4Handoff vs Pi
1c1
< structure Cert4_Step4Handoff (S : Shrinker) (D : SlowData6) : Prop where
---
> structure Cert4_Step4HandoffPi (S : Shrinker) (D : SlowData6) : Prop where
4c4,5
<   /-- Step-4 validated trajectory hand-off `(H1)`–`(H5)`, `(H2f)`, `(GS)`, `λ₁ ≤ 6.75e-5`, and `HandOffFar`. -/
---
>   /-- Step-4 validated trajectory hand-off `(H1)`–`(H5)`, `(H2f)`, `(GS)`, `λ₁ ≤ 6.75e-5`, and `HandOffFar`, at the tip
>   `θ = π`. -/
8c9
<       Main.Step4HandOff S D Tstar (fun q : ℝ × ℝ => Φ q.1 (Circle.exp q.2))
---
>       Main.Step4HandOffPi S D Tstar (fun q : ℝ × ℝ => Φ q.1 (Circle.exp q.2))
```

## sha256
```
8e7b391fda987c2b66b4146035cca58120c161e8907def276de56b0a88e50c27  CWFlow/Hairclip/Main/StatementPi.lean
1f20b454ed5ef21baebf388310bc527b4c948eb82d9324b3788842da7708e07c  CWFlow/HairclipMainPi.lean
8c941c3824f697ba7b235fce49f4e26bddb3a582d252508606f6ea8f98b498ee  CWFlow/HairclipMainC.lean
a461f46b8e7dd0f3643f9f35596b232b0a809ce83bb9ab4cee33868a232c4d98  CWFlow/Hairclip/Main/Statement.lean
```
