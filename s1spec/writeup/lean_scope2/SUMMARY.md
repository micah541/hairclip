# Lean scope 2: one-page summary

24 Nov 2026. Scoping only; nothing was built. Details and file:line references are in `SCOPE2.md`. All sizes are estimates, good to about a factor of 2. (Text written by the scoping agent; saved by the main session because the agent's write was refused.)

## The answer

A Lean theorem "certified numerical facts ⇒ the hair clip blows up in finite time at one point, at the S1 rate" is feasible, and it can be the centre of the paper. It cannot be a pure kernel proof. The realistic end state is:

- **In Lean (about half of the logical content):** well-posedness and the blow-up criterion (done), and all of step 3's analysis: the chart over S1, modulation, every energy inequality, Lemma S(A), Lemma U, Lemma O, the flux lemma, the bootstrap, the continuation and the conclusion.
- **As hypotheses of the Lean theorem, checked by the kits:** the S1 profile and the roughly 400 constants computed on it, the coercivity certificates, and the hand-off data from step 4. Step 4's integration can never be run in the kernel (hours of compiled arb; years in the kernel).
- **Left out:** step 2. Step 3 does not use it.

## Size

| Scope | Lean lines | Agent-hours |
|---|---|---|
| First two milestones (M1, M2) | 7–14k | 130–260 |
| Spine, Lemma O, (P3′), and the main theorem conditional on lemma-level hypotheses | 16–31k | 320–630 |
| All of step 3 (hypotheses = numerics only) | 80–160k | 1,500–3,000 |

For scale: CWFlow is 53k lines; the L² bridge was 3k lines.

## The numerical interface

- About 100–150 closed arithmetic inequalities: these *can* be kernel-checked with `norm_num`.
- 10 march cells and a tail certificate (polynomial inequalities on boxes): kernel-checkable only if the branch-and-bound is replaced by a sum-of-squares style certificate. Needs an experiment and a new verifier tag.
- About 350–450 bounds on functions of the S1 profile, and 3–5 coercivity statements: hypotheses. They are statements about an ODE solution, not about rational numbers.
- About 25 hand-off bounds plus three continuous families at t₁: hypotheses.

One link stays a hand proof whatever is done: that the curve the step-4 computation encloses is the Lean flow (C-1 and the Galerkin-limit lemma). The paper should say this in one sentence.

## Plan

1. **M1, the endgame (1.5–3k lines, 30–60 h, low risk).** "A flow trapped in the self-similar frame blows up": from the frame law, an energy bound depending on the scale, the turning of the tip arc and the far-field curvature bound, Lean proves T < ∞ with the bound on T − t₁, the rate (T−t)^(−1/4), convergence of the centre, and bounded curvature away from the limit point. It uses the compiled blow-up criterion.
2. **M2, Lemma O (5.5–11k lines, 100–200 h).** Self-contained, explicit rational constants, so its numbers (t* ≥ 3.683e-7) are kernel-checked too. It also tests the size estimates.
3. **M3, statement layer and conditional main theorem.** All definitions, the bootstrap closure, and the table "Lean hypothesis ↔ certificate file".
4. **Go/no-go (K5):** derive the rescaled equation for w in Lean and one energy identity. If that is not done in 150 h, stop; M1–M4 stand on their own.
5. Then the inner analysis, shells and flux, far field, assembly.

## What to expect

- Formalizing the energy inequalities will probably find more missing terms or low roundings, as the audits did. Each one means a verifier rerun and a re-pin. This is the main benefit and the main schedule risk.
- Step 3's texts are not final (a final review is owed). M1 and M2 do not depend on the unsettled parts.
- Lean builds need 1–11 GB per process, above the 800 MB rule; each needs your OK.

## Decision needed

Go for M1 (30–60 agent-hours)?
