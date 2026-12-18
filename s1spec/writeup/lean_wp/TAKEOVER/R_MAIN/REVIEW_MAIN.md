# R_MAIN: adversarial review of Z3D/*, Main/Statement.lean, HairclipMain.lean (HEAD 1089a00)

Reviewer: Claude Code (Opus), read-only on Lean sources, 2026-12-17. Running notes: `LOG.md`. Scripts: `r4_check.py`.
One print-only compile: `lean/CWFlow/Hairclip/Main/RMainPrint.lean` (untracked, not committed) -> `rmainprint.log`.

**VERDICT: SOUND WITH FIXES.** There are no blocking Lean findings. The Lean spine is honest. It proves blow-up for
the concrete Γ0, given four named certificate records. The fixes are about text and trust-boundary wording: the paper
and the punchlist claim more than the Lean theorem states (F-1, F-2), and the C-1 identification is stored inside
Cert4 without being labelled there (F-3).

**My compile, independent of the author's build logs.** I compiled the print-only file
`lean/CWFlow/Hairclip/Main/RMainPrint.lean` once, against the existing oleans: rc=0, 465 s (`rmainprint.log`).
- `#print axioms` gives `[propext, Classical.choice, Quot.sound]` for each of: `hairclip_blowup`,
  `hairclip_blowup_exists`, `Glue.endgame_handOff₈`, `Z3D.zoneIIICore_bsCanon` and `Z3D.member_h4_cone`.
- `#check hairclip_blowup_exists` and `#print` of `ZoneIIICore`, `Step4HandOff` and `Cert4_Step4Handoff` match the
  source text quoted below. The `ZoneIIICore` fields are identical to the 2f38cbf definition.
- I deleted the print file afterwards.

## 1. Top-statement fidelity (Q1)

**What `hairclip_blowup` (HairclipMain.lean:63) says.**
- Γ0 is a concrete Lean term, not a hypothesis.
  - `C1.X0Curve b2` (C1/Gamma0.lean:93) is defined from a tangent angle `α + b2 sin 2α + sinSum gamma0Modes α`, where `gamma0Modes` is 3761 exact dyadic modes (Gamma0Data.lean).
  - The scalars `L0_q` and `X0_re_q` are rationals.
  - `F0 b2 hcl = circleOfPeriodic (X0Curve_periodic hcl)` (HairclipGlue/C1Main.lean:37).
  - The only freedom is the closure root `b2`. It comes from the IVT applied to `ClosureSigns`, on a rational interval of width about 1.6e-23 (Gamma0.lean:180).
  - The definition is a tangent-angle sine series, not a position series. Lean time 0 is Γ0. I could not check from Lean how this matches the "t = 0.001" convention of step 4. Lean asserts no value for t₁, so nothing in Lean depends on it.
- The flow is genuine.
  - `exists_maximal_from_gamma0` (C1Main.lean:64) builds it from the Lean-proved `cdf_exists_maximalCDF`.
  - `IsMaximalCDF` (Curve/Endgame.lean:39) means: an `IsFlow` on every `[0,T]` with `T < Tmax`, and any flow from the same data stays inside `Tmax` and agrees with this one.
  - The theorem asserts `Φ 0 = F0 b2 hcl ∧ IsMaximalCDF Tstar Φ`, plus reflection symmetry.
- The conclusion has content.
  - `EndgameConclusion Tstar Tstar Φ t₁ lam p k T pstar` (Curve/Endgame.lean:112) is about Φ itself:
    - `T_eq`: `Tstar = ofReal T`, so Tmax is finite;
    - `not_extendable`;
    - `rate` and `tip_energy` on `[t₁, T)`;
    - `energy_tendsto`;
    - `pstar_axis`;
    - `bdd_off` and `unbdd_near`: a single singular point.
  - The conclusion also states `0 < t₁`, `0 < λ₁ ≤ 6.75e-5` and `T − t₁ ≤ 2.1e-17`.
  - `lam` and `p` are existential, but `T_eq`, the energy clauses and the `bdd_off`/`unbdd_near` clauses constrain Φ independently of them. So no clause becomes vacuous by choosing a witness.
  - The constants are `hairclipConsts` (M1Assemble.lean:36): abar = 1e-6, Θ = 6.782, ℓ = 20.53, ρtip = 13.2, Cp = 1e-6/(1/4−1e-6).
- `S : Shrinker` (Shrinker.lean:59) is a real ODE structure: smooth, unit speed, even, tip tangent −i, `k'' = ¼⟨Γ, iΓ'⟩`, the σ_tip asymptote and the ray limit.
  - `S` and `D` are universally quantified, and the conclusion does not mention them.
  - Therefore the existence of S1 (step 1) is a hypothesis. It enters through `hairclip_blowup_exists`, whose hEx asks for a Shrinker together with the certificates. This is correct but should be said plainly (N-1).

**Cert field classification.**
Key: [N] pure fixed-number or table claim about fixed functions or constants; [S] structural or analytic fact about the fixed objects S, D or explicit weights; [H] hand-off hypothesis about the actual flow.

| field | class | note |
|---|---|---|
| Cert1.hTE `TipEncl S` | N | σ_tip enclosure |
| Cert1.hN `Num.TipS S` | N | tip geometry enclosure |
| Cert1.hA/hR/hCore `ArmEndS/ArmRampS/ArmCoreS S` | N | no independent verifier yet (STATUS, punchlist P3.4) |
| Cert1.hGC/hGP `GS2Cells/GS2Sups` | N | GS2Sups k rows unverified (punchlist) |
| Cert1.hCN `ChartNum` | N | k=3,4 chart identity symbolic "staged + hand lemma" (R_W2A N-1, W3P) |
| Cert1.hDP/hDPC `DProfFacts(C)` | N | |
| Cert1.hF3R `F3Reg D Bf` | S | piecewise C⁴ structure of D.f3; true by construction of D, hand-justified |
| Cert2.hSpec `NumSpectral` | N | coercivity Gram (replaces step 2) |
| Cert2.hMod/hE0M/hNl0 | N | |
| Cert2.hHJW `HJWCert` (HJW/Defs.lean:138) | N+S | ∀ a, x over an unbounded state set; also contains the below-shell scaling and the radial lemma (its own docstring) |
| Cert3.hNE/hNET/hE02/hFF/hSP | N | |
| Cert3.hSW `FluxShellNumW` | N+S | the W57 field is elementary monotonicity (punchlist P2.2) |
| Cert3.hND1/hND2 | N | |
| Cert3.hNumU `NumUCanonOC` (PUQLinkC.lean:325) | N | S-independent explicit weight functions; 24 [L] closed-form scalar fields still assumed (R_W7LU N-2) |
| Cert3.hCells `CellsCert totS A15.table` | N | the B&B evaluator is not independent (P3.2) |
| Cert4.signs `ClosureSigns` | N | the sign of one explicit integral; checked by cert4_step4 per the punchlist |
| Cert4.handoff | **H** | see below |

**`Cert4.handoff` (HairclipMain.lean:46).**
- It is stated about the actual flow: for every b2 in the interval with `closureInt b2 = 0` and every maximal Φ with `Φ 0 = F0 b2 hcl`, `Step4HandOff S D Tstar Φ` holds (Statement.lean:174).
- `Step4HandOff` asserts `∃ P₁ u θ h ϑ θend` with:
  - `0 < P₁.t < Tstar`;
  - `λ₁ ≤ 6.75e-5`;
  - `HandOffFar ϑ θend`;
  - `H6 → HandOffWith …`.
- ϑ and θend are tied to the flow through `HandOffWith.charts/h5/far_end`.
- No field of Cert1, Cert2 or Cert3 takes γ or Φ. So I found no flow fact disguised as a certificate.
- No field is literally the conclusion, or contains it.
- Joint satisfiability is not machine-checkable here. I saw no contradictory literals in the fields I read. That the certificates hold for the true S1 and D rests on the python certificate stages (numerics_table 1546 OK per the punchlist; I did not rerun it).

## 2. "Zero open analysis premises" (Q2)

- **True for `endgame_handOff₈`** (Z3D/Core.lean:105).
  - I read its binder list against `endgame_handOff₇` (Z3D/Reduce.lean:84). They are identical except that `hZc` is gone.
  - What remains are 21 certificate structures, 2 flow premises (`MaxCDF`, `hsymT`) and 6 hand-off premises.
- `ZoneIIICore` is unchanged.
  - `git diff 2f38cbf..1089a00 -- Z3D/Reduce.lean Z3D/Box.lean` is empty.
  - `ZoneIIICore` is defined only at Reduce.lean:35.
  - `zoneIIICore_of_bs` returns the anonymous constructor of that structure (Core.lean:56).
- I found no shadow copies.
  - `boxOutIII_input` exists only in Box.lean:115.
  - `zoneIIIBox_input` and `rampNorms_input` exist only in LemmaU/Spec.lean, and Spec.lean changed in 2f38cbf..1089a00 by one docstring line.
  - `nIIIneed` exists only in Glue/LemmaNCanon.lean.
- The new Z3D files contain no `@cert` tags and no new `structure` used as a premise.
  - The one structure, `MemberCovProps` (Member.lean), is internal and produced in that file.
  - Every hypothesis of `zoneIIICore_of_bs` is produced inside `zoneIIICore_bsCanon` from bsCanon facts (Core.lean:80-101).
- **For the top theorem** the claim also holds, in this sense: the remaining premises are Cert1 to Cert4 and nothing else. The two caveats are F-3 (Cert4 contains the C-1 hand link) and the [S]-type content of HJWCert, W57 and F3Reg.

## 3. Z3D proofs (Q3)

- **Lemma R** (Z3D/LemmaR.lean) is proved in Lean. It is not a certificate premise; the D5A fallback `R4Cert` was not used.
  - `lemmaR_E3_and_D5` and `lemmaR_g4_l2` generalise the Lemma O level-3 slice with a free κ_R = K.
  - The hypotheses are `OHyp`, the n₃ difference bound, and polynomial majorants `fPolyR ≤ C/2`, which are discharged by `coneR_Cstar_le` and `coneR_Ctheta_le`.
  - The cone instance (`lemmaR_h4_cone`, `member_h4_cone`) uses w = 3/25, M = 0.12, K = 0.18, X = 3 and θ = 7/20, δ = 3/20, a_min = (16/17)², and proves `∫∫ g₄² ≤ (√2·0.12 + √0.366035)² t` for t ≤ 1.6001e-7.
  - This matches D5A_SCOPE §3, where κ₄ = √2 M + √R₄.
  - Differences from the D5A sketch:
    - the domain is |x| ≤ 1, not |x| ≤ 1+w (stronger use of less, fine);
    - the bound is on the full g₄, using M for g₄(0).
- **Numbers.**
  - `r4_check.py` (mpmath, 60 digits) gives R₄(1.6001e-7) = 0.3660343545 against the literal 0.366035, a relative room of 1.76e-6. Lean proves this by norm_num.
  - The member horizon is (T−t₁)/L⁴ ≤ 1/(50⁴(1−4e-6)) = 1.6000064e-7 < 1.6001e-7.
  - The thin b0 (about 1.7e-5) and N²₃ (about 2.3e-5) rooms named in D5A_SCOPE are now Lean theorems: Point.lean and Ramp.lean prove the `Spec.lean` padded literals by kernel arithmetic. A python recomputation therefore adds nothing to soundness. I did not recompute them independently.
- **What I did not check.** I did not do a line-by-line read of the roughly 10k lines of Point, IntIII, Ramp and L2Piece. I relied on (a) the statements they conclude being the committed ones and (b) the compile with standard axioms. Their fidelity to the paper's Step 8 text is therefore checked only at the level of the target statement.

## 4. Hygiene (Q4)

- Forbidden tokens, grep over all of `lean/CWFlow`:
  - no `sorry`, `admit`, `axiom`, `opaque`, `native_decide`, `implemented_by`, `maxHeartbeats` or `unsafe` in code;
  - `set_option maxRecDepth 100000` occurs in LemmaU/ConvSweepData.lean and ConvSweepLink.lean. These are pre-existing (R_W2LU nit) and harmless for soundness. The punchlist §0 list of overrides omits them;
  - nothing in Z3D/*, Main/* or HairclipMain.lean.
- `#guard_msgs in #print axioms` guards:
  - on `hairclip_blowup`, `hairclip_blowup_exists`, `certs_of_123`, `endgame_of_certs`, `endgame_of_cert123`, `endgame_handOff₈`, `zoneIIICore_*` and others;
  - every one is `[propext, Classical.choice, Quot.sound]`.
- Edits to previously committed files, 2f38cbf..1089a00:
  - `LemmaU/Spec.lean` (1 line), `TipRay/ChartNum.lean` (11 lines) and `TipRay/RampBoxDefs.lean` (3 docstrings);
  - all are `@cert`-tag or docstring changes only. No statement or literal changed;
  - the RampBoxDefs wR0 to wR2 tags now cite the chart-addendum feed bounds (raw ≤ lit), which resolves the old 1-ulp tag FAIL.
- The oleans for Statement, HairclipMain and Z3D/Core are newer than their sources.
  - The 1089a00 rewrite of Statement and HairclipMain (Dec 17 11:24) postdates the logged HairclipMain build (Dec 16).
  - Beyond the timestamps, my compile covers this (see the result above).

## 5. Findings

- **F-1 (paper overclaims relative to Lean), paper/hairclip.tex:77-100.** Theorem 1.1 is labelled `hairclip_blowup`, but several clauses are not in the Lean conclusion:
  - (i): Γ0 *embedded*; `t₁ ∈ [4.5978574775, 4.5978586144]` (Lean: only `0 < t₁`); `λ₁ ≥ 6.49e-5`; abar ≤ 2.14039e-7 (Lean uses abar = 1e-6 in `hairclipConsts`);
  - (ii): the rate "for every t ∈ [0, T)". Lean's `rate` holds only for t ∈ `Ico t₁ T` (Curve/Endgame.lean:131). This is a real mismatch, not just wording;
  - (iv): the trapping numbers, smooth far convergence `γ(t) → γ(T)`, and the self-intersection at t₁.
  - Fix: restate Theorem 1.1 as exactly the Lean conclusion, and move the other clauses to separately cited results (certificate or hand) clearly marked as outside `hairclip_blowup`.
- **F-2 (docs overclaim or are stale).**
  - PUNCHLIST §P1.2 says the signature is aligned "1-to-1" with Theorem 1.1. See F-1.
  - STATUS_TAKEOVER.md:1-40 still says "No HairclipMain" and "No Lemma U theorem", which later sections contradict. Refresh the header.
  - The punchlist §0 claim of "0 overrides" omits the `maxRecDepth` options.
  - The punchlist P3.5 states ClosureSigns in a strict form; Lean's `Main.ClosureSigns` (Statement.lean:168) is the weaker non-strict disjunction. That is fine, but the text should match.
- **F-3 (trust boundary wording), HairclipMain.lean:42-49.**
  - `Cert4.handoff` is stated directly about the Lean maximal flow Φ. It therefore contains the analytic C-1 identification of the step-4 P1/P2 validated Galerkin solution with Φ: `p1_uniqueness` plus the hand parts that R_Z3D §4 lists as "hand link C-1".
  - Cert4 is thus not purely "validated integration".
  - Fix: say so in the Cert4 docstring and in paper §6.1. Alternatively, split it into a numeric enclosure plus a named identification hypothesis.
- **F-4 (certificate content that is analysis, not numbers).**
  - `HJWCert` carries the below-shell scaling and the radial lemma.
  - `FluxShellNumW.W57` is elementary monotonicity.
  - `F3Reg` is a structural regularity fact.
  - `NumUCanonOC` carries 24 [L] closed-form fields.
  - None of these is false, but "pure certified numerics" overstates them. Keep them listed as [S] in the paper's trust table, or discharge them (P2.1, P2.2, P6.1).
- **N-1.** Step 1, the existence of a Shrinker S satisfying Cert1, is a hypothesis through `hairclip_blowup_exists`. Cert1 gives enclosures only; it does not construct S. This is fine and matches the paper's "S1 ∈ Sset", but state it explicitly.
- **N-2.** `Cert4.handoff` quantifies over every root b2 in the Krawczyk interval. By Krawczyk uniqueness there is only one, so this is harmless.
- **N-3.** I could not check the following:
  - joint truth of the certificates for the actual S1 and D;
  - the step-4 time-origin convention (Γ0 at t = 0.001 in step 4 versus t = 0 in Lean);
  - a line-by-line paper-fidelity read of Point, IntIII, Ramp and L2Piece;
  - an independent rerun of numerics_table or verify_all.
- **Direction (Q5).** The direction is right.
  - Step 3 is now entirely in Lean modulo the named certificates, the hand-off, and the C-1 link inside Cert4.
  - I found no weakened statements: the only committed-file edits are docstrings.
  - The remaining work items are the right ones: P2.1, P2.2, P3.2 and the paper sync. F-1 should be added to P5.1.
