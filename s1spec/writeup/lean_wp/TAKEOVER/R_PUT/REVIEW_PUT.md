# R-PUT: adversarial definition review of `puTerms` (PUTerms / PUBridge / PUFacts), Dec 11 2026

Scope: `lean/CWFlow/Hairclip/LemmaU/PUTerms.lean`, `PUBridge.lean`, `PUFacts.lean` (hairclip working copy, LU_PUS fix
round), against `PUSpec.lean` (UTerms + the six split specs), `lemmaU_v44.tex` (LU) Lemma T, Prop. U Steps 0-10,
M1 (`WJ/WeightJets.lean`), M2 (`VEq.lean`, `VEqZ.lean`, `ForcingNorm.lean`), SAD1 `DivAlg.lean`/`DivAlg2.lean`,
QHDefs / QLinkOuter / QOuterDelta / QHFold / QHLink, and `u_outer.py` (outer addendum). Read-only; no compile. One
throw-away parse of the `CZ_j_i` monomials (Python, scratchpad, seconds); no other computation.

## Verdict: OK WITH FIXES, none blocking

No field is false, vacuous or junk-prone. With `puTerms` the specs EnergyIdSpec, TransportSpec, BaseSpec,
InnerSpec, OuterPtSpec and ForcPairSpec are true statements that the forks can prove, provided the instantiation notes
below are followed. The three fixes are small lemmas or records that the forks would otherwise have to write
themselves. F-1 is the only fix that touches a mathematical choice.

## (1) Field by field against the paper and the chain

**Energy identity (EnergyIdSpec). The sum reproduces `𝔈′_j` exactly.**
- `energyU` integrates `Ψ z_j²` over `[ln 28, ln(379.5λ₁/λ)]` (Defs2Far:248). This is the same interval as `supTop` and
  the `hi` of `psiJ_divForm`. Ψ vanishes at the moving end, so Leibniz gives
  `𝔈′ = ∫∂_tΨ z_j² + 2∫Ψ z_j ∂_t z_j`.
- `zT_hasDerivAt` (VEqZ:201) gives `∂_t z_j = ∂^j vRHS`, with
  `vRHS = −c(s)z₁ − εL[A₂z₂ + A₁z₁ + A₀z₀] + R̂` (`vRHS_eq_coef`, VEqZ:97).
- The pieces then match as follows:
  - `trans` = `∫∂_tΨ z_j² + 2∫Ψz_j(−∂^j(c z₁))` (PUTerms:135–138). The unary minus parses as `−(iteratedDeriv …)`.
  - `forc` = `2∫Ψ z_j ∂^jR̂` (PUTerms:141–142). `sDer j (B.v t)` is the same as `zU`.
  - `qB + qI + qO`: the `T_j_i` of DivAlg are `−2Ξz_j D^j(εL(A_iz_i))`. I checked `T_0_0` by hand: −2Xa e z₀(z₂ − 5z₁ + 6z₀).
    So `Σ_i ∫T_j_i` (with `X = psiJ`, `X₀ = Ψ`) is exactly the fourth-order term. `divForm_j_i` turns it into
    `∫ czSum(psiJ)`. `czSum` is linear in X (`czSum_add3`), and `psiJ = XBase + XIn + XOut` (`psiJ_eq_parts`, m ≤ 3).
- **No term is counted twice or missing.**
  - `rIn`, `rOut` and `oT` are not summands of the identity. Each appears once on an upper side and once on a lower
    side:
    - `rIn`: Base RHS / Inner LHS;
    - `rOut`: Base RHS / OuterPt LHS;
    - `oT`: Transport RHS / OuterPt LHS.
  - So `pointSpec_of_parts` cancels them exactly.
  - The dissipation sits entirely in `qB`: the top pair `X₀ a₂ z_{j+2}²` with `XBase₀ = η²χ²Θφ = Ψ`.
- **Parsed monomials of `CZ_j_i`** (scratch parse):
  - Every cutoff monomial (X_m, m ≥ 1) has z-indices ≤ j+1 and A-jets of order ≤ 2. No z₄ occurs with a cutoff at
    level 2, so InnerSpec's columns 0–3 are complete (this answers R_PUS N-2).
  - X is read only at m ≤ 3, which is the range of `psiJ_split`.
  - The only cubic cutoff classes that cannot be folded are `𝔟z₂·z₂z₃`, `𝔞′z₂·z₂z₃` (2,2,3) and `𝔟z₂·z₂²` (2,2,2).
    There is no (2,3,3) in the cutoff part: the (1,2,(2,3)) monomial occurs only for A₂, where `A₂″ ∋ 𝔞′z₂`.
  - This agrees with Step 4 (LU:325–327).

**`trans` / TransportSpec.**
- `cOf = ¼ − a − b cθ e^{−s}` splits as `c₀ − β_s`, with `c₀ = −(ln λ)′` (FrameLaw), `β_s′ = −β_s` and
  `|β_s| ≤ ā e^{−s}` (modAB, |cθ| ≤ 1).
- The four parts of Lemma T check out:
  - (i), (ii): `4c₀θD = (1−4a)gε`;
  - (iii): C_j = Γ₁ + |2j−1| + δ_{j2} = `CjU`, with C₂₁ = 1 giving `bcD`;
  - inner b-cut ≤ (ā/28)·dInfl, which is folded into `cplusB`;
  - (iv) `oT = ā∫e^{−s}|(χ²)′|η²Θφ z_j²` (PUTerms:129–132): factor 1, and (χ²)′ is taken in s of `chiU λ₁ (λeˢ)`.
- On the inner ramp χ = 1, so `dInfl`'s missing χ² is exact. This needs λ ≤ λ₁. **True.**

**`qB` / BaseSpec.**
- `XBase = η²χ²(Θφ)^{(m)}` is the base part of LU:289.
- The rate bracket `ε η²χ²Wφ[Ĝ_jj D − (1−4ā)g]` is ≤ −s_j for j ≤ 1 (D ≤ D(28) ≤ D28pL·…). For j = 2 it is ≤ `dRs` on
  [28,56] and ≤ 0 beyond by (R2) (`R2_PU`; the φ28 factor only makes it safer).
- The cross terms are `Ĝ_jk dCoup_k`.
- **Remainders: the definitions are the right ones.**
  - Interpolation, inner: `∫w z_{j+1}² = −∫w z_j z_{j+2} + ½∫w″z_j²`, with `w = Ξ_cf η²`. Its cutoff part per unit
    `Ξ_cf = εΘφ` is `((η²)″ + 2L(η²)′)/2 = rhoIn` (QHDefs:138). It multiplies `z_j²` and `Y_{j+1}` (`YnL j = lit_Ynext_j`).
    This is the same kernel, the same Y and the same index j as in the certified `Kraw_jj = T_K(comps, lit_Ynext_j)`
    (QHLink:130/136/152).
  - Interpolation, outer: `rhoOut` with `Y = lit_Ynext_j`, the same as the `K^o_jj` kernel.
  - L⁴ foot: data `footw_j · F` with the cutoff-free F, which is safe-side against the text's `∫_{supp η′}εΨ z₂²`.
  - S33 foot: the IBP with φ = ½z₂|z₂| gives exactly `+⅓∫(Ξ_cf ηη′)′|z₂|³`. `cetaIn = (Ξηη′)′/Ξ` (QHDefs:141) and
    `cxiOut` likewise, taken in absolute value, at level 2 only. This matches W33 at level 1 = 0 (`u_outer.py:354`) and
    c33 at j = 2 only.
- **The kernel arguments are right.**
  - Inner `(w, g) = (s_ρ − ln 56, gU)`: `ThPhiIn` then equals `W(s − s_ρ)Dφ`.
  - Outer `(w, g, v) = (ln(253λ₁/ρ), gU, ln(λ₁/λ))`: `ThPhiOut` then has σ = s − s_ρ (QLinkOuter:56).
  - Outer ramp `[outLo, supTop] = [ln(253λ₁/λ), ln(379.5λ₁/λ)]`.
- **True,** given M5's derivation. The one caveat is W33; see F-1.

**`qI` / InnerSpec.**
- `XIn = χ²·remEtaJ`, where `remEtaJ = Θφ·remIn`, per unit εΘφ, which is the kernel convention of `kerK`.
- The column structure is complete, as noted above.
- The S33 foot uses `lit_W33`, and `c33f_le` already covers `W ≤ lit_W33` (QHFold:65).
- The foot terms cancel exactly against `footD`, **if `P = U.P`** (see F-3).
- **True,** given the K/C_η certificates and the fold.

**`qO` / OuterPtSpec.**
- `XOut = η²·remChiJ`. `Sd.o` is abstract, so M7 picks a majorant. This is legitimate because the `UReg` side only
  asks continuity and nonnegativity.
- The time integral matches the Δ_j formula of `QOuterDelta`, piece by piece:
  - `rOut` interpolation ⊂ `K^o_jj`;
  - foot = `footwOut_j·F_out` ≤ `footw^out_j ε_e DP N₂²`;
  - S33 foot `(W33Out/3)Ξ|cxiOut|` ≤ `⅓W33 C_ξ ε_e DP`;
  - `oT` → `Δ^{R,b} = 8ā sup|χ′|/(253(1−4ā))·DP·N_j²`, using 1/c⁻ = 4q.
- **True.**

**`forc` / ForcPairSpec.** Proved (`forcPairSpec_of`).

## (2) Junk values

- No `sSup`, division or log of an unguarded quantity occurs in PUTerms itself:
  - logs have positive arguments given ρ > 0 and λ > 0;
  - `LIn` and `LOut` divide by Ξ > 0.
- The `iteratedDeriv`s of `AU`, `B.v` and `cOf·z₁` are evaluated on `[ln 28, supTop] ⊂ (ln 14, ln Ymax)`, where the
  slice is C^∞ (`supp_subset`, `forc_pair_le` hsub). So they are the true jets, including at the endpoints.
- `deriv_t PsiU`: on `Ioo τρ σ`, FrameLaw gives λ′, so this is not the junk 0.
- `deriv (η∘exp)²` and `deriv (χ(λe^·))²` exist everywhere, because sstep ∈ C².
- All integrands are continuous on the closed interval, or bounded and piecewise continuous: the cutoff jets of order
  ≤ 3 jump only at Bk. Interval integrability holds, but M4b still has to prove it per piece (F-2).
- The outer constants `W33Out` and `footwOut_j` are `PE.eval xBaseO …`, and `xBaseO` consists of `supOn` (sSup) of
  bounded kernels over compact or bounded sets.
  - They are not junk, but **using them as upper bounds** needs the BddAbove / pwLe facts (`le_supOn_of_pwLe` via
    QLink/QLinkOuter fields). M5 needs these for BaseSpec.
- Domain side conditions are not junk but are fork premises:
  - `w = s_ρ(t) − ln 56 ≥ 0` (InnerDom; from λ antitone and y_c ≥ 56);
  - `ρ ≤ 253λ₁` and `λ ≤ λ₁` (OuterDom);
  - `gU ∈ [3e5, 6e5]`.

## (3) PUBridge

- **`forcSpec_of`** (PUBridge:84–94) is correct.
  - `forc_time_le` (ForcingNorm:412) bounds `∫_{τρ}^τ phiForc(λ/ρ)` by `PhiForc(ρ/λ(τρ))`. `PhiForc_eq_PhiOf` is
    rfl; I checked the term order: `cp·Um·E6·√DP` = `cprime·Umax·exp06·√D28pL`.
  - The premise `PhiOf puLit (ρ/λ(τρ)) j ≤ Φ_j` is the right interface.
  - `PhiOf_anti` (PUBridge:48–60) is antitone in y_c > 0. So the cell's left end `a ≤ ρ/λ(τρ)` gives the premise when
    `U.c.Phi j = PhiOf puLit a j`.
  - Glue still owed:
    - present centres need `B.lam B.τ₁ = B.lam1` (so ρ/λ(τρ) = y_c);
    - late centres need `ρ = 56λ(τρ)` (so the argument is 56).
- **`forcPairSpec_of`** (PUBridge:97–128) is correct.
  - It uses `b = supTop`, `U_m = 9/100` (`U1s_abs_le`), `|b| ≤ ā` (modAB) and the c′ link from `QLink QHair`, then
    `2I ≤ 2|I| ≤ 2√E·w ≤ 2φ√E`.
  - Its `E` is literally `EU`.
- **`phiPU_cont` / `phiPU_nonneg`** discharge `UReg.phi_*`. No continuity of a, b or R̂ is needed.
- **`launch_of_canonO`** (PUBridge:139–140) is a valid weakening.
  - `NumUCanonO = (NumUHair QHair ∧ QLink QHair) ∧ QLinkOuter QoHair` (QOuterDelta:611; QHLink:540).
  - `h.1.2.launch : LaunchLink QHair` feeds `launch_holds`, and `h.1.1 : NumUHair QHair` discharges its antecedent.
  - Only `BhU ≤ hairK.Bh` is needed from `HairKEq`.
  - It covers present centres at τ₁ only; R_PUS F-2 (late launch, M8b) is still open.
- **`uBoxBh_of_hairKEq`** and **`hasDerivAt_etaSqExp`** are fine. The second is the N-4 derivative, everywhere.
- **PUFacts** is fine:
  - `R2_PU` is in the safe direction (`phi28L ≥ φ(28)` only adds room);
  - `theta28_PU`;
  - `babs_ge71` (factor 71 of Lemma T(iii)).

## Findings

**BLOCKING:** none.

**FIX**

- **F-1: one W₃₃ constant for the global {2,3,3} identity** (PUTerms:111 vs :125).
  - `rIn` carries `lit_W33` and `rOut` carries `W33Out` (`QOuterDelta.lean:197`, `PE.eval xBaseO EO_W33_out_2`).
  - M5 must bound the S33 class with one **constant** W ≥ sup of the class coefficient *before* the integration by
    parts. A variable W would add a W′ term. That single IBP then produces both feet with the same W.
  - So BaseSpec at j = 2 is provable only with a W satisfying `true coef ≤ W ≤ min(lit_W33, W33Out)`. The natural
    choice is W = `W33Out`, which is exact closed arithmetic over the true base sups (the same S33 items as the inner
    W33; `u_outer.py:393`).
  - Required:
    - a lemma `W33Out_le_litW33 : W33Out ≤ lit_W33`, from `PE.eval_mono` with `xBaseO ≤ xLitO` (QLink/QLinkOuter
      fields), then `W33_out_2_le_lit` (QHOuter:1138);
    - a lemma that W33Out dominates the pointwise S33 coefficient on the box, i.e. the le_csSup side of `xBaseO`.
  - Also add one sentence in the PUTerms docstring saying that M5 uses W = W33Out on both ramps.
  - Numerically there is room: the true value is 8.0000149399, the literal 8.00001493991.
  - Without this, M5 will find BaseSpec(j=2) "provable only by re-deriving".
- **F-2: two glue lemmas that M4b needs and that are not supplied.**
  - (a) **`czSum` reads X only at m ≤ 3.** A lemma `czSum_congr (h : ∀ m ≤ 3, X m = X' m)` is needed.
    - `psiJ_eq_parts` holds only for m ≤ 3, and for m ≥ 4 `psiJ m ≠ XBase m + …` in general: `mulJ` is 0 there while
      `thJ` is not.
    - So `czSum_add3` cannot be applied to `fun m => psiJ … m s` directly.
    - It is trivial (unfold and `rfl`/`simp`), but it is missing.
  - (b) **Interval integrability of each of `qGen … XBase/XIn/XOut` separately**, needed to split ∫. `psiJ_divForm` gives
    `IntegrableOn` only for `psiJ 3`.
- **F-3: fix the instantiation.**
  - `puTerms P B ρ cθ` takes P and cθ freely, but the specs are true only at:
    - `P = U.P`: InnerSpec's `footD` uses `U.P.footw` (PUSpec:132, :279), and with `P ≠ U.P` (even at j = 0 if
      `P.footw 0 ≠ 0`) InnerSpec can be false;
    - cθ = the `cθ` of `slopeEq_input` (`zT_of_inputs`): EnergyIdSpec is false for any other cθ, because R̂ and c both
      contain it.
  - Add `puTermsU (U) (B) (ρ) (cθ) := puTerms U.P B ρ cθ`, or state it in the M11 glue, so the six forks cannot drift.

**NOTE**

- **N-1: an everywhere-derivative lemma for `s ↦ χ(λeˢ)²`** (the χ analogue of `hasDerivAt_etaSqExp`). It is used by
  M4a: (iv) and the IBP in Lemma T(i), (iii).
- **N-2: fork premises to carry explicitly.**
  - λ ≤ λ₁ is used in four places:
    - χ = 1 on the inner ramp (`dInfl`, `dRs`);
    - disjoint ramps (`psiJ_split`);
    - `v ≥ 0` in OuterDom.
  - `s_ρ(t) ≥ ln 56` for all t ≥ τρ (InnerDom w ≥ 0).
  - `ρ ≤ 253λ₁` (outer w ≥ 0).
  - The g-ranges hold at gU.
- **N-3: `rOut` uses the cutoff-free `∫_out εΘφ z₂²` and `|cxiOut|`,** where the text has `Ξ = εΨ`. This is
  safe-side for BaseSpec, and M7 only needs Θφ ≤ DP·W ≤ DP (`QOuterConsumer` (a)). The mixed choice is consistent:
  - `rOut` uses the true-input `footwOut_j` / `W33Out`, matching `DeltaOTrue`;
  - `rIn` uses the literal `P.footw` / `lit_W33`, matching `footD` / `c33f_le`.
- **N-4: still open from R_PUS.** F-2 (late `LaunchSpec`, M8b) and the `UReg` producer (M4b plus density
  continuity). `Sd.o` must be chosen by M7 continuous and nonnegative, for UReg.o_cont/o_nonneg.
- **N-5: documentation.** PUTerms:18 could say explicitly that `c` includes the b-part (−β_s), so `trans` covers
  Lemma T (i)–(iv) and not only (i). The PUSpec:248 docstring still says c₀ (R_PUS N-5).

## What the forks need, in one list

| Fork | Needs |
|---|---|
| M4b | F-2(a), F-2(b), F-3 cθ, and the Leibniz rule with moving `supTop` (Ψ = 0 there) |
| M4a | N-1 and the λ ≤ λ₁ premise |
| M5 | F-1 (W33Out ≤ lit_W33, W33Out ≥ coefficient) and the xBaseO pwLe facts |
| M6a | InnerDom premise (w ≥ 0), P = U.P (F-3) |
| M7 | OuterDom premises, its own `Sd.o` (continuous, ≥ 0), and `DeltaOTrue` / `Delta_j_le_lit` at the pad |
| M3 | Done (`forcPairSpec_of`, `forcSpec_of`, plus the λ(τ₁) = λ₁ glue) |
