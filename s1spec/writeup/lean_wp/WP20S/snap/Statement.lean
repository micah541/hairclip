import CWFlow.Hairclip.E02S.Expr
import CWFlow.Hairclip.E02S.Hyp

/-!
# WP-20-S: statements of the E0 and E2 blocks (no proofs)

`E0_LEMMA_v4c_v44.tex` (Lemma "E0 couplings", the companion bounds, "E2 couplings"), `ei_lemma_v4c_v44.tex:142–146`
(§"The E0 and E2 blocks of fin13v4c"), `step3_proof_v32.tex:120–165`; verifier `fin13v4c`,
`s1spec/step3nl_v4c/verifier/rhs_iv.py` (sha256 `725faa16…`) `rhs_pn` and `_ei_v4`.
Statement-first (PLAN R5): downstream packages take `(h : E0_block_statement)` etc. as hypotheses.

**Form** (as `EIS/EIStatement.lean`): pairing inequalities at one time, for the state `(α, a, b, β, w)`:

* E0 block: `⟨w̃, ∂_τw̃⟩_ρ ≤ −NEG₀ + R0p + f F_n A` (`= ½ d/dτ A²` by the E0 energy identity, a WP-20 proof unit);
* E2 block: `⟨∂_τw̃, D_ρw̃⟩_ρ ≤ −½D₄² + R2p + F_{E2}F_n D_q` (`= ½ d/dτ B²`).

The verifier's E block is `E0 + ε·E2` (`rhs_iv.py:305`: `H = R0p + εR2p + μ(I₀ + ε_I I₂)`, `NEG = nlin + ε½D₄² + …`;
`L` holds `f·F_n·A` and `ε F_{E2}F_n D_q`); the verifier-form corollary (`ei:122–124`, WP-22/28) adds these to
`μ·EI_level0 + με_I·EI_level2`.

**Split** (the WP-20 proof plan; each piece is its own statement): `∂_τw̃ = Lw̃ − [L,χ]w + χM + χΦ_F + χN(w)`
(`E0_LEMMA_v4c_v44.tex:33`), so the block is the sum of

* `lin`  — `⟨Lw̃, w̃⟩ ≤ −ωA² − θB²` (θ-certificate, `NumSpectral.theta`); E2: Gårding (`NumSpectral.garding2`);
* `comm` — `−⟨[L,χ]w, w̃⟩ ≤ strip` (`rhs_iv.py:283`); E2: `DS·D_q` (`:296`);
* `rest` — modulation + forcing + nonlinear: E0 lemma (i)–(v) + `𝓗₁, 𝓗₂, 𝓗₈`, `alin`, `cub`, `q_β` term;
  E2: `ND·D_q + 43.33A² + E2add + F_{E2}F_nD_q`.

**Hypotheses** (`ei:46–60`, E0 lemma l.42–43, E2 couplings l.122–123): `NumSpectral` (spectral facts, numeric
hypotheses), `NumE02T` (E2 tables; E2 only), the tip enclosure, `EIReg` + `E02Tip` (regularity), `Constraints`
(`w̃ ⊥ f₁, f₂, f₃`), `ModEq` (the modulation system), `ModBounds` (the modulation lemma, `EIS`), the sups `SupHyp`,
`RegSupHyp`, the boxes `EIBox` (B-b, B-c, B-d, B-f), `E0Box`, `H8Box` (E0), `E2Box`, `E2Box8` (E2).
Provisional: the E0 tables (`ALIN_*`, `CFr_abc`, `C3S_*`, `M_STRIP_*`, `CD*`, `CA*`, `CB*`, `RA2`, `RB2`, …) and the
modulation-internal constants (`GABN`, `LOOPC`, `HOB`, `H12*`, `DAB`, `SB`, `SA`, `IA`, `DS*`) have certificate tags
but no meaning field yet; the `rest`/`comm` statements will gain those `Num` hypotheses in WP-20-S2 (report §DESIGN-6).
-/

open Set MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.E02S

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS

/-! ### The hypothesis list shared by every E0 / E2 statement -/

/-- The common hypotheses at one time (`ei:46–60`; the block-specific boxes are added in each statement). -/
structure E02Common (S : Shrinker) (D : SlowData) (B : Finset ℝ) (CE : EIC) (C : E02C)
    (α a b β : ℝ) (w : ℝ → ℝ) (P : EISup) (R : E02Sup) : Prop where
  spec : NumSpectral S D C
  tipLo : -2.25 ≤ S.sigmaTip
  tipHi : S.sigmaTip ≤ -2.249
  reg : EIReg D B w
  tip : E02Tip w
  cons : Constraints S D w
  modEq : ModEq S D α a b β w
  modB : ModBounds CE α a b β (normsOf S w) P
  sup : SupHyp w P
  rsup : RegSupHyp w R
  box : EIBox S α w

/-! ### E0 -/

/-- **E0 block** (`rhs_iv.py:255–287, 302`, `L_list` `(f572·fn, A)`). -/
def E0_block_statement : Prop :=
  ∀ (S : Shrinker) (D : SlowData) (B : Finset ℝ) (CE : EIC) (C : E02C) (α a b β : ℝ) (w : ℝ → ℝ)
    (P : EISup) (R : E02Sup),
    E02Common S D B CE C α a b β w P R → E0Box α w → H8Box α w →
      pairE0 S D α a b β w
        ≤ -neg0 C (normsOf S w) + R0p C CE |α| (normsOf S w) P R + forcE0 C CE |α| (normsOf S w)

/-- E0 split, identity: `⟨w̃, ∂_τw̃⟩ = ⟨Lw̃, w̃⟩ − ⟨[L,χ]w, w̃⟩ + ⟨χM, w̃⟩ + ⟨χΦ_F, w̃⟩ + ⟨χN(w), w̃⟩`. -/
def E0_split_statement : Prop :=
  ∀ (S : Shrinker) (D : SlowData) (B : Finset ℝ) (α a b β : ℝ) (w : ℝ → ℝ),
    -2.25 ≤ S.sigmaTip → S.sigmaTip ≤ -2.249 → EIReg D B w → E02Tip w →
      pairE0 S D α a b β w
        = ipRho S (pLin S w) (wTilde S w) - ipRho S (pComm S w) (wTilde S w)
          + ipRho S (pMod S D α a b β w) (wTilde S w) + ipRho S (pForc S D α) (wTilde S w)
          + ipRho S (pNl S D α w) (wTilde S w)

/-- E0 `lin`: `⟨Lw̃, w̃⟩ ≤ −ωA² − θB²` (θ-certificate). -/
def E0_lin_statement : Prop :=
  ∀ (S : Shrinker) (D : SlowData) (B : Finset ℝ) (CE : EIC) (C : E02C) (α a b β : ℝ) (w : ℝ → ℝ)
    (P : EISup) (R : E02Sup),
    E02Common S D B CE C α a b β w P R →
      ipRho S (pLin S w) (wTilde S w)
        ≤ -(C.thOmega * (normsOf S w).A ^ 2) - (1 - 1 / C.thFM) * (normsOf S w).B ^ 2

/-- E0 `comm`: the strip commutator, `−⟨[L,χ]w, w̃⟩ ≤ (S_B + S_A)V₀² + 2I_AK_ρ(16.25)(Φ₁A² + 2AW₁)`
(`rhs_iv.py:283`; E0-6). -/
def E0_comm_statement : Prop :=
  ∀ (S : Shrinker) (D : SlowData) (B : Finset ℝ) (CE : EIC) (C : E02C) (α a b β : ℝ) (w : ℝ → ℝ)
    (P : EISup) (R : E02Sup),
    E02Common S D B CE C α a b β w P R →
      -ipRho S (pComm S w) (wTilde S w) ≤ stripE0 C CE (normsOf S w)

/-- E0 `rest`: modulation + forcing + nonlinear (E0 lemma with `𝓗₁ … 𝓗₈`, `alin`, `cub`, the `q_β` term):
`⟨χM + χΦ_F + χN(w), w̃⟩ ≤ Π₃A² + alin + mod + cub + 𝓗₈ + 7.52q_βQA + R0add + fF_nA`. -/
def E0_rest_statement : Prop :=
  ∀ (S : Shrinker) (D : SlowData) (B : Finset ℝ) (CE : EIC) (C : E02C) (α a b β : ℝ) (w : ℝ → ℝ)
    (P : EISup) (R : E02Sup),
    E02Common S D B CE C α a b β w P R → E0Box α w → H8Box α w →
      ipRho S (pMod S D α a b β w) (wTilde S w) + ipRho S (pForc S D α) (wTilde S w)
          + ipRho S (pNl S D α w) (wTilde S w)
        ≤ C.PI3 * (normsOf S w).A ^ 2 + alinE0 C |α| (normsOf S w) + modE0 C |α| (normsOf S w)
          + (cubE0 C CE (normsOf S w) P R + h8E0 C (normsOf S w) P) + qbE0 C CE (normsOf S w)
          + R0add C CE |α| (normsOf S w) P + forcE0 C CE |α| (normsOf S w)

/-! ### E2 -/

/-- **E2 block** (`rhs_iv.py:289–298, 303`, `L_list` `(fe, D4), (fe·t22, W3), (fe·t12, B)`). -/
def E2_block_statement : Prop :=
  ∀ (S : Shrinker) (D : SlowData) (B : Finset ℝ) (CE : EIC) (C : E02C) (α a b β : ℝ) (w : ℝ → ℝ)
    (P : EISup) (R : E02Sup),
    E02Common S D B CE C α a b β w P R → NumE02T S D C → E0Box α w → E2Box α w → E2Box8 w →
      pairE2 S D α a b β w
        ≤ -neg2 (normsOf S w) + R2p C CE |α| (normsOf S w) P R + forcE2 C CE |α| (normsOf S w)

/-- E2 split, identity (pairing with `D_ρw̃`). -/
def E2_split_statement : Prop :=
  ∀ (S : Shrinker) (D : SlowData) (B : Finset ℝ) (α a b β : ℝ) (w : ℝ → ℝ),
    -2.25 ≤ S.sigmaTip → S.sigmaTip ≤ -2.249 → EIReg D B w → E02Tip w →
      pairE2 S D α a b β w
        = ipRho S (pLin S w) (Drho (wTilde S w)) - ipRho S (pComm S w) (Drho (wTilde S w))
          + ipRho S (pMod S D α a b β w) (Drho (wTilde S w)) + ipRho S (pForc S D α) (Drho (wTilde S w))
          + ipRho S (pNl S D α w) (Drho (wTilde S w))

/-- E2 `lin` (Gårding, `NumSpectral.garding2`; `rhs_iv.py:296` `r143 BB + r163 W1B + r107 AB`, NEG `½D₄²`). -/
def E2_lin_statement : Prop :=
  ∀ (S : Shrinker) (D : SlowData) (B : Finset ℝ) (CE : EIC) (C : E02C) (α a b β : ℝ) (w : ℝ → ℝ)
    (P : EISup) (R : E02Sup),
    E02Common S D B CE C α a b β w P R →
      ipRho S (pLin S w) (Drho (wTilde S w))
        ≤ -neg2 (normsOf S w) + C.R143 * (normsOf S w).B ^ 2 + C.R163 * ((normsOf S w).W1 * (normsOf S w).B)
          + C.R107 * ((normsOf S w).A * (normsOf S w).B)

/-- E2 `comm` (`rhs_iv.py:296`: `(DS0 V₂ + DS1 V₁ + DS2 V₀ + DS3 wstrip)D_q`). -/
def E2_comm_statement : Prop :=
  ∀ (S : Shrinker) (D : SlowData) (B : Finset ℝ) (CE : EIC) (C : E02C) (α a b β : ℝ) (w : ℝ → ℝ)
    (P : EISup) (R : E02Sup),
    E02Common S D B CE C α a b β w P R →
      -ipRho S (pComm S w) (Drho (wTilde S w))
        ≤ (C.DS0 * (normsOf S w).V2 + C.DS1 * (normsOf S w).V1 + C.DS2 * (normsOf S w).V0 + C.DS3 * wstrip P)
          * Dq C (normsOf S w)

/-- E2 `rest`: `⟨χM + χΦ_F + χN(w), D_ρw̃⟩ ≤ ND·D_q + 43.33A² + E2add + F_{E2}F_nD_q`. -/
def E2_rest_statement : Prop :=
  ∀ (S : Shrinker) (D : SlowData) (B : Finset ℝ) (CE : EIC) (C : E02C) (α a b β : ℝ) (w : ℝ → ℝ)
    (P : EISup) (R : E02Sup),
    E02Common S D B CE C α a b β w P R → NumE02T S D C → E0Box α w → E2Box α w → E2Box8 w →
      ipRho S (pMod S D α a b β w) (Drho (wTilde S w)) + ipRho S (pForc S D α) (Drho (wTilde S w))
          + ipRho S (pNl S D α w) (Drho (wTilde S w))
        ≤ ND C CE (normsOf S w) P R * Dq C (normsOf S w) + C.MODE2 * (normsOf S w).A ^ 2
          + E2add C CE |α| (normsOf S w) P R + forcE2 C CE |α| (normsOf S w)

/-! ### The hair-clip instance (the form WP-22/28 consume) -/

/-- **E0 and E2 blocks at the verifier's constants** (`eiC`, `e02C`). -/
def E02_hair_statement : Prop :=
  ∀ (S : Shrinker) (D : SlowData) (B : Finset ℝ) (α a b β : ℝ) (w : ℝ → ℝ) (P : EISup) (R : E02Sup),
    E02Common S D B eiC e02C α a b β w P R → NumE02T S D e02C → E0Box α w → H8Box α w → E2Box α w → E2Box8 w →
      pairE0 S D α a b β w
          ≤ -neg0 e02C (normsOf S w) + R0p e02C eiC |α| (normsOf S w) P R + forcE0 e02C eiC |α| (normsOf S w) ∧
        pairE2 S D α a b β w
          ≤ -neg2 (normsOf S w) + R2p e02C eiC |α| (normsOf S w) P R + forcE2 e02C eiC |α| (normsOf S w)

/-- The region sups may be replaced by the verifier's Sobolev sups `sset(K_r)` (target of a WP-21d-type lemma, as
`EIS.derivedSups_statement`): under the E0 hypotheses, `RegSupHyp w (ssetSup e02C eiC (normsOf S w))`. -/
def E02_regSups_statement : Prop :=
  ∀ (S : Shrinker) (D : SlowData) (B : Finset ℝ) (w : ℝ → ℝ),
    -2.25 ≤ S.sigmaTip → S.sigmaTip ≤ -2.249 → EIReg D B w → E02Tip w →
      RegSupHyp w (ssetSup e02C eiC (normsOf S w))

/-! ### Printed statements (fully parenthesised; kept in the compile log) -/

set_option pp.parens true in
#print E0_block_statement
set_option pp.parens true in
#print E2_block_statement
set_option pp.parens true in
#print E02_hair_statement
set_option pp.parens true in
#print NumSpectral

end CWFlow.Hairclip.E02S
