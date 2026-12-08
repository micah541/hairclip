# cert5_lemmaU — independent arb verifier for the Lemma U numeric facts (module M10)

Python only (python-flint 0.9.0 `arb`/`acb`, 128-bit; exact rationals via `fmpq`; sympy only for the exact symbolic
derivatives of Prop. B′, printed through `certificates/arb_print.py`). No Lean was run. Written 2026-12-06 (Opus).

Files in this directory:

| file | what |
|---|---|
| `verify_lemmaU.py` | the verifier. It prints a per-fact PASS/FAIL table and exits 1 on any FAIL or INCONCL. |
| `lemmaU_cert.json` | outward-rounded bounds, citable by `@cert` tags (format below). The file is deterministic (no timestamps). |
| `verify_lemmaU.out` | the console output of the reference run (not pinned: it contains the runtime) |

Paper reference: `LU:n` = line n of `s1spec/writeup/lemmaU/bulk/fix27_texts_v44/lemmaU_v44.tex`
(sha256 `5535e826…16fe`). Certificates: CERT-U = `fix13_v37chain/t4_cert/out/U_cert_v36_pass2.json`
(`645b3a80…1517`, the pin in LU:48). Also used: `u1_ghat.json` (`6f9790f8…`), `u2_K.json` (`d559a3e4…`), `u34_primary.json`
(`a97046dc…`), CERT-Z = `t5_zone3/out/zone3_interface.json` (`9fcafb6b…`) and CERT-A = `t2_A/out/A_interface.json` (`c48791b2…`).
All of them sit under `s1spec/writeup/lemmaU/bulk/fix13_v37chain/`, and each sha256 is checked against its pin at start-up.

**Correction to `SCOPE_LEMMA_U.md` §5 item 7.** The two sources that scope marked as "not located" exist under
`archive/`:
* `archive/s1spec/writeup/step3_proof_v32/step3_proof_v32.tex` (sha256 `c35f79c6…2d8f`). Prop. B′ is at l.239–245, with
  Φ(U) and c_j.
* `archive/s1spec/writeup/step3_gap_v32/gonogo/L4_general_weight.md` (sha256 `c38b015d…e8c4`), which defines Γ_m, κ̃, κ̃₂
  and C_η. The note itself calls its §4 numbers float estimates.

## How to run

```
python certificates/cert5_lemmaU/verify_lemmaU.py
```

It takes 85–120 s on this host and stays under about 200 MB. It needs no Lean and no network.

## Result of the reference run (2026-12-06)

`counts: PASS 167, PASS-COND 60, INCONCL 0, UNVERIFIED 44, FAIL 0, FAIL-KNOWN 1`. Exit status 0.

The counts are table rows. Per-cell rows are counted one by one: 18 y_c-cells × (c₂, c₃, 5 sweeps) and 23 Lean literals.

Status meanings:
* **PASS**: recomputed here from the paper's definitions, and the stored value and the paper decimal are valid bounds.
* **PASS-COND**: recomputed here, but the computation consumes inputs that this verifier does not recompute. The row
  names those inputs.
* **UNVERIFIED**: not recomputed. Only provenance is checked: the paper decimal is an outward rounding of the stored
  value, and the copies in different files agree.
* **FAIL-KNOWN**: a wrong-side literal in a declaration that is already deprecated. It is reported but does not count
  toward the exit status.

### Findings

1. **Recomputed facts: everything PASSES. No stored value fails re-verification.** Several stored values are noticeably
   conservative. The verifier's rigorous bound is lower in each case:

   | quantity | stored value | cert5 value | why the stored value is higher |
   |---|---|---|---|
   | ∫W e^{−2σ} | 1.28799 | 1.2710233 | checked against mpmath: 1.27102326 |
   | L_max | 3.5352 | 3.4311853 | u2_K takes the sup over g ∈ [3·10⁵, 6.4·10⁵]; g = 6.4·10⁵ gives 3.5339 |
   | R | 11.593 | 10.786727 | follows L_max |
   | C_η | 13.376 | 13.193208 | same g-range reason |
   | C_A^D | 2.2429 | 2.2412440 | |
   | Σ_in(56) | 5.0892 | 5.0660048 | |
   | Σ_X(56) | 3.0081 | 2.9925533 | |
   | forcing Φ_j | | about 0.2% lower | follows ∫W e^{−2σ} |

   The sweeps are 0.1–1% lower in general. That is the gap between their left Riemann sums and grid cells and our
   exponential-rate step bound with branch-and-bound cell sups.
2. **(K2) closure, row U18, PASS-COND.** Prop. U's 𝔅_j is recomputed from the paper's formula (LU:261–275) for the late
   centre and all 18 present y_c-cells of [56, 253]. The computation uses cert5's own sweeps, launch constants, forcing,
   L_max, R, c_δU, Lemma N and the (R-sup) rule, and imports only the tables listed under "UNVERIFIED".
   * Every 𝔅_j ≤ B̂_j. The minimum slack is B̂/𝔅 = 1.0000677, at cell [168.67, 185], level 0.
   * CERT-U's own per-cell rows are reproduced to 0.1–0.2%; ours are lower. Without the improved sweeps, the late centre
     sits at the designed slack of 1 + 10⁻⁶.
   * U-fine (U19): max 𝔅 over [150,159] and [159,168.67] gives (4.87163e-6, 2.62612e-4, 0.0258192). This is at most
     the stored `ufine.Bhat` and at most Lean `BhFine` = (4.8722e-6, 2.6267e-4, 0.025848).
   * (K3) margins (U20) are all > 1. The minimum present M0 margin is ×2.22516, at [159, 168.67].
   * **Rows U24 and U25 repeat (K2) and U-fine using only the 6-significant-digit literals proposed for `NumU` below.
     Both still hold; the minimum slack is 1.0000640.**
3. **Paper versus certificate.** All 44 UNVERIFIED stored values have a paper decimal that is a valid outward rounding
   of the stored number (rows V01–V44). The CERT-U copies of Ĝ (from u1_ghat) and ΔR (from CERT-Z) agree with their
   sources (row V45).
4. **Lean constants versus certificate (rows L01–L23).** Every literal is on the safe side except one:
   * **L23, FAIL-KNOWN.** `LemmaU/Closure.lean:316` `ray_to_cyl` uses K₃ = `0.0541452`. The certified strip part is
     0.054145223354… (CERT-Z `cone_family.H6.at_Bhat_ref.cone.K3.parts.ufine`), and cert5 recomputes 0.054145224 from
     B̂^fine with zone3.py's formula. Use `0.0541453`. This was already noted in SCOPE §1.4, and `LemmaWStep2Hyp` is
     deprecated (GAPS snapshot).
   * The other two `ray_to_cyl` literals are safe: slope 0.1015028 ≥ 0.10150276 and K₂ 0.0476842 ≥ 0.047684179.
   * Several Lean constants are exactly equal to their certificate values, compared as exact rationals:
     `wminU = 0.73492` ≤ 0.7349216, `cdU ≤ 1.46343e-8` ≥ 1.4634274e-8, `SA.abar`, `SA.betabar`, and `SA.DL` =
     |λ̃ + p/4| = 3.2224577463e-6.
5. **Stored double of `launch.wmin`.** Its value is 0.7349215962207092, which is below the true w_min, so the division
   in `assemble_U.py` is on the safe side (U01b PASS).
6. The b-absorber factor (U11) is ×73.0, against "factor 71" in LU:122. The c′_j of Prop. B′ (U04) are below the paper's
   (0.0520, 0.1446, 0.4324): sup = (0.0519481, 0.1445016, 0.4319816), and c′₃ = 1.2795134 ≤ 1.2807.

### Not verified (UNVERIFIED rows), and why

| fact (paper ref) | where (key) | why not recomputed | what it would take |
|---|---|---|---|
| Ĝ_jk (6 entries), Y_next, budget slack (Step 1, LU:315) | CERT-U `Ghat`; u1_ghat `cases.primary.*` | needs the exact divergence-form tables of (A) (`archive/…/t2_A/base_ibp/rigor/tables_exact.pkl`) and the class weights of L4_general_weight.md §2–3 | a port of `ghat_design_arb.run` with Γ(Θφ), κ̃, κ̃₂ and the inner/outer foot adds |
| K_jk (10), footw (3), c₃₃, c₂₂₃ (Steps 3–5) | CERT-U `K`, `footw`, `c33`, `c223`; u2_K | branch-and-bound over the same tables with t ∈ [0,1], g ∈ [3e5, 6.4e5] | same tables, plus a 2-D (t, g) branch-and-bound |
| Γ_m(Θ), κ̃, κ̃₂ of Θ (LU:118, 139) | u1_ghat `weight.Theta` | 2-D sup over (s, σ) with infinite tails | only the φ-Leibniz step Θ → Θφ is redone (U12, PASS-COND) |
| zone III: N_k², Z1 box (b₀, b₁, b_z), ΔR, K^o, n_III (Step 8, LU:340–352) | CERT-Z; `ramp_U.json` | Lemma O members (D5a) and the outer-ramp K^o tables; outside Lemma U proper | a zone-III verifier, possibly a separate cert6 |
| Ê, (A)-interface keys A0_Rsup, Fg, κ°, γ′, EA0, Ĝ_core, Dsrc, C1_0 | CERT-U `supersolution.EA`; CERT-A `res.tight.*` | output of the Lemma S(A) chain | only the (R-sup) rule (U14), C0 and C1 (U15) are re-applied |
| ā = b̄, β̄ | verifier fin13v4c `mod_sups` | D1 outputs; these are hypotheses (U6) of Prop. U, not Lemma U facts | the D1 bridge (SCOPE P-d) |

### Conventions taken from the scripts

The scripts were read only for these points. The paper is terse on each of them.

* **Cells and their evaluation points.**
  * The 18 y_c-cells are CERT-U `launch.c23_cells`.
  * Sweeps, c₂ and Φ are evaluated at the left end of a cell. The paper proves they are nonincreasing in y_c (LU:208).
  * For c₃, σ runs over [ln(y_k/b), ln(1.5y_k/a)].
* **Values used for each centre.**
  * Ū = U₁(1.5·b) for a present cell, and U₁(84) for the late centre (LU:384).
  * The late centre uses y_c = 56.
* **Conservative factors taken from `assemble_U.py`.**
  * Δ_j = ΔR_j·D(253)φ(253) + ΔR^b_j. The paper notes this is a conservative double count (LU:357).
  * C_j = Γ₁(Θ) + |2j−1| + δ_{j2}, with the Γ₁ enclosure in place of 4.
  * Ê is the stored CERT-U `supersolution.EA` double. The verifier re-checks (K1) 𝒜(2) ≤ Ê by the rule.
* **ray-to-cylinder numbers (U23).** These re-implement `t5_zone3/zone3.py` l.150–207. LU:475 only quotes the results.
  s₀ = 0.08 is (H5).
* **L_max.** It is computed at the actual g = 361147. The stored value covers the g-range of u2_K, which is why it is
  larger.

## Inventory of the fixed-number facts of Lemma U

Classes:
* **(a)** already proved in Lean.
* **(b)** closed arithmetic: rationals, or exp/log/sqrt of rationals. Provable in Lean by `norm_num` plus exp/log
  bounds.
* **(c)** needs external interval arithmetic: sups over intervals, integrals, branch-and-bound.

Status is that of cert5. JSON keys are relative to `lemmaU_cert.json`.

| # | fact | paper | stored at (file: key) | class | cert5 | JSON key |
|---|---|---|---|---|---|---|
| 1 | w_min = W(0) ≥ 0.73492 | LU:93 | CERT-U `launch.wmin` | a (`Weight.lean` `WU_ge_wmin`) | PASS | `weight.wmin` |
| 2 | c_δU ≤ 1.46343e-8 | LU:80 | CERT-U `launch.c_dU` | a (`Profile.lean` `cdU_le`) | PASS | `profile.c_dU` |
| 3 | g = 361147; D(28) ≤ 1.5876, D(56) ≤ 1.0368, θ(28) ≤ 0.37011 ≤ 3/5, φ(28) | LU:94, (U2) | CERT-U `g`, `D28`, `D56`, `theta28` | b | PASS | `weight.*` |
| 4 | c′_j ≤ (0.0520, 0.1446, 0.4324) | LU:275; v32 l.245 | none (paper input) | c | PASS | `forcing.cprime_j` |
| 5 | ∫W e^{−2σ} ≤ 1.28799 | LU:Step 9 | u34 `launch.int_W_em2s` | c | PASS | `forcing.int_W_em2s` |
| 6 | forcing Φ_j (late ≤ (6.387e-9, 1.4169e-8, 3.8357e-8); per cell) | LU:275, Step 9 | CERT-U `launch.Phi`; u34 `present_cells[].Phi` | c | PASS | `forcing.Phi_late_j`, `numU_literals` |
| 7 | L_max ≤ 3.5352, R ≤ 11.593, C_η ≤ 13.376 | LU:Steps 4–5 | CERT-U `L_max`, `R_ratio`, `C_eta` | c | PASS | `ramp.*` |
| 8 | C_A^D ≤ 2.2429, q, q^D ≤ 0.018509, Δ^in ≤ (2.271, 2.384, 2.502)e-12 | LU:155–157 | CERT-U `launch.*` | c | PASS | `launch.*` |
| 9 | c₂, c₃ per y_c-cell (18 cells) | LU:146–148 | CERT-U `launch.c2`, `.c3` | c | PASS (36 rows) | `launch.<cell>.c2/c3` |
| 10 | sweeps Σ_in, Σ_E, S_X, Σ_X at y_c = 56 (5.0892, 0.30846, 1.5243, 3.0081) and per cell | LU:204–210 | CERT-U `sweeps.*`, `sweeps.per_yc` | c | PASS (72 rows) | `sweeps.yc<a>.*` |
| 11 | Σ_rs^(2) ≤ 4.3350e-3 and per cell | LU:207 | CERT-U `sweeps.Sigma_rs` | c, uses Ĝ₂₂ | PASS-COND (18) | `sweeps.yc<a>.Sigma_rs2` |
| 12 | (R2) margin ≥ 28.231; (R<2) ≥ (4.432, 6.697) | (U2) | CERT-U `rate_margin`, `R_lt2_margin` | b given Ĝ | PASS-COND | `rates.*` |
| 13 | b-absorber c⁻K_b ≥ 2b̄(C₂ + K_b/28) (factor 71) | LU:122 | none (asserted in assemble_U) | b given Γ₁ | PASS-COND | `rates.b_absorber_factor` |
| 14 | Γ_m(Θφ) ≤ (4.0000358, 16.000322, 64.00218) | LU:139 | CERT-U `Gamma` | b given Γ_m(Θ) | PASS-COND | `weight.Gamma_Thetaphi_m` |
| 15 | Γ_m(Θ), κ̃, κ̃₂ | LU:118, 139 | u1_ghat `weight.Theta`; CERT-U `kappa`, `kappa2` | c | UNVERIFIED | — |
| 16 | Ĝ_jk (6), Y_next (3), level-2 budget slack 0 | LU:315, tab:cert | CERT-U `Ghat`; u1_ghat | c | UNVERIFIED | — |
| 17 | K_jk (10), footw (3), c₃₃, c₂₂₃ | LU:Steps 3–5 | CERT-U `K`, `footw`, `c33`, `c223` | c | UNVERIFIED | — |
| 18 | N̄² at β = 2 ≤ (0.071471, 0.33011, 5.0426); N̄² ≤ 4·N2_ref | LU:67, 72 | CERT-U `supersolution.N2` | b given n_III | PASS-COND | `lemmaN.*` |
| 19 | (K1) 𝒜_j(2) ≤ Ê ≤ (1.2004e-6, 1.0442e-4, 0.056789) | LU:113, 117 | CERT-U `supersolution.EA`, `K1_ok` | b given CERT-A | PASS-COND | `K1.A2_j` |
| 20 | C0 ≤ (1.1328e-6, 1.6626e-4), C1 ≤ (1.5226e-9, 5.5258e-8); late data terms 𝒟 | LU:187, 193, 217 | CERT-U `supersolution.C0/C1`, `data_terms_late` | b given CERT-A | PASS-COND | `lemmaD.*`, `propU.late.D_k` |
| 21 | ΔR^b ≤ (2.60e-12, 3.18e-9, 4.25e-8) | LU:129 | CERT-Z `DeltaR_b` | b given N² | PASS-COND | `outer.DeltaR_b_j` |
| 22 | ΔR, N_k², Z1 box, n_III, K^o | LU:340–352 | CERT-Z; `ramp_U.json` | c | UNVERIFIED | — |
| 23 | τ_III ≤ 4.0708 | LU:370 | CERT-Z `tau_III` | b | PASS | `zone3.tau_III` |
| 24 | **(K2)** 𝒰_j(2) ≤ B̂ = (4.8735e-6, 5.5941e-4, 0.36712), late centre + 18 cells | LU:118, 127 | CERT-U `supersolution.Bhat`, `K2_ok` | c (closure) | PASS-COND | `propU.<centre>.B_j`, `Bhat.*` |
| 25 | U-fine B̂^fine ≤ (4.8722e-6, 2.6267e-4, 0.025848) | LU:474–477 | CERT-U `ufine.Bhat` | c (closure) | PASS-COND | `ufine.Bfine_j` |
| 26 | (K3) window margins: late M1 ×2.353, M0 ×4.893, M0z ×12.99; present M1 ×2.770, M0 ×2.225, M0z ×14.37 | LU:119, 127 | CERT-U `margins` | c (closure) | PASS-COND | `K3.*` |
| 27 | M1z checks: S₁(2B̂) ≤ 0.28593; b₁ + pU₁(379.5) ≤ 0.50786; core 0.52 + pU₁(60) + pc_δU 60^p < 0.534 | LU:254, 356 | CERT-U `supersolution.M1z_hyp_check`; u1_ghat `M1z_core_check` | b | PASS / PASS-COND (b₁ imported) / PASS | `M1z.*` |
| 28 | U-fine → H6 strip: K₂ ≤ 0.046957, slope 0.1015028, K₂.ufine 0.0476842, K₃ strip ≤ 0.054146 | LU:475; LO:79–94 | CERT-Z `ufine`, `cone_family.H6.at_Bhat_ref` | b given (H5) | PASS-COND | `zone3.*` |
| 29 | ā = b̄ = 2.14039e-7, β̄ = 2.35488e-9 | LU:59 | verifier `mod_sups`; CERT-U `inputs` | hypotheses (U6) | UNVERIFIED (not Lemma U facts) | — |
| 30 | H₂, H₃, α₁ = 1.5e-4, s₀ = 0.08 | LU:148, 255; LO:52 | hand-off | hypotheses | not certificates (GAPS rule 1) | — |
| 31 | loop gain ≤ 0.039036 | LU:141 | CERT-U `loop_gain` | diagnostic only, not an input | not checked | — |

## JSON format (`lemmaU_cert.json`) and `@cert` usage

Each leaf has the form `{arb, decimal, double, bound, status, [paper], [stored], [note]}`.
* `bound: "up"` means the true quantity is ≤ `decimal`, and `decimal` is at least the upper end of `arb`.
* `bound: "lo"` means the true quantity is ≥ `decimal`.

`numerics_table.py` reads these leaves directly. It uses the `arb` interval and the `bound` direction; this was tested
with its `read_raw`. Example tags:

```
@cert file=certificates/cert5_lemmaU/lemmaU_cert.json key=launch.CA_D raw=2.2412439671645137 lit=2.24125 dir=up kind=c
@cert file=certificates/cert5_lemmaU/lemmaU_cert.json key=sweeps.yc56.Sigma_in raw=5.066004744124815 lit=5.06601 dir=up kind=c
@cert file=certificates/cert5_lemmaU/lemmaU_cert.json key=weight.wmin raw=0.7349215962207093 lit=0.73492 dir=down kind=c
```

Key components contain neither `.` nor `/`. The cell [159, 168.67] is spelled `c159_16867o100`.
`numU_literals.values` holds the 223 proposed NumU literals as plain decimal strings, for example
`numU_literals.values.CA_D = "2.24125"`. A tag on such a key carries no certificate direction of its own, so prefer the
structured leaves.

## Proposed `NumU` (Lean syntax; PROPOSAL, NOT COMPILED, for the Lean agent to install)

`Spec.lean` takes `NumU : Prop` as a parameter. The proposal below makes it an explicit conjunction of statements about
fixed real numbers only: nothing about γ, B, τ or the trajectory.
* Class (a) facts (w_min, c_δU) are already Lean theorems and are left out.
* Class (b) facts (D(28), θ(28), τ_III, …) should be `norm_num` lemmas, not `NumU` fields.
* The literals are `numU_literals.values`. They should be generated into Lean by a small script, as
  `SAD1/NumD1.lean` + `gen_numd1.py` do.

```lean
-- PROPOSAL — NOT COMPILED.  Suggested file: lean/CWFlow/Hairclip/LemmaU/NumU.lean
import CWFlow.Hairclip.LemmaU.Profile
namespace CWFlow.Hairclip.Step3.LemmaU.NumU
open Real Set
noncomputable section

/-! ### The fixed real numbers (Lean definitions of the paper's quantities; no trajectory data) -/
def Dphi (y : ℝ) : ℝ := DU (Real.log y) * phiU (Real.log y)            -- D φ at y = e^s
def cMinus : ℝ := 1 / 4 - SA.abar
def WpW (σ : ℝ) : ℝ := deriv WU σ / WU σ
def thetaU (y : ℝ) : ℝ := gU / (y ^ 4 + gU)
/-- `m̄_F(y_c, x) = sup_{y ∈ [28,56]} F y · W(ln(y/y_c) − x)` (LU:203) -/
def sweepSup (F : ℝ → ℝ) (yc x : ℝ) : ℝ := ⨆ y : Icc (28 : ℝ) 56, F y * WU (Real.log (y / yc) - x)
def sweep (F : ℝ → ℝ) (yc : ℝ) : ℝ := (∫ x in Ioi (0 : ℝ), sweepSup F yc x) / cMinus
def F_in (y : ℝ) : ℝ := deriv (fun s => etaU (Real.exp s) ^ 2) (Real.log y) * Dphi y * y / 28
def F_E (y : ℝ) : ℝ := (28 / y) ^ 3 * Dphi y
def F_X (y : ℝ) : ℝ := Dphi y * y / 28
def F_rs (G22 : ℝ) (y : ℝ) : ℝ :=
  (y ^ 4)⁻¹ * max 0 (G22 * DU (Real.log y) - (1 - 4 * SA.abar) * gU) * etaU y ^ 2 * phiU (Real.log y) * y / 28
def SX (yc : ℝ) : ℝ := sweepSup F_X yc 0
def CAD : ℝ := ⨆ y : Icc (28 : ℝ) 350, WU (Real.log (y / 56)) * Dphi y * y / 28
def qD : ℝ := Dphi 350 * (∑' i : ℕ, WU (Real.log (350 / 56) + i * ell1)) / WU 0
def DeltaIn (j : ℕ) : ℝ := pExp ^ (2 * j) * cdU ^ 2 *
  ∫ s in Real.log 28..Real.log 350, WU (s - Real.log 56) * DU s * phiU s * Real.exp (2 * pExp * s)
def c2 (yc : ℝ) : ℝ := ⨆ y : Icc (28 : ℝ) 60, WU (Real.log (y / yc)) * Dphi y * y / 28
def yk (k : ℕ) : ℝ := 50 * (3 / 2) ^ k
def c3 (a b : ℝ) : ℝ := ∑ k ∈ Finset.range 5,
  (⨆ σ : Icc (Real.log (yk k / b)) (Real.log (3 / 2 * yk k / a)), WU σ) * (3 / 2 * yk k / 28) * Dphi (yk k)
def intWe : ℝ := ∫ σ, WU σ * Real.exp (-2 * σ)
/-- Prop. B′ of v3.2 (step3_proof_v32.tex l.241): `Φ(U)`, and `D = p U d/dU` (U ∝ y^p). -/
def PhiB (U : ℝ) : ℝ := pExp * (pExp - 1) * U / (1 + U ^ 2) ^ 2 - 3 * pExp ^ 2 * U ^ 3 / (1 + U ^ 2) ^ 3
def DopSub (c : ℝ) (F : ℝ → ℝ) : ℝ → ℝ := fun U => pExp * U * deriv F U - c * F U
def cPrime (j : ℕ) : ℝ :=
  ⨆ U : Ioc (0 : ℝ) (1 / 10), |((DopSub 4)^[j] (DopSub 2 (DopSub 3 PhiB))) U| / U
def Lmax : ℝ := ⨆ y : Icc (28 : ℝ) 56, (4 + 4 * thetaU y + Kb / y - WpW (Real.log (y / 56)))
def Ceta : ℝ := ⨆ t : Icc (0 : ℝ) 1, let y := 28 * 2 ^ (t : ℝ); let e := sstep t;
  let e1 := deriv sstep t / Real.log 2; let e2 := iteratedDeriv 2 sstep t / Real.log 2 ^ 2;
  max |-(4 + 4 * thetaU y + Kb / y - WpW (Real.log (y / 56))) * (e * e1) + (e1 ^ 2 + e * e2)|
      |-(4 * thetaU y + Kb / y) * (e * e1) + (e1 ^ 2 + e * e2)|

/-- the 18 y_c-cells of CERT-U `launch.c23_cells` -/
def cellLo : Fin 18 → ℝ := ![56, 60, 64, 70, 76, 84, 92, 100, 110, 120, 130, 140, 150, 159, 168.67, 185, 200, 220]
def cellHi : Fin 18 → ℝ := ![60, 64, 70, 76, 84, 92, 100, 110, 120, 130, 140, 150, 159, 168.67, 185, 200, 220, 253]

/-- The literal table: generated from `lemmaU_cert.json` `numU_literals.values` (223 decimals). -/
structure Lits where
  CAD qD intWe Lmax Ceta G22 : ℝ
  Din cPrime : Fin 3 → ℝ
  c2 c3 Sin SE SX SigX Srs : Fin 18 → ℝ
  -- imported tables (NOT certified by cert5; see Part 2):
  Ghat : Fin 3 → Fin 3 → ℝ
  K : Fin 3 → Fin 4 → ℝ
  footw : Fin 3 → ℝ
  c33 c223 : ℝ
  outer : Fin 3 → ℝ
  EA : Fin 3 → ℝ
  C0 C1 : Fin 2 → ℝ

/-- Part 1 — certified by cert5 (PASS rows; class (c), sups/integrals of explicit functions). -/
def NumUPrim (L : Lits) : Prop :=
  CAD ≤ L.CAD ∧ qD ≤ L.qD ∧ intWe ≤ L.intWe ∧ Lmax ≤ L.Lmax ∧ Ceta ≤ L.Ceta ∧
  (∀ j : Fin 3, DeltaIn j ≤ L.Din j ∧ cPrime j ≤ L.cPrime j) ∧
  ∀ i : Fin 18, c2 (cellLo i) ≤ L.c2 i ∧ c3 (cellLo i) (cellHi i) ≤ L.c3 i ∧
    sweep F_in (cellLo i) ≤ L.Sin i ∧ sweep F_E (cellLo i) ≤ L.SE i ∧ SX (cellLo i) ≤ L.SX i ∧
    sweep F_X (cellLo i) ≤ L.SigX i ∧ sweep (F_rs L.G22) (cellLo i) ≤ L.Srs i

/-- Part 2 — NOT certified by cert5 (UNVERIFIED rows): the divergence-form tables of Steps 1–5 (Ĝ, K, footw, c₃₃,
c₂₂₃, and Ĝ₂₂ = L.G22), zone III (ΔR, N², Z1), and the (A) data (Ê, C0, C1). Their Lean definitions do not exist
yet (they depend on how M11–M15 state the energy identity). Kept as one named obligation until a verifier exists. -/
opaque TablesU (L : Lits) : Prop

/-- Part 3 — closure arithmetic over the literals only (class (b); cert5 rows U24/U25 check it in arb):
for the late centre and every cell, Prop. U's `𝔅_j(L, cell) ≤ B̂_j`, and on the cells [150,159], [159,168.67]
`𝔅_j ≤ BhFine j`. `propUSum` is a Lean transcription of LU:261–275, using only `L`, `pExp`, `cU`, `alpha1`,
`SA.abar`, `gU`, `Kb`, the hand-off thresholds `H2thr`, `H3thr` and `wminU`. -/
opaque propUSum (L : Lits) (late : Bool) (i : Fin 18) (j : Fin 3) : ℝ
def BhatLit : Fin 3 → ℝ := ![4.873430319479918e-6, 5.594034731993234e-4, 0.36711511632296523]
def ClosureU (L : Lits) : Prop :=
  (∀ j, propUSum L true 0 j ≤ BhatLit j) ∧ (∀ i j, propUSum L false i j ≤ BhatLit j) ∧
  ∀ i : Fin 18, 150 ≤ cellLo i → cellHi i ≤ 168.67 → ∀ j, propUSum L false i j ≤ BhFine j

/-- `NumU` for `Spec.lean`: the literal table `numULits` (generated) and the three parts. -/
def NumU : Prop := ∃ L : Lits, NumUPrim L ∧ TablesU L ∧ ClosureU L
```

Notes on the proposal:
* `opaque` marks the two pieces whose Lean form must be decided together with M11–M18. Replace `TablesU` with
  explicit inequalities once the table quantities exist as Lean `def`s.
* `ClosureU` is a statement about rationals and square roots, including x^{3/4} in 𝒮₃₃. It can also be proved in Lean
  with `norm_num` and `Real.sqrt` bounds. Before doing so, check that the 6-digit literals are sharp enough: U24
  confirms they are, with slack 1.0000640.
* Using `∃ L` keeps the literal table out of the statement. Alternatively, fix `L := numULits` concretely, so that
  `@cert` tags sit on each field of the generated `numULits`. This is recommended because `numerics_table.py` can then
  audit every literal.

## Wiring (for the lead to review; not applied)

`certificates/verify_all.py`:
* Add to the docstring list: `  5b. certificates/cert5_lemmaU/verify_lemmaU.py`.
* In `main()`, after the `cert4_step4` line:

```python
    run_step("cert5_lemmaU", [py, str(CERTS / "cert5_lemmaU" / "verify_lemmaU.py")], summarize_tail=True)
```

`certificates/MANIFEST_addendum.json`: add these entries to `"pinned_files"`. The JSON is regenerated byte-identically
on every run: no timestamps, `\n` line ends, flint 0.9.0 at 128 bits.

```json
  {
   "path": "certificates/cert5_lemmaU/lemmaU_cert.json",
   "sha256": "4e946d6dea34352ed3e6ac6e7bd725abfbec6844e5fd9214e0d31ff42342c6d5"
  },
  {
   "path": "certificates/cert5_lemmaU/verify_lemmaU.py",
   "sha256": "a8f81fef319344ee7864a68bd2d9648828ac7aec67963b544a17a0a13d3c0f2b"
  }
```

Pinning `lemmaU_cert.json` there also satisfies the `--require-pin` check of `numerics_table.py`, once `@cert` tags cite
it.
