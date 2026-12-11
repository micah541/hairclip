# LU_PLAN: the remaining Lemma U Lean track (Prop. U = U-crude + U-fine)

Dec 10, 2026. Read-only design. No Lean was compiled and no repo file was edited.
- Python: one read-only check (§4 F-9: the sweep lists are nonincreasing), nice 19, < 100 MB.
- Repo: `/mnt/c/Users/micahw/hairclip`, HEAD 8043db9, plus the untracked compiled files of U12/QH/QHO and the patched `Spec.lean`.
- Path conventions:
  - `LU:n` = `s1spec/writeup/lemmaU/bulk/fix27_texts_v44/lemmaU_v44.tex`, line n (the latest Lemma U text);
  - `H/…` = `lean/CWFlow/Hairclip/…`;
  - `UX:n` = `s1spec/step3nl_v4c_uexport/tools/u_exact.py`, line n (the exact closure that replay_v2 runs).

## 0. Answer first

- **What is left.** Two theorems, plus small glue:
  - `uCrude_statement NumUCanonO … B K`;
  - `uFine_statement NumUCanonO … B K`.
  - Both are for every `B` and for every `K` whose `Eh, Bh, C0, C1` are those of `hairK`. This covers `Cells.bsConsts A15 τ₁ hairK` (EndgameCanon5) and `bsConsts … K₀` (LOB3/LOMain).
  - Everything else Prop U consumes already exists:
    - every trajectory input is a *premise* of the statement (`UInputs`, `BS σ`);
    - every certificate is in `NumUCanonO` (QH + QHO);
    - the launch is proved (U12);
    - Lemma dU, Prop. B′ and Lemma W are proved (`Profile`, `WindowSob`).
- **No new certified numbers are expected.** Two Python gates come first:
  - **G-PU** fixes the final per-cell arithmetic in Lean shape. It is a replay of `UX:61–137`, which already passes.
  - **G-K** checks that the Lean-derived coefficient majorants are dominated by the certified `comps` and by the Ĝ DAG inputs.
  - If G-K fails anywhere, a re-export of Kraw/Kz/Ko (new certified numbers) is needed. That is the one place where new numbers could appear.
- **Size.** About **15–30k Lean lines**, of which 1.5–3k are generated, plus ~1k Python. That is **40–80 agent-h** including reviews.
  - The base-term units M5 (Steps 1–2 at three levels) are the big, high-risk part. They are the analogue of D1's PW0–PW2, which came to 18k lines.
- **First wave (§5):**
  1. PU-S: statement layer plus the assembly skeleton;
  2. G-PU: Python plus a generated `PUArith`;
  3. M1: weight jets;
  4. M2+M3+M10: v-equation, forcing and box.

## 1. Exact Lean statements still to prove

### 1.1 Targets (Spec, unchanged)

**T1, U-crude.** `H/LemmaU/Spec.lean:180`, `uCrude_statement NumU S Ds γ θ₀ B K`:

    NumU → ∀ σ, BS S Ds γ θ₀ B K σ → UInputs B K σ →
      ∀ τ ∈ Icc B.τ₁ σ, ∀ ρ, Launched B.lam1 B.lam B.τ₁ τ ρ → ∀ j < 3,
        energyU B.lam1 (B.lam τ) ρ (B.v τ) j ≤ K.Bh j

Theorem to write:

    theorem uCrude_holds (S Ds γ θ₀ B) (K : BSConsts)
      (hK : (∀ j, K.Eh j = hairK.Eh j) ∧ (∀ j, K.Bh j = hairK.Bh j) ∧ (∀ k, K.C0 k = hairK.C0 k) ∧ (∀ k, K.C1 k = hairK.C1 k)) :
      uCrude_statement NumUCanonO S Ds γ θ₀ B K
- `K` is free in the Spec def. The statement is false for an arbitrary K (for example K.Bh = 0), so it must be pinned as above.
- `Eh, C0, C1` could be weakened to `≤`, but `Bh` must be `=`: it enters both sides, as the neighbour term 2B̂ in launch (b) and as the conclusion.
- `bsConsts` keeps `Eh/Bh/C0/C1` by definition (`H/Cells/BSBridge.lean:44`), so `hK` holds by `rfl` there.

**T2, U-fine.** `Spec.lean:187`, `uFine_statement NumU … B K := NumU → ∀ σ, BS σ → UInputs B K σ → UFine B BhFine σ`.
- `UFine` is defined at `H/BSMembers.lean:268`: present centres ρ ∈ [150, 168.67]λ₁, `energyU ≤ BhFine j`, BhFine at `Spec.lean:51`.
- Theorem `uFine_holds` takes the same `hK`.

### 1.2 Consumers to rewire (glue)

| consumer | premise to discharge | new glue |
|---|---|---|
| `H/Glue/EndgameCanon5.lean:103-107` | `hNum : NumU`, `hUc : ∀ τm P, ModPath → uCrude_statement NumU … (bsConsts A15 τ₁ hairK)` | `EndgameCanon6`, with `NumU := NumUCanonO` (a certificate premise, like `NumD1`) and `hUc := uCrude_holds` |
| `H/Zone3V2/LOMain.lean:67-69`, `LOB3.lean:163` | `hUc`, and `hUF : ZG.UFineObl …` (`ZGlueB4.lean:26`) | `uFineObl_bsCanon`: `uFine_holds` + `A3.uInputs_bsCanon` (`H/Glue/A3Improve.lean:368`) + `ZoneIIIData.boxIII/.ramp` (from `hZ`) + `Bf = BhFine` (`H/Zone3V2/Lit.lean:52` vs `Spec.lean:51`; same literals, `funext; rfl`) |
| `Spec.lean:302` `b3bc_improve_of_uCrude` | already takes `hUc, hUf` | none |

### 1.3 Objects T1/T2 consume (all exist)

**Premises inside the statement.**
- `UInputs` (`Spec.lean:166`), with these parts:
  - `lam1Pos` 87, `alpha1` 91, `lamPos` 94, `frame` 97, `modAB` 101 (|a|, |b| ≤ ā);
  - `alphaMod` 107 (Lemma dU), `smooth` 114 (joint C^∞ on the moving region);
  - `slopeEq` 121 (`SA.SlopeEqAt`, `H/SA/Defs.lean:134`);
  - `saData` 129 (E^A ≤ Ê, and the Lemma-D windows k = 0, 1 with `K.C0/K.C1`);
  - `zoneIIIBox` 139 (pad 0.10032 / 0.42016 / 0.014306), `rampNorms` 145 (`rampN2` = the pad N²);
  - `handoffH2/H3` 156/160.
- `BS σ` (`BSMembers.lean:257`) supplies:
  - `MemB2` 214: core box, |v_A| + |d| ≤ 0.0153;
  - `MemB3Ubc` 228: zones I/II box;
  - `MemB3Ua` 223: the neighbours at 2B̂, used in launch (b) at τ_ρ and in Lemma W for |z₁| ≤ M₁ᶻ.

**Certificates.** `NumUCanonO` (`H/LemmaU/QOuterDelta.lean:611`) = `NumUHair QHair ∧ QLink QHair ∧ QLinkOuter QoHair`. Through `numUCanonO_link` (:614) it gives:
- the sweeps, via `SweepCert` (`QHLink.lean:372`);
- the 97 meaning links (`QLink`, `QHLink.lean:30`);
- the launch links;
- `QLinkDelta` (Δ_j ≤ outer_j, `QOuterDelta.lean:599`).

**Proved tools.**
- From U12:
  - `Launch.launch_cell` (`Launch.lean:159`): the per-cell bound c₂H₂ + c₃H₃;
  - `launch_holds` (:342).
- From QH:
  - `QHGhat` `E_Ghat_jk`, `E_Ynext_j` and `xLit` (:699–724), with `PE.eval_mono`;
  - `QHFold` `Kf_jk_le`, `c33f_le`, `c223f_le`.
- From QHO:
  - `QOuterDelta` `DeltaOTrue_j_eq/_le`, `OuterPad`;
  - `QOuterConsumer`: `thPhiOut_le_DPO`, `abs_deriv_chiC_le`, `iteratedDeriv_chiSqC_eq`, `z1_abs_le_pad`, `ramp_ends_null`, `OuterFrame'` (:111).
- From `Profile`:
  - `lemma_dU_num` (:245, |∂ˢᵏδU| ≤ pᵏ c_δU yᵖ);
  - `propB'` (:80);
  - `cdU_le` (:50).
- From `WindowSob` / `Weight`:
  - `windowSobolev` (:142);
  - `PsiU_window_ge` (`Weight.lean:115`);
  - `WU_ge_wmin` (:73).
- From `Toolkit2`:
  - `cmp` (`Comparison.lean:140`, continuous densities);
  - `layer_cake` (`LayerCake.lean:32`);
  - `SupFree.cubic_le/quartic_le` (:39/:99);
  - `WindowSobolev.sq_le_of_energy` (:91).
- From `SAD1`:
  - `DivAlg/DivAlg2` (`divForm_j_i`, generic weight jets `X`, breakpoints `Bk`; TAB PASS = `tables_exact.pkl` at Ξ = εΨ, `U_GATE` §2);
  - `UEq.calG_decomp` (`UEq.lean:141`) and `EnergyIdT` (:141) as templates;
  - `SAD1/Coef` (coefficient jets).

## 2. Unit DAG

**Legend.**
- **New numbers?** "none" means only closed arithmetic over existing field literals.
- **gate** means a Python check must pass before Lean starts.
- Line counts are Lean lines unless noted. Risk: L / M / H.

| unit | files (new, `H/LemmaU/`) | content (paper) | inputs | outputs | lines | risk | new numbers? |
|---|---|---|---|---|---|---|---|
| **PU-S** statements | `PUForm.lean`, `PUSpec.lean`, `PUAssembly.lean` | (a) `CellData`, and `centreB j : CellData → ℝ` = `UX:87–122` verbatim: Ek, J = ε(28)Σ_E, 𝒟_k, 𝒳₁..₃ (with `min`), J_F, J_G, P₂, S33, T223, coupling GH·(J·Ek + D28φ28·B_k/s_k), b-coupling, outer, (√tot + Φ)²; the late launch `UX:124`; Φ_j `replay_v2.py:98`. (b) Fork specs as `Prop`s (as D1's `PW2Spec`): `UReg` (regularity record from `UInputs`), `EnergyIdSpec j`, `BaseSpec j`, `InnerSpec j`, `ConvSpec`, `OuterSpec j`, `ForcSpec j`, `BoxSpec`. (c) `PropULevel` (LU:247–278 **with** the retained terms s_j∬… and the b-absorber term; Step 7 needs them) and `propU_of_specs` (Step 10 via `cmp`; levels in order 0, 1, 2) | Spec, `UX` closure, LU Steps 0–10 | the statements every fork proves; `propU_of_specs` proved | 900–1500 | M (fidelity: the specs must match replay_v2 node for node) | none |
| **G-PU** gate + `PUArith` | `tools/gen_puarith.py` (in `TAKEOVER/LU_PU/`), `PUArith.lean` (generated) | Python: `UX.closure` re-run in Lean shape. Rational sqrt witnesses (≥ 15 digits for U-fine, rooms ×1.0000022 / ×1.0000102 / ×1.00077), the `min`, couplings. Also checks the sweep lists are nonincreasing (done: 0 increases ×4). Lean: `centreB_mono` (true data ≤ literal data ⇒ B ≤), 19 cells × 3 `centreB j (cellLit c) ≤ Bh j`, 2 U-fine cells ≤ BhFine, (R<2), (R2), θ(28) ≤ 3/5, b-absorber ≥ 71, the budget 3/2 + 5·(2/25)(9/10) + 1/10 ≤ 2, Φ_j per cell | `PUForm`, `u_export.json`, `NumUHair` literals | the closed arithmetic of (K2) and U-fine | Python 300–500; gen 1.5–3k; hand 200–400 | L–M (U-fine rooms: the Lean route must reproduce `UX` *exactly*) | none (replay_v2 already PASS) |
| **M1** WeightJets | `WeightJets.lean`, `WeightBridge.lean` | Ψ_ρ(·, τ) ∈ C² with C^∞ off `Bk = {ln28, ln56, ln(253λ₁/λ), ln(379.5λ₁/λ)}`. Jets `X₀..X₃` in the form `divForm` needs. Split Ψ⁽ᵐ⁾ = base + rem^η + rem^χ (disjoint ramps from λ ≤ λ₁; LU:288). (Dφ)′/(Dφ) = −4θ − K_b e^{−s}. ∂_τΨ = −c ∂_s[χ²W]η²Dφ (LU:121). W increasing on (−∞, ℓ₁/2] and decreasing beyond (`WU_symm`). η bridge (`etaU` clamped = `etaSqP` on the open ramp; R_QH §1). Coordinate identities Θφ = `ThPhiIn w gU s` at w = s_ρ − ln56 and = `ThPhiOut w gU v s` (QHDefs:116, QLinkOuter:56); `WtDom` membership for τ ≥ τ_ρ | `PsiU` (Defs2Far:237), `QOuterConsumer.chiC` | the weight facts for M4–M7 | 700–1100 | L–M | none |
| **M2** VEq | `VEq.lean` | v-equation from `slopeEq_input` + `propB'_transport`: ∂_τ v = −(¼ − a − b cθ e^{−s})∂_s v − e^{−4s}Lop[G(v+U₁) − G(U₁)] + R̂. calG decomposition at U₁ ("U_j in the A-coefficients", LU:299), copied from `UEq.calG_decomp` with `Uprof α(τ)` → `U1At`. The j-fold ∂_s jets of the equation (template `UEqT`, `EnergyIdT` jets) | `UInputs` (smooth, slopeEq, frame) | the PDE for z_j | 500–900 | M | none |
| **M3** Forcing | `Forcing.lean` | Step 9 (LU:359). ‖∂ˢʲR̂‖_Ψ ≤ φ_j(τ) and ∫_{τ_ρ}^τ φ_j ≤ Φ_j(y_c). c′ derivative calculus [L]: the rational function `cpF j` = (D−4)ʲ(D−2)(D−3)Φ(U)/U with D = pU d/dU; then `QLink.cprime_j` (route [C]). `int_W_em2s`, `exp_0p6`, U_max = 0.09 ([L], from α₁ and 379.5^p); ∫ y_ρ^{−k} ≤ y_c^{−k}/(kc⁻) | M2, QLink | `ForcSpec j` | 400–800 | M | none |
| **M10** Box | `UBox.lean` | (U1) on the whole support (LU:250). Core and ramp: `MemB2.f0/f1/s0` + |z₁| ≤ 0.52 + pU₁(60λ) ≤ M₁ᶻ. Zones I/II: `MemB3Ubc` + |z₁| ≤ S₁(2B̂) ≤ 0.534 via `windowSobolev` on the cover of LU:384 (closed arithmetic S₁(2B̂) = 0.28735). Zone III: `zoneIIIBox_input` + `z1_abs_le_pad`. Also U_ramp ≤ 1/80 and U_max ≤ 0.09 | BS, UInputs | `BoxSpec` | 300–600 | L | none |
| **G-K** gate (sympy, Python) | `TAKEOVER/LU_GK/` | Termwise check that the coefficient functions Lean will produce (M2's calG × DivAlg tables × Faà di Bruno with the box) are dominated by (i) `NumUHairComps` (inner Kraw/Kz, `comps_sha256`), (ii) `comps_Ko_*` (QLinkOuter), and (iii) the 25 inputs of the Ĝ DAG (`PE.inputNames`). Also fixes the *exact* class list per level, including the structural zeros of levels 0 and 1 (R_QHO F-2(f)) | M2 design, `tables_exact.pkl`, `divform_L012.json` | PASS, or a list of comps to re-export | Python 400–700 | M | **only if it FAILS** (then a Kraw/Kz/Ko re-export stage; ask Micah) |
| **M4a** Lemma T | `TransportU.lean` | LU:110–138, (i)–(iv): co-moving cancellation (exact); signs; the b-term with C_j = Γ₁(Θ) + \|2j−1\| + δ_{j2}; the cutoff parts (c⁺_b; Δ^{R,b} via the eedge identity) | M1, M2 | `TransportSpec j` | 500–900 | M | none |
| **M4b** EnergyId{0,1,2} | `EnergyIdU{0,1,2}.lean` | Step 0 (LU:281–289): `HasDerivAt (τ ↦ energyU … j)`. The moving weight and the moving upper limit are handled by extending the integrand by 0 (Ψ = 0 for r ≥ 379.5λ₁) and differentiating on a fixed local interval. Then substitute the PDE (M2) and apply `divForm` at X = jets of εΨ (M1), with the Finset `Bk`. The result is transport + b-term + Σ CZ-pairs + forcing pairing | M1, M2, M4a, `DivAlg/DivAlg2` | `EnergyIdSpec j` | 1.5–2.5k | **H** (non-rectangular smooth region; τ-dependent breakpoints) | none |
| **M5** Base{0,1,2} (3 forks) | `BaseU{0,1,2}*.lean` | Steps 1–2 (LU:293–318): base pairs with the A-box (`Fa/Fb` base fields × Γ_m(Θφ)); L⁴ identity I1 with M₁ᶻ; {2,3,3} IBP; interpolation with κ̃₂; Young into Y; **merged Young per column at level 2 with ε = 1/10** (reserve 1/25); the inner/outer foot data F_in, F_out (one reserve step, LU:303–310). The result has exactly the **`E_Ghat_jk` / `E_Ynext_j` DAG form at the true input vector** (QHGhat), plus the rates (R2) and (R<2) | M1, M2, M4b, M10, QHGhat, G-K | `BaseSpec j` | **4–8k** | **H** (the D1 analogue PW0–PW2 = 18k; level 2 is the zero-slack/merged level) | none |
| **M6a** InnerK{0,1,2} | `InnerU{0,1,2}*.lean` | Steps 3–5 (LU:320–331): rem^η pairs ≤ kerK per unit εΘφ. Pointwise: true coefficient ≤ literal comps (G-K), then `kerK` monotone in comps and Y, then `QLink.Kraw/Kz` → `Kf_jk` (QHFold). Cubic (2,2,2) and (2,2,3) via `SupFree` with L_max and R_ratio (R from L_max, route [L], exp(3.43119 ln2) ≤ 10.7868). Foot C_η, footw | M1, M4b, M10, G-K | `InnerSpec j` | 2–3.5k | H | none (if G-K passes) |
| **M6b** Conv / sweeps | `ConvU.lean`, `SweepSum.lean` | Step 6 + Prop. Xterm (LU:213–223, 333). Ramp geometry: Θφ/ω ≤ m̄(y_c e^{c⁻(τ−τ_ρ)}) (needs W increasing, M1). **Step-majorant Abel lemma** (discrete layer cake for a nonincreasing step function; avoids AC of the true m̄). Closed sums Σ_in, Σ_E, Σ_X, S_X, Σ_rs from `SW_k/ST_k` with ln r ≤ (r − 1/r)/2. Minkowski with δU (𝒳₂, 𝒳₃). Lemma-D windows from `saData_input` | M1, `SweepCert`, `saData_input`, `lemma_dU_num` | `ConvSpec` | 1–1.8k | M | none |
| **M7** Outer | `OuterU.lean` | Step 8 (LU:337–357): rem^χ pairs ≤ `kKO` (QLinkOuter) per unit ε_eΘφ. eedge: ∫ε_e G dτ = (r_χλ₁)^{−4}∫λ⁴G and ∫λ⁴ ≤ λ₁⁴q. Jensen/C–S to `sobO`; C222/C223; footw_out; Δ^{R,b} (M4a). All of the R_QHO F-2 list (a)–(g); (c) ρ/λ ≥ 56 and (e) open ramp are discharged from the launch rule and from M1. Concludes ≤ `DeltaOTrue j N bz z1`, then `QLinkDelta` gives ≤ outer_j | M1, M4b, M10, QHO, `rampNorms_input`, `zoneIIIBox_input` | `OuterSpec j` | 1.2–2.2k | M–H | none |
| **M8** PropU assembly | (in `PUAssembly.lean`; proof of `propU_of_specs`) | Step 7 couplings (levels in order, lower-level retained terms); Step 10 (`cmp` with continuous densities); launch (a) through `launch_cell`, launch (b) through windows ρ_i and `T_qD` summability. The neighbours are `MemB3Ua` at τ_ρ; IVT gives the late-centre launch times | all specs | `PropULevel j` with B_j = `centreB j (cellTrue ρ)` | 800–1500 | M | none |
| **M9** Cells / Crude / Fine | `UCrude.lean`, `UFine.lean` | Every launched ρ is assigned to the late cell (y_c = 56) or to one of the 18 present cells (by ρ/λ₁). `cellTrue ρ ≤ cellLit c` (sweeps: ∫_{Y≥y_c} ≤ ∫_{Y≥a}, S_X by monotonicity of the lists; Φ in 1/y_c; c₂/c₃ by `LaunchLink`); `centreB_mono`; `PUArith` ⇒ **`uCrude_holds`**, **`uFine_holds`** | M8, PUArith | T1, T2 | 600–1200 | M | none |
| **M11** Glue | `Glue/EndgameCanon6.lean`, `Zone3V2/ZGlueUF.lean` | §1.2 | T1, T2, A3, ZoneIIIData | endgame without hUc/hUF; `NumUCanonO` as a certificate premise | 200–500 | L | none |
| **P** pin stage (Python) | `s1spec/step4/p2/v40` (or v41) | Pin u_export, uexport_outer, the QH/QHO generators and the G-PU / G-K outputs. R_QH F-1: rerun Δ^in at the Lean ā/β̄ literals, or add the docstring. R_QH F-2: either a 2-D (y_c × y) B&B re-cert of c₂/c₃ with no monotonicity hand facts (same literals), or a record of the hand facts | — | records | Python 200–400 | L | re-certification of existing literals only |

**Dependency edges.**
- PU-S → {M4b, M5, M6a, M6b, M7, M3, M10} (statements only), and → G-PU (Lean emission).
- M1, M2 → M4a → M4b.
- G-K → M5, M6a, M7.
- {M3, M4b, M5, M6a, M6b, M7, M10} → M8 → M9 → M11.
- G-PU → M9.

## 3. Parallelism

- **Wave 1** (no mutual dependence): PU-S, G-PU (the Python part now; Lean emission after `PUForm` is fixed), M1, and M2+M3+M10.
- **Gate R-S** (after wave 1): an Opus adversarial review of `PUSpec` against LU and `UX`, node for node. Fable is unavailable without credits. Then G-K runs; it needs M2's decomposition.
- **Wave 2:** M4a → M4b (one writer). In parallel, M6b (it needs only M1 and its spec) and M7 (it needs M1, its spec and G-K).
- **Wave 3:** M5 as 3 forks (levels 0, 1, 2; level 2 last, or by its own writer); M6a as 1–2 forks. These need M4b's `EnergyIdSpec` *statement*, not its proof, as D1's forks did.
- **Wave 4:** M8 → M9 → M11. Then the aggregator, `lake build` (1 thread) and the commit (ask Micah). Unit P can run any time the machine is quiet.
- **Concurrency.** At most 4 writers. Lean compiles are serialised by the `lq_hc.sh` lock, at 1 thread.

## 4. Statement-fidelity risks (checked against the certified chain)

- **F-1 (T1/T2 quantify over every K).**
  - `Spec.lean:180/187` take `K` free. Prove the theorems only under `hK` (§1.1).
  - `Bh` must be *equal*: the replay uses `Bh` both in the late launch term `qD·2Bh` (`UX:124`) and as the bound.
- **F-2 (internal statement stronger than the target).**
  - Step 7 uses the lower levels' *retained* terms s_k∬εη²χ²Wφz_k² ≤ B_k (`UX:116`: `D28p·B[k]/surp[k]`), and Lemma T(iii) uses the e^{−s} absorber.
  - `uCrude_statement` drops both. `PropULevel` must keep them (LU:263).
- **F-3 (exact closed form).**
  - The U-fine rooms are ×1.0000022 / ×1.0000102 / ×1.00077 (replay_v2 `ufine_room`), and (K2) has ×1.01007.
  - Any Lean step that is looser than `UX:87–122`, even by 1e-5 relative, breaks U-fine level 0. Examples: taking D(28)φ(28) differently, or splitting Minkowski differently from the witness form `Eh + dU + 2√(Eh·dU)`.
  - The `centreB` definition must be a transcription of `UX`. Every fork must land exactly on its term.
  - (K2) itself has 1 % slack.
- **F-4 (Ĝ DAG shape, R_QH N-1 / N-2).**
  - M5 must produce the base bound in *exactly* the `E_Ghat_jk` DAG form, with the 25 true inputs.
  - The DAG fixes the merged-Young route (ε = 1/10, reserve 1/25, `UX`/u_export decision (b)). The paper text LU:300–315 still describes the unmerged, zero-slack route; the text round is owed (not blocking).
  - If the natural Lean derivation differs, regenerate the DAG and re-check (R2) (room ×1.016) and (K2). That is closed arithmetic only.
- **F-5 (coefficient domination, the G-K gate).**
  - The `comps` were computed by the export from ramp A-sup *literals* × the exact tables (UEXPORT_REPORT §2).
  - The Lean coefficient (calG at U₁ × DivAlg × Faà di Bruno with |f| ≤ 0.11, |z₁| ≤ 0.534, U_ramp = 1/80) must be ≤ comps entry by entry. "U_j in the A-coefficients" (LU:299) is the place where a mismatch could hide.
  - A failure would force a re-export (new certified numbers).
- **F-6 (outer consumer list).**
  - R_QHO F-2 (a)–(g) all land in M7.
  - (f), the structural zeros of levels 0 and 1, should come out of the Lean derivation itself; then it is no longer a hand step.
  - (c) ρ/λ(τ) ≥ 56 follows from `Launched` + `lam_antitoneOn` (`Spec.lean:206`).
- **F-7 (point terms).**
  - Ψ''' jumps at ln 56 and at ln(253λ₁/λ) (LU:291).
  - `divForm` must be applied with these as breakpoints, and no cutoff third derivative may be integrated by parts again. `DivAlg` puts at most m ≤ 3 derivatives on X, which matches.
  - The two outer breakpoints depend on τ; the Finset is built per τ.
- **F-8 (regularity class).**
  - `smooth_input` (`Spec.lean:114`) is `ContDiffOn` on a non-rectangular closed region.
  - HasDerivAt in τ of the energy needs an open neighbourhood of {τ} × [ln28, ln(379.5λ₁/λ(τ))]. It exists because ln(379.5λ₁/λ) < ln Ymax(τ) = ln(700λ₁/λ) and τ ∈ (τ_ρ, σ).
  - `cmp` (`Comparison.lean:140`) needs *continuous* densities on the closed interval. All Step 2–9 densities are continuous by joint smoothness. Define σ_j as an explicit sum of continuous functionals, not as an a.e. bound.
- **F-9 (sweeps).**
  - `layer_cake` needs m absolutely continuous. The true m̄ is a sup over y, and its AC is unproved.
  - Use the step majorant G_{k,i}: it is nonincreasing (checked: 0 increases in each of the 4 lists, 2817 values each, `u_export.json` `sweeps.G`), with a discrete Abel lemma. Monotonicity is a fixed-number fact (generated `norm_num` chunks, or `decide` on ℚ).
  - Because the profile depends only on Y = y_c eˣ, the y_c-monotonicity hand fact of LU:206 is not needed for the sweeps.
- **F-10 (launch certificate hand facts, R_QH F-2).**
  - c₂/c₃ rely on y_c-monotonicity and W-unimodality *inside the Python certificate*.
  - Lean cannot remove this. Unit P should re-certify by a 2-D cover (same literals), or record it.
- **F-11 (Δ^in, R_QH F-1).** Certified at ā = 2.14039e-7, while the Lean literal is +5e-16 relative. It is covered by monotonicity (rooms ≥ 8e-7). Fix the docstring, or rerun in P.
- **F-12 (late centres).**
  - `Launched` (`Defs2Far.lean:253`) lets any τ_ρ with ρ = 56λ(τ_ρ) serve; any witness works.
  - Launch (b) needs every window centre ρ_i ∈ [350λ(τ_ρ), 253λ₁] to be launched by τ_ρ. That uses the IVT on λ (continuous, antitone). The infinite window sum goes through `T_qD`'s `Summable` conjunct.
- **F-13 (U-fine cell indexing).**
  - `UFine` uses ρ ∈ [150λ₁, 168.67λ₁]. The cells `c150_159` and `c159_16867o100` (`NumUHair`) cover it exactly.
  - BhFine (Spec) and `Zone3V2.Lit.Bf` are separate defs with the same literals.
- **F-14 (`saData_input` indices).**
  - k = 0, 1 with z_{k+2} (`Spec.lean:129`) matches Lemma D/Xterm (LU:213).
  - `MemF1` uses k = 1, 2 (`BSMembers.lean`), which is a different consumer. Do not mix them.
- **Not a risk.** Every trajectory input of Prop U is a premise of the target, and its producer exists or is part of `ZoneIIIData` (`A3.uInputs_bsCanon` + `hZ`). So nothing in this track can turn the target into an unprovable statement through an input mismatch, given G-K and G-PU.

## 5. First wave (launch now; Opus, records in `TAKEOVER/LU_*`)

1. **PU-S** (Opus, the fidelity-critical one; `TAKEOVER/LU_PUS/`).
   - Write `PUForm.lean` (the `UX:61–137` transcription, incl. late launch and Φ), `PUSpec.lean` (fork specs, `UReg`, `PropULevel`) and `PUAssembly.lean` (`propU_of_specs` proved; `uCrude_holds`/`uFine_holds` *stated*).
   - Stop for the R-S review before any fork starts.
2. **G-PU** (Opus or Sonnet; `TAKEOVER/LU_PU/`).
   - Python generator of the per-cell exact arithmetic, with witnesses at ≥ 15 digits, sweep-list monotonicity and `centreB_mono` shape.
   - Lean emission waits for `PUForm`.
   - Kill criterion: any node fails, or U-fine needs a route other than `UX`.
3. **M1 WeightJets** (Opus; `TAKEOVER/LU_M1/`). Independent infrastructure (§2).
4. **M2 + M3 + M10** (Opus; `TAKEOVER/LU_M2/`).
   - v-equation and calG at U₁, then forcing, then the box.
   - It writes down the coefficient list that G-K will check, so G-K starts right after.

**Rules for all four:**
- new files only;
- `lq_hc.sh` 1 thread;
- no `sorry`, `native_decide` or `maxHeartbeats`;
- axiom guards;
- `#print` of every new statement in the logs;
- Python at nice 19, RSS ≤ 800 MB, PID polling.

## 6. Not covered / owed elsewhere

- Text round: LU Step 1 for the merged Young (N-2); "per unit εΘφ" wording (W-1); remove the [hyp] strings.
- Retiring `LemmaU/Closure.lean` (`LemmaUHyp`, `LemmaWStep2Hyp`) from `Zone3/Assemble` (AUDIT item 8). Not needed for T1/T2.
- Pre-existing numerics_table FAIL rows `TipRay/RampBoxDefs` wR0–wR2 (U12 finding).
- The aggregator, `lake build` and commit of U12/QH/QHO + this track (ask Micah).
