# UNITM_G0: replay gate G0 for unit M (the modulation algebra)

28 Nov 2026. Python only. No Lean was written or compiled. Read only on the proof tree and on Lean; new files only, all in this
directory. Labels: [cert] exact rational interval arithmetic with outward rounding on certified inputs (this gate); [float] numpy, not
a bound; [read] read off code. Nothing here says step 3 is closed.

## Verdict

**PASS** (no new certificate computation is needed), **with four literal or statement changes** for M-S1, listed in §3. With the
literals Lean has today, 12 nodes fail at the 1e-17 to 6e-6 level. They fail because the Lean literals of ε₁, ‖χĥ₂‖, ‖χψ̂₃‖ are coarser
than the certificates and because the G-b majorant is used. On the recommended route every node closes, and the smallest composite
room is 2.2e-4. **No NlPair export and no other export stage is needed for G0.** The existing `run_0.0005_0.02_n8.json` holds exactly
what the closed arithmetic consumes. Whether those numbers match the Lean definitions of G-g is still an M-S2 question.

## 1. Rooms on the recommended route

Room = (literal − Lean-shaped recomputation) / literal. Each value is proved by the replay. The two QAB numbers are certified lower
bounds of the room.

| node | room | | node | room |
|---|---|---|---|---|
| `Π₃^true` (PI3T) | 2.18e-4 | | BETA0 | 1.92e-2 |
| HOB | 2.49e-4 | | BETA0_dlead | 1.98e-2 |
| NEEDE = N(α_E), incl. Qfull-box term | 8.85e-4 | | BETA1 | 1.85e-2 |
| forcing total (FNEED) | 9.42e-4 | | QB (copositivity, exact) | 9.03e-3 |
| LOOPC, H12AB, H12B | 1.16e-3 | | BETAF | 2.01e-2 |
| DAB (chain form / with exact cancellation) | 9.0e-6 / 3.1e-2 | | CAB0 | 2.70e-3 |
| H33, OFFD | 1.92e-2 | | CAB0_dlead | 1.96e-2 |
| `E02Arith` (Π₃^true + (N − 25)α_E ≤ 0.01607) | 0.140 | | MAB | 1.05e-2 |
| FNEED ≤ 5.72 | 0.0657 | | QAB (cell B&B, 2121 cells) | ≥ 3.0e-3 (≤ 9.1e-3) |
| qblSup: K(58) ≤ qblSup | 5.095e-5 | | PHIAB | 1.69e-2 |
| STRIP_BETA_R2, STRIP_AB_R2 | 2.00e-2, 1.97e-2 | | q_joint[a, b, β] | 1.98e-3 to 1.99e-3 |
| SF_* (U-3) | 9.0e-4 (`_al`) to 2.0e-2 | | N3P, N3Pi (literal vs recomputation from G-a) | 1.7e-9 |

N(α) is a polynomial, with N3Pi: `c₀ = 36.4974`, `c₁ = 8750.81`, `c₂ = 42199.6` (upper values). `c₁` and `c₂` are ≥ 0 by
construction, so N is nondecreasing on α ≥ 0. N(α_E) = 38.6889 (with the Qfull-box term), and M_α = 25 ≤ N(α_E).

The qbl node passes with the stated room: λ = 58, `c₁ = 0.5804000000000001`, ε = 10⁻⁵, `K = 102631.869792`, room 5.095e-5. λ = 57
and λ = 59 also pass, with room 4.35e-5 and 4.34e-5.

## 2. Per node: (a) outward literals, (b) sharper certified ingredient, (c) export

"Lean-now" means the Lean literals as they stand: EPS1 = 6.6452e-5, NH2R, N3E2, XU3, N3P, lemma G₃₃, and the G-b majorant.

| node | (a) Lean-now | (b) closes with | (c) export |
|---|---|---|---|
| BETA0 | **FAIL** −6.5e-6 (EPS1 is 3.6e-6 above ε₁) | sharp ε₁ + box Ĝ: +4.8e-9. **Intersected G₃₃** (even with EPS1 as it is): +1.9e-2 | none |
| BETA0_dlead, BETA1, CAB0_dlead, MAB | **FAIL** −2e-9 to −7e-9 (NH2R and EPS1 enter through E and τ) | sharp ε₁ and h₂: +4e-9 to +9e-9. Intersected G₃₃: ≥ 1.05e-2 | none |
| BETAF, PHIAB, CAB0, QB, QAB, q_joint | pass (≥ 3.9e-9; QB 2.0e-3; QAB ≥ 1e-3) | intersected G₃₃: ≥ 2.7e-3 | none |
| OFFD | **FAIL** −4.6e-8 with the majorant; box Ĝ +1.3e-8 | intersected G₃₃: +1.9e-2 | none |
| H33, N3P | +3.6e-9, +1.7e-9 | intersected G₃₃: H33 +1.9e-2 | none |
| HOB | **FAIL** −4.4e-11 (NH2R); with sharp h₂n still −1.8e-17 | **N3Pi**: +2.5e-4 | none |
| FNEED | **FAIL** −4.5e-14 (NH2R); with sharp h₂n +7e-17 | N3Pi: +9.4e-4 | none |
| PI3T | **FAIL** −6.0e-6 (EPS1); with sharp ε₁, n₃, X: +2.1e-14 | N3Pi (EPS1 as it is): +2.2e-4 | none |
| NEEDE | **FAIL** −1.3e-8 (majorant lead_b); box +5.8e-10; with the Qfull-box term −3.1e-5 | N3Pi: +8.9e-4 including the Qfull-box term | none |
| LOOPC, H12AB, H12B | +1.1e-10, +8.9e-9, +1.0e-8 | N3Pi: +1.16e-3 | none |
| DAB | +9.0e-6 | exact cancellation `H_ij − M⁻¹_ji = Mc_j rM_i / s`: +3.1e-2 | none |
| qblSup | +5.095e-5 | – | none |
| STRIP_BETA_R2, STRIP_AB_R2, SF_* | +3.8e-9 / +8.7e-9 / ≥ 1.8e-10 | intersected G₃₃: ≥ 9.0e-4 | none |

The (a) failures are literal artefacts, not gaps. Every one closes on a route that uses only values that are already certified.
Option (c) is not needed for any node.

## 3. What M-S1 must take from this gate

1. **G-a gets the `pair_f3.json` `g0` box** as a second certified enclosure of ⟨g₀, f₃⟩. The block inverse H then uses the
   intersection with the psi3ip+strip box. `H33`, `OFFD`, the leads and E all take H from it, and every EIC node gets ≥ 2.7e-3 of room
   instead of ulp-level room. `E02C.H33`, `OFFD`, `EPS1`, `NH2R` can stay as they are.
2. **`proj123` uses N3Pi** = 6.580520604360737. This is the certified value from `e0_lemma_consts.json` rounded one ulp up. The replay
   recomputes 6.5805205934 from the G-a fields (room 1.7e-9). Alternatively Lean derives it as a theorem from G-a: the `n123`
   arithmetic is closed. This is design rule §3, confirmed.
3. **The G-b field**:
   - The majorant `Ĝ_π` = mid + diag(row radii) (literal in `out/mod_replay_run1.json` `G_b_Ghat_pi`, dominance asserted) is enough on
     route 1+2.
   - The stronger field form "∃ G in the box `[Gp]`, ∀ h, (h₁⟨Lv,f₁⟩ + h₂⟨Lv,f₂⟩)² ≤ hᵀGh‖v‖²" also needs no L*. It costs nothing
     in the leads and is the only form that closes the lemma-G₃₃ route.
4. **The Qfull field (G-d) must be restated.** Both the sign and the coefficient box are wrong in the design (§4).

D-3: in `Cells/Table.lean`, `beta1` and `betaF` are **larger** than the `eiC` literals by 4.5e-17 (relative), not smaller. The other
three Table literals are equal to `eiC`. The nodes are proved against `eiC`, which is the smaller literal, so both sets of literals are
covered.

## 4. Qfull: sign convention and coefficient box

Checked line by line against `mod_forms.py:66` (`C[0][2] = −½`, `C[1][3] = +½` for Q1), `bloop_forms.py:51, 81` (`e13 = ⟨gA,f3⟩`,
`e23 = −⟨gB,f3⟩`, Qfull = `(−1, +1, H33e13, H33e23)`), and the Lean definitions:
- `gA = χ(ψ̂₃ − qψ̂₃′)`, `gB = χψ̂₃′cos θ` (NumE0T);
- `A1 = −u + u′q/al_g`, `B1 = u′cos θ/al_g`;
- `MAt` with `+bB₁(u)`;
- the q2lead system `Σ y_k⟨f_k,f_j⟩ = ⟨Lv,f_j⟩`, which equals `y = T ℓ` in `mod_forms.py`.

The chain and the Lean conventions agree, and the correct Lean field is

    | −y₁⟨g_A,v⟩ + y₂⟨g_B,v⟩ + c₁₃ y₁⟨g₀,v⟩ + c₂₃ y₂⟨g₀,v⟩ | ≤ QFULL ‖v‖²,  c₁₃ = H₃₃⟨g_A,f₃⟩,  c₂₃ = −H₃₃⟨g_B,f₃⟩.

Float check [float] in the Lean convention: eigenvalues [−5.7446, 1.3424], which equals the `bloop.json` midpoint-F reference.
**DESIGN_NUMMOD G-d as written** (`y₁⟨g_A⟩ + y₂⟨g_B⟩ + H₃₃(e₁₃y₁ + e₂₃y₂)⟨g₀⟩`) gives [−21.43, 20.80]. Stated that way, the field is
false at QFULL = 6.19418 (`out/qfull_sign.log`).

**Coefficient box.** `bloop_forms.py:50` takes `H33 = 1/⟨g₀,f₃⟩`; the block-inverse correction is multiplied by 0. The exact system's
loop coefficient is `1/s`, with `s = g₃₃ − r·M⁻¹c`. The certified box therefore does not contain it:
- with the intersected G₃₃, `H33_true ∈ [30.30716, 31.53077]` against the box's [30.30885, 31.52894]. The excess is 4.83e-5 in c₁₃ and
  6.6e-6 in c₂₃;
- with the lemma G₃₃ the excess is 1.6e-2.

The Lean field should keep the bloop box. Unit M then adds the miss as one Cauchy–Schwarz term,
`n₃,₁₂₃·|Δc|·Y_lead·|α|A²`, with `Y_lead = λ_max(M⁻ᵀĜM⁻¹)^{1/2} ≤ 3.6755`. This adds 1.18e-3 to N(α_E). The term is included in the
NEEDE room above (8.9e-4 with N3Pi). It does **not** close on the lemma-G₃₃ route (−3.1e-5).

The alternative is a small certified re-run of `bloop_forms.py` over the box of `1/s`, which removes the term. It is not needed: about
1 agent-h, 2 min of compute, and it would need Micah's OK.

## 5. Method, records

- `tools/mod_replay.py`, `tools/ivq.py`, `tools/simplexq.py`, `tools/pins.py`, `tools/qfull_sign.py`.
- Arithmetic: rational intervals with every operation rounded outward to a 2^-224 relative dyadic grid, and rational √ bounds. The
  chain's float glue (numpy d, float τ, 1/(1−ν)) is redone exactly. Lean's `d` is the chain's float `d` taken as an exact rational,
  which gives ν = 0.046005 on the recommended route.
- Ingredients:
  - every certified double is widened one ulp outward (box ends outward);
  - ingredients that are already Lean fields use the Lean literal;
  - e₁₃ and e₂₃ are read from `pair_f3.json` (the primary certificate), not from `bloop.json`.
- QB and q_joint: an exact 3×3 copositivity criterion (Hadeler) applied to `q(ΣN)² − J(N)`, with bisection for the true maximum. In
  Lean this is one closed inequality. It agrees with the B&B lower witnesses to 1e-12.
- QAB: cell B&B on `Ja² + Jb² ≤ QAB²(ΣN)⁴`. It is proved at QAB(1 − 3e-3) in 2121 cells; in Lean that is a generated cell list.
- Args block: `out/mod_replay_run*.json` key `args` (argv, env, Python, precision, script sha256). The key `inputs` gives 38 paths with
  sha256 and their pin status.
- Pins: 4 inputs are pinned in manifest_v39/v38 and asserted equal: `constants_v4.json`, `e0v4b_constants.json`,
  `e2v4b_constants.json`, `e0_A2_budget_v4c.json`.
- **Unpinned** (R-7, a pin stage is still owed): gram8, gram7, pair_f3, bloop, lem_integrals, lyap_extra, lyap_consts2, psi3ip, h2res,
  run_n8, final_5e-4, mod_ibp, e0_lemma_consts, e0_strip_drift, r2_strip_ibp, u3_strip_form.
- The step3nl/ copies that `ibp_consts.py` reads are asserted byte-equal to the step3nl_v4c/ copies.
- Double run: `out/mod_replay_run1.json` and `run2.json` are identical apart from `args.argv` (the output name). The logs are identical
  apart from timing. Runtime is 6 s and about 25 MB, run under nice 19.

Not checked: whether the G-g numbers (m_i, γ, M₁…M₃, strip L¹) equal the Lean NlPair definitions (M-S2), and the validity of the
chain's derivations behind each formula. This gate checks the closed arithmetic only.
