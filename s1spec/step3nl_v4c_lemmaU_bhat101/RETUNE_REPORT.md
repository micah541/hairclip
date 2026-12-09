# Lemma U B̂ re-tune (bhat101): report

**Scope.** Python only. No Lean or lake was run, nothing was committed, and no pinned file or stage directory was changed.
Arithmetic: python-flint 0.9.0 `arb` (128 bit, outward rounding) plus exact `fmpq`. No lambdify or float shortcuts.
Every input sha256 is asserted against `manifest_v39`, the cert5 README hash, or git HEAD `fa9efc4` (with a clean-tree check)
for the repo's Lean and cert5 files; see `args.inputs` in the output JSON. Note that `certificates/MANIFEST.sha256` does not
exist in the repo: the repo manifest is `MANIFEST.tsv`, which is read and compared, and some Lean files are newer than it.
Runs: run1 and run2, each about 212 s with peak RSS 95 MB at nice 19. **The outputs are byte-identical**: see `out/SHA256SUMS`.

**Basis.** The LU_GATE port is copied verbatim into `tools/`. `gate_core.py` is `run_gate.py` with argparse fixed to its
defaults and the output section removed. Importing it reruns the whole gate, which gives the same counts: 264 PASS, 6 FAIL
(F-2), 1 FAIL-KNOWN and 2 CANNOT-RECOMPUTE. `tools/retune.py` builds on it. The (K1) side is computed in **two forms** and
the maximum is taken: the gate's (R-sup) form with `A_interface`, and the **Lean form** (`SAConsts.EhVec`, `C0of`, `C1of`
with the literals parsed from `SA/Consts.lean`, plus the LeafBox witness chain). The Lean form reproduces the committed
LeafBox witnesses to 8e-22 relative, and the LeafCore example as well.

## 1. Result: δ = 1e-2 closes

The fallback values δ = 5e-3 and 1e-3 were not needed.

**What B̂ is.** B̂ = (B̂₀, B̂₁, B̂₂) is one uniform vector for the three energy levels j = 0, 1, 2. It is not set per cell.
Prop. U's per-cell values 𝔅_j(cell) must satisfy 𝔅_j(cell) ≤ B̂_j for the late centre and for each of the 18 present
y_c-cells of [56, 253]. This is (K2).

**Where B̂ enters.**
* **Lemma N.** N̄²(2B̂) gives N2sup, which feeds Ê, then C0 and C1 (through the (A) rule (R-sup)), and then the closure
  inputs.
* **The late launch** carries a term q^D·2B̂.
* **Lemma W:** S₁(2B̂) feeds M1z, and S₀/S₁(B̂) feed b3bc.
* **Lean:** `hBh` in `B3bcStrict`, `Spec` and `Closure`.
* **Not affected:** the Ĝ, K and outer tables (they use the fixed boxes M0, M1 and M1z) and zone III.

**B̂_new.** B̂_new = up6(1.01·B̂_cert) = **(4.92217e-6, 5.64998e-4, 0.370787)**. The relative raises are 1.00011e-2,
1.00009e-2 and 1.00020e-2.
* The producer of B̂ is the (K2) closure itself, rerun at B̂_new below. It closes, and B̂_cert ≤ B̂_new.

| closure | value at B̂_new | requirement | room |
|---|---|---|---|
| **(K2) min B̂/𝔅** | **1.0100653** at [168.67, 185], level 0 | ≥ 1 | **×1.01007**; it was 1.0000640 |
| (K2) late centre, levels 0/1/2 | 1.0969 / 1.0112 / 1.0109 | ≥ 1 | |
| (K1), max of the two forms vs the Ê literal | Ê₀ 1.2003047e-6, Ê₁ 1.0441312e-4, Ê₂ 0.05679038 | Ê lit | ×1.00008, ×1.00007, ×1.0000004 (Ê₂ is the new literal) |
| Lemma N: N2sup ≤ 4N₂^ref | (0.0714706, 0.330140, 5.06255) | (0.4, 0.8, 20) | ×5.60, ×2.42, ×3.95 |
| (K3) window margins (min over late + zone I/II cells) | M0 2.2252, M1 2.3544, M0z 13.007 | > 1 | ×2.23 |
| M1z: S₁(2B̂) | 0.2873504 | ≤ 0.534 | ×1.858 |
| b3bc true ratio, uniform B̂ at r → 253λ₁ | 0.50261 (was 0.5007) | < 0.51 | ×1.0147 |
| b3bc true ratio, r < 150λ₁ | 0.45622 | < 0.48 | ×1.052 |
| Lean b3bc at 0.48 (`b3bc_strict_048`), hc0/hc1/hc2/hf0/hf1 | with S crude ≤ (0.0128, 0.204196) | | ×1.50 / ×1.038 / ×6 / ×1.016 / ×1.64 |
| S(A) leaf B2′: S0core(Ê) + dC0 < 0.0153; S1core + … < 0.6; U(60) + S0 < 0.11; pU + S1 < 0.52 | | | ×2.12, ×5.78, ×5.46, ×4.45 |
| S(A) z1 lemma: S1core(2Ê) < 0.148 | 0.146558 | | ×1.0098 |
| b-absorber factor | 73.0003 | ≥ 71 | ×1.028 |
| C1₀ (K6 Lemma D, Lean route via the k1 sum) | 1.5225968e-9 | 1.5226e-9 | ×1.000002, kept |
| U-fine max 𝔅 (cells [150, 168.67]) | (4.871645e-6, 2.626130e-4, 0.02581997) | | |
| ΔR (outer, primary weights) | | (4.4986e-8, 6.7972e-6, 0.011480) | ×1.0026, ×1.0023, ×1.0020 |
| Zone III (N², Z1, n_III, τ_III, U21b) | B̂-independent; the gate rows are rerun unchanged | | ×1.000001 to ×1.00006 (literal rooms) |

All 72 rows are listed in `out/retune_run1.json`, `results["1e-2"].rows`. Only **one row fails, Lb051.hf1, and it is
informational**. It concerns the Lean theorem `b3bc_strict_crude`, with ratio 0.51, crude S, |U₁| ≤ 0.06 and ℓ₁ ≥ 1/3:
the sum p·0.06 + 0.204196 = 0.265672 exceeds 0.2652.
* Nothing consumes `b3bc_strict_crude`; the consumed path is `qB3bc_le_048` through `b3bc_strict_048`, which passes.
* The true ratio is 0.5026 < 0.51.
* Fix: either retire the theorem, or change its ratio from 0.51 to 0.52 (B3bcStrict.lean:340 and :350; room ×1.018),
  or prove ℓ₁ ≥ 2/5.

**Why not more than 1e-2.** δ = 1e-2 is what was approved and it closes. Near-equality items that grow with δ:
* C1₀ = 1.5226e-9: room 2e-6 at δ = 1e-2.
* The K6 intermediate bounds: these are re-chosen literals, see §3.
* Lean's crude b3bc route at 0.51: informational.

In the first pass, the K6 intermediates (oh0 ≤ 9.797e-10, k1 ≤ 1.8565e-9) were held fixed, and δ = 1e-2 and 5e-3 "failed"
on them. They are Lean-internal arithmetic steps, not closures. They are now re-chosen with 8 significant digits, so that
the old C1₀ literal survives. See `LOG.md`.

## 2. F-2 and O-1

**F-2: option (b) chosen. Lower `BhFine` to the certified per-cell maximum: (4.87165e-6, 2.62614e-4, 0.02582).**
* At the lowered value, every consumed H6 literal holds:

  | quantity | value | literal | room |
  |---|---|---|---|
  | slope | 0.10150128 | 0.1015028 | ×1.000015 |
  | | | 0.10151 | ×1.00009 |
  | cone K₂ | 0.04767554 | 0.0476842 | ×1.00018 |
  | | | 0.047685 | ×1.0002 |
  | K₃ | 0.05411907 | 0.0541452 | ×1.00048 |
  | | | 0.054146 | ×1.0005 |
  | U-fine K₂ | 0.04694815 | 0.046957 | ×1.00019 |

  This also clears L23, the wrong-side literal 0.0541452.
* At the old Lean `BhFine`, the gate's F-2 failure persists: slope 0.10150296, cone K₂ 0.04768464, K₃ 0.05414610 and
  U-fine K₂ 0.04695708.
* Option (a), the literals 0.101503, 0.04768464 and 0.05414611, would touch 0.054146 in about 12 code places across H6/
  (Closure, Numbers, EndFace, Defs) and LemmaU/Closure. It would also force a recheck of the `coneK3 ≤ 0.0718` proofs.
* Option (b) changes three numbers in 5 code places each, all in LemmaU/, and every existing proof stays valid by
  monotonicity: the `S_le_fine` m and S bounds still hold for smaller hypotheses, and so does `Bfine_le_two_Bh`.
* Caveat on (b): the U-fine bound comes from the Lean-shaped literal table (NumU). Its Σ_in, Σ_E and Σ_rs2 sweep literals
  rest on cert5's enclosures, as in the gate (basis = cert5). The old `BhFine` was the chain's own value.

**O-1.**
* **Statement:** state the outer foot on [253, 379.5] with the **primary** class weights Γ_m(Θφ), κ̃_φ and z₁ sup
  M1z = 0.534, the items that Ĝ uses. The port does this: the ΔR and outer literals pass at ×1.0020 to ×1.0026, and the
  enclosures are in `O1` in the JSON.
* **Erratum line, `ramp_U.py` (fix13_v37chain/t5_zone3):** the outer-foot Y adds, footw_out and W33 are computed from the
  contract-convention class weights (Γ(Θ), κ̃(Θ), z₁ sup 0.52) instead of the primary items (Γ(Θφ), κ̃_φ, M1z = 0.534)
  that u1_ghat uses for Ĝ.
  * With the chain's own sups, the level-2 Y₃ add moves 0.3738215 → 0.3744284, footw_out₂ rises 0.13%, and the stored
    Ĝ₂₂ moves 348341.0164 → 348341.315. That is above the paper decimal 348341.1 and below NumU's 348342.
  * No consumed number fails.

## 3. Literal table

The full table is `out/LITERAL_TABLE.md`, and the same data is in `retune_run1.json` under `literal_table`. It lists each
literal's Lean file:line in repo fa9efc4, with comment occurrences marked.

**23 literal quantities change, in 81 code occurrences** (plus 33 in comments and docstrings). Six candidates are kept,
because their old literals are still valid: Ê₀, Ê₁, C0₀, C1₀, C0₁ and the S₀ crude bound 0.0128.

| quantity | old → new | enclosure | room | where (code) |
|---|---|---|---|---|
| B̂₀ / B̂₁ / B̂₂ (`hBh`, set K.Bh := literal) | 4.8735e-6 → 4.92217e-6; 5.5941e-4 → 5.64998e-4; 0.36712 → 0.370787 | B̂_cert, (K2) | ×1.0100 | B3bcStrict:260,296,331,359; Spec:286; Closure:44 |
| BhFine₀/₁/₂ (F-2 (b)) | 4.8722e-6 → 4.87165e-6; 2.6267e-4 → 2.62614e-4; 0.025848 → 0.02582 | U-fine max | ×1.000001 / ×1.000004 / ×1.000001 | B3bcStrict:270,297,360; Spec:50–52; Closure:35–37 |
| Ê₂ (`Ehdisp`; NumU EA_2) | 0.056789 → 0.0567904 (NumU 0.0567884 → 0.0567904) | 0.05679037842 | ×1.0000004 | SA/Statement:166 |
| C1₁ (SA leaf; NumU C1_1) | 5.5258e-8 → 5.52694e-8 | 5.5269369e-8 | ×1.0000006 | SA/Statement:184; LeafBox:81,92 |
| N2sup₀/₁/₂ (SA/Consts N2_k) | 0.07147037704538575 → 0.071470642948610723; 0.3301095094599651 → 0.3301399719288424; 5.04255726281866 → 5.0625469789651517 | Lemma N at B̂_new | 17-digit outward | SA/Consts:324,328,332 |
| N2 in NumK6 oh_le / oh0_const | 0.071470377045385746 → 0.071470642948610723; 0.33010950945996509 → 0.3301399719288424 | | | NumericsK6:74,90 |
| LeafBox witnesses w₀, w₁, w₂ (22 digits) | → 1.200304741791982613664e-6, 1.044131233530296298465e-4, 5.679037841708414094632e-2 | | | LeafBox (26 places) |
| LeafCore example A₀ | → 1.194897981745464265709e-6 | | | LeafBox:25; LeafCore:59 |
| NumK6.LemmaD0.Eh_le | 1.2003045211715115e-6 → 1.2003047417919827e-6 | | | NumericsK6:54 |
| K6 oh0 bound / k1 sum (intermediate, 8 digits) | 9.797e-10 → 9.797381e-10; 1.8565e-9 → 1.8565237e-9 | | | NumericsK6:91; LemmaD:95,112,113 |
| S_le_crude m₀, m₁, S₁ | 5.222e-5 → 5.27354e-5; 0.014331 → 0.014474; 0.2035 → 0.204196 | | | B3bcStrict:261,263,265 |

The re-tune changes these NumU (cert5-proposal) literals: EA_2, C1_0 (1.52256e-9 → 1.5226e-9), C1_1, the Lemma N
literals (0.33011 → 0.33014, 5.0426 → 5.06255) and S₁(2B̂) (0.28593 → 0.287351). It adds Bhat_j and BhFine_j. All of them
are in `lemmaU_bhat101_cert.json` → `numU_literals.changed`.

## 4. Files
* `out/lemmaU_bhat101_cert.json`: cert5-style. It holds `facts.{Bhat, Bhat_cert, N2sup, Ehat, Ehat_numU, C0, C1,
  leaf_witness, ufine, K2_min_slack, S1_2Bhat, H6_at_BhFine}`, each as {arb, upper, lower, literal, dir, room}, plus all
  rows, the full `numU_literals.values` with `changed`, and the args block. The keys are readable by `numerics_table.py`
  (`arb` objects).
* `out/retune_run1.json` (= run2): all three δ evaluations are attempted in order, and the first to close is chosen. It
  also holds F2, O1, zone3_rows, port_checks and literal_table.
* `out/LITERAL_TABLE.md`, `out/run*.log`, `out/SHA256SUMS`, `out/gate_tools_source.sha256`.
* `tools/`: the gate copy plus `retune.py`.

## 5. Notes and caveats
* Lemma N at B̂_cert, recomputed with n_III = max(own, chain), lies above the committed N2sup by at most 8.6e-7 relative.
  So the new N2sup is conservative relative to U_cert's.
* The basis is inherited from the gate: 54 sweep rows use cert5's enclosures; `tables_exact.pkl` and the A-interface keys
  are pinned inputs; ā and β̄ are D1 outputs.
* Lean edits are not made here. LeafBox/LeafCore `norm_num` calls must be regenerated with the new N2sup and witnesses.
  The @cert tags of N2_k, Eh_le and the C1/Ê literals should point at the new JSON once it is pinned (it is not pinned yet).
* Docstrings that still quote the old numbers (0.01259, 0.20218, 0.5007, BSMembers:64–66, InitGapInst:22, the paper)
  need a text pass.
