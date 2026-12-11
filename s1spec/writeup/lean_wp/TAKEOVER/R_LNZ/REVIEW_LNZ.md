# R_LNZ: independent review of LN, N2PAD and the Zone III v2 proofs (Dec 9, 2026)

Read-only. No compile, no repo edit. Repo `/mnt/c/Users/micahw/hairclip`, HEAD `8043db9`. All reviewed files are
committed at HEAD. Their sha256 equals the unit snapshots (`LN/`, `N2PAD/SOURCES_SHA256.txt`, `Z0P/`, `Z4P/`,
`Z5AP/`, `ZV2B/POST_SHA256.txt`, `Z5BP/Mirror_final.lean`). The exception is `Zone3V2/Print.lean`, which is still
untracked (`git status`: `??`) and is not imported by `All8`. Compile status comes from the unit logs and from
`HK8/all8_build.log` (`lake build CWFlow.Hairclip.All8`, 4199 jobs, rc=0); I did not rerun it.

Own records in this directory:
- `n2pad_gate_rerun.log`, `n2pad_gate_rerun.json`: the N2PAD gate rerun.
- `rlnz_nIII_room.py` (args `2.354880000000001e-9 3.2224577463e-6 2.140390000000001e-7` = `SA.betabar`, `SA.DL`,
  `SA.abar`) and `rlnz_nIII_room.out`: an independent check of the zone-III budget against g_zone3's own n^III.

## Verdicts

| unit | files | verdict |
|---|---|---|
| LN | Glue/LemmaNCore, Glue/LemmaNCanon | **OK WITH FIXES** (records only) |
| N2PAD | SA/ConstsR2, SA/LeafR2, SAProof/LeafBoxR2, SAProof/LeafR2, Glue/HairConstsR2 + edits A3Improve/A3Seg/A4Wire/LemmaNCanon | **OK** (records items) |
| ZV2B (Z4a AxisAngle + statement round v2b) | AxisAngle, Statements, Assemble | **OK** |
| Z0P (A1 frame change) | FrameChangeCore, FrameChangeL2, FrameChange | **OK** |
| Z5BP (A4 mirror) | Mirror | **OK** |
| Z4P (Z4 v2c) | StatementsC, AssembleC, Z4Discharge, Z4Arc…Z4Closure | **OK WITH FIXES** (one statement follow-up for Z6) |
| Z5AP (Z5 cone) | Cone*.lean (13 files) | **OK** |

None of these units has a blocking item. One decision is still open, `hfar`; it predates these units.

---

## 1. LN: `LN.lemmaN_at`, `LN.outer_bsCanon`: OK WITH FIXES

**The exact minimum `wExU`.** `WU_zero_eq` proves `WU 0 = wExU`. `WU_ge_wEx` (LemmaNCore:42) proves `wExU ≤ WU σ` on
`[0, ℓ₁]`. The proof is the convexity of `c/x + c(16/81)x` on `x = e^{4σ} ∈ [1, 81/16]`; its maxima are equal at
both ends. So `wExU` is the exact minimum, attained at `σ = 0`, not only a lower bound. `wminU ≤ wExU` is proved
(line 40).

**Window cover geometry (`cover2`, LemmaNCore:244).** I re-derived it.
- Let `Y = e^{cIII} ∈ (350, 700]` and `b = ln Y − ℓ₁`. `ln 233 + ℓ₁ ≤ ln Y` holds because `233·1.5 = 349.5 < 350`.
  `b ≤ ln 350 + ℓ₁` holds because `Y ≤ 700 ≤ 350·1.5²`.
- Case `b ≤ ln 350`: one window `[b, ln Y]` contains `[ln 350, ln Y]`.
- Otherwise two windows `[ln 350, ln 525]` and `[b, ln Y]`. The overlap is counted twice, which is safe because
  `g ≥ 0`.

Each window `[a, a+ℓ₁]` has `ρ = λe^a` with:
- `e^a ≥ 233`, so `56λ ≤ ρ`;
- `1.5ρ = λe^{a+ℓ₁} ≤ λY ≤ r_χλ₁`.

`launched_of_window` builds the late centre by the IVT on `λ`. `Launched` (Defs2Far:253) is matched exactly. The
`[ln 28, ln(379.5λ₁/λ)]` containment uses `1.5·253 = 379.5` (`rChi_mul`). Correct.

**The per-window bound.** `window_vA_le` uses weighted AM–GM with `t = M√ℓ₁/√(E/w)`. This gives exactly
`(√(E/w) + M√ℓ₁)²`; it is Minkowski without the square root. `M = p^k c_δU 700^p` comes from `lemma_dU` and
`y ≤ Y ≤ 700`. `E = 2B̂`. So `innerN` is the paper's `2(√(2B̂/w) + p^k c_δU 700^p √ℓ₁)²` (LU:396) with
`w = W(0)` exact. Faithful.

**The zone-III premise shape.** In `lemmaN_at` the premise is
`hZ3 : ∫_{cIII}^{ln 700} (sDer k (B.vA τ))² ≤ nIII`, with
`cIII = max(ln 350, min(ln 700, ln(r_χλ₁/λ)))` (LemmaNCore:300).
- This is exactly the part `r ≥ r_χλ₁` of `O = [350, 700]` in `s = ln y`, which is what LU:396 calls Z3.
- Its length is `≤ ln 2`, which matches g_zone3's `√ln 2` in n^III (`g_zone3.py:161`).
- The integrand is `z^A_k` (Minkowski with δU, as g_zone3).
- When `cIII = ln 700` (late times) the premise is `0 ≤ nIII`, which holds.
- The non-integrable case gives `outerL2 = 0` (junk), which is valid against `hn`. The same convention is already in
  `SAHypT.outer`; it is not new.

`outer_bsCanon` feeds exactly `SAHypT.outer` at `N2supR2`, for every `σ < τ_mod`, including `σ = τ₁`
(`smooth_input_bsOfMod`). `hBh` matches `hairK.Bh = BhLit`.

**Non-vacuity.**
- `nIIIneed_nonneg` gives `nIIIneed ≥ 0` (crude).
- The real check is G5. I redid it independently against **g_zone3's own** n^III (`rlnz_nIII_room.out`: retune rows
  V37–V39, upper end of the arb enclosure ×(1+1e-15), Lean `cdU` formula `≤ 1.46343e-8`). Room: **2.911e-8 /
  1.448e-7 / 6.504e-6** (absolute). All three pass.

Findings (records; nothing in Lean changes):
- **LN-1 (records).** The gate's "certified n^III" (`n2pad_gate.py` G5, `ln_gate.py`) is not g_zone3's n^III. It is
  `cert N2sup − innerN_Lean`. The cert's Lemma N used `wmin = 0.73492` (`bhat101/tools/gate_core.py:236`,
  `g_closure.lemmaN`), so this subtracted value is larger than g_zone3's by 5.85e-11 / 6.68e-9 / 4.38e-6.
  - This is the safe direction: the quoted rooms 2.905e-8 / 1.381e-7 / 2.121e-6 are lower bounds. The true rooms are
    above.
  - Correct the wording in LN_REPORT.md, N2PAD_REPORT.md, the docstring at LemmaNCanon:12–16 and SA/ConstsR2:6–8.
  - LN_REPORT's "the route with wminU = 0.73492 FAILS" is true only against the subtracted value. Against g_zone3's
    n^III, that route has essentially zero room either way. The padded route is the right one.
- **LN-2 (producer warning).** The D5a producer must deliver n^III at the enclosure level.
  - The text value `n^III ≤ (0.071444, 0.32707, 3.0445)` (lemmaU_v44.tex:396, V37–V39 literals) **does not fit**
    `nIIIneed = (0.0714437695…, 0.3270637312…, 3.0444130630…)`: 0.071444 > 0.07144377, and likewise for the other two.
  - The relative room is 4e-7 to 2e-6, so the producer needs literals with about 7 significant digits, e.g.
    `0.07144375`, `0.3270636`, `3.044408`.
  - The text quote should change in the text round.
- LN-3 (minor). `LemmaNCore:18` says "Lemma N fails at the certified literal N2supR" with wminU. See LN-1.

## 2. N2PAD: OK

**Gate rerun.** I ran the gate exactly as written: a copy whose only change is the output directory, a scratch copy
of `gen_leafR2.py`, `nice 19`, and an RSS watchdog that kills at 800 MB with no `ulimit -v`. It took 2.5 s. Result:
**ALL PASS**.
- `LeafBoxR2.lean` and `leaf_litsR2.json` are byte-identical to the records.
- Regenerated `LeafBoxR2.lean` sha `f30ef5b5…` equals the repo file.
- `n2pad_gate.json` is identical in every numeric row (G1–G6). Only G7 differs: it is a grep of the tree, and the
  record was taken before the edits.

**Padded literals point outward.**
- `N2supR2 = (0.071470672, 0.33014011, 5.0625491)`.
- `N2supR ≤ N2supR2` is proved in Lean (ConstsR2:33).
- Each literal is above the cert's Lemma N enclosure (G1c), and the `@cert … dir=up` tags agree.
- `N2supR2 ≤ 4N2ref` is proved (LeafR2 item 3, ×2.42 or more).

**Nothing is weakened.**
- `SA_leaf_statementR2` has the same text as `SA_leaf_statementR` with the box `N2supR ↦ N2supR2` (checked by
  `diff`). Its targets (`EhdispR`, C0/C1 literals) are unchanged, so the statement is stronger.
- Edited consumers (diffed against `N2PAD/pre/`):
  - `improve_b2_of_SAHypT` and `saData_of_SAHypT` now take the weaker premise `N2 ≤ N2supR2`;
  - `saHypT_bsCanon_gaps`, `saHypT_bsCanon_wired` and the `OuterAt` premises of `improve_bsCanon_hair` move to
    N2supR2. These are weaker premises: `SAHypT.outer` at a larger bound.
  - The conclusion of `improve_bsCanon_hair` (`improve_statement … bsConsts A15 τ₁ hairK`) is token-identical.
  - `A3SAHyp.saHypT_bsCanon` is generic in `N2`.

**Every N2supR consumer.** I grepped the whole `lean/CWFlow` for `N2supR\b`, `hairK_leaf\b`, `hairK_F1\b`,
`SA_leaf_holdsR\b`, `eh_box_supR\b` and `C[01]_[01]_supR\b`. Only definitions and docstrings remain, plus
`A3Improve.N2supR_nonneg` (unused) and `HairConsts.hairK_leaf/F1`, which now have no consumer. Nothing on the
A3/A4/LN/HJW/EndgameCanon5 chain still uses the unpadded box.
- Downstream literals (Lemma U K2 slack, HJW, flux, B2 rows) consume `EhdispR` and `hairK.C0/C1`. G2 re-proves these
  at N2supR2 in exact Lean arithmetic. Thinnest: Ê₂ ×1.00000038, C1₁ ×1.00000046.
- G4 checks Ê(N2supR2) ≤ NumU literals (×1.0000004 or more). So no number moves.

Records items:
- **N2-1.** The N2PAD report says the four edited files are "untracked". They are now committed (8043db9). The
  post-edit hashes match.
- **N2-2.** G7's recorded `consumers.txt` is from before the edits; rerun it if it is ever pinned.
- **N2-3.** `NumK6.oh_le` is still at the pre-retune N2, with no consumer outside K6 (G6). This was already known.
- **N2-4.** Pin stage owed: `gate/` and `tools/gen_leafR2.py`. The N2supR2 tags are UNPINNED.
- **N2-5.** Cleanup: `HairConsts.hairK_leaf/F1` and `A3Improve.N2supR_nonneg` are dead code. Retire them or mark them
  historical.

## 3. Zone III v2

### 3.1 ZV2B: Z4a `axisAngle_holds`, statement round v2b: OK
- `axisAngle_holds` proves `axisAngle_statement` as written.
- `Uprof_cert` turns `T^123·10^35000 ≤ n^5000` into `T^{123/5000} ≤ n/10^7`. That is the right exponent: since
  `p = 5123/5000`, `y^p = y·y^{123/5000}`. The five naturals are checked by `decide +kernel`.
- Window choices match R_ZS Q6. The bound at the top of each range is valid on the whole range by monotonicity; no
  sampling is involved.
- The bridge `axisAngles_τ₁` is `Glue.f_τ₁_of_handOff` plus `axisAngle_holds`. Correct.
- The v2b statement edits (F-A1, F-A2, G-2, G-3, G-1 split) are as R_ZS asked.

### 3.2 Z0P: `frameChange_holds`: OK
The statement is unchanged (Statements.lean sha `3a0ccfcb`). `frame_jets` and `g3_bound` have the R_ZS §1.2 form;
`D ≤ √(1+s_m²)` is from Cauchy–Schwarz. Kernel-checked, with no extra premise. `StrictMonoOn` is used only for
`x_m(p) ≤ x_m(q)`, which is harmless (F-A3).

### 3.3 Z5BP: `mirror_holds`: OK
`ReflAbout` is exactly the statement's premise. The `IsCDF` premise is unused, which is harmless (the statement is
stronger than needed).

`refl_of_symAbout_end` derives the reflection about `θend` from `SymAbout`, 2π-periodicity and
`θend = θ₀ ± π`: exactly the Q5 route. Transfers go through `NegRel`; derivatives of order ≥ 1 transform with
`(−1)^k`, the zero-order values by `h′(τ,x) = h(τ,−x)`. All OData/HypA/MemberDev bounds are absolute values or
squares on symmetric intervals, so they transfer. Correct.

### 3.4 Z4P: `ufineStrip2c_holds`, `hϑc_bsCanon`: OK WITH FIXES

**`hϑc` is a real addition, and it is discharged.** Round 1's argument that v2b is not derivable is sound: without a
link between `B.ϑ(τ,·)` at different τ, nothing ties J(t) to the chart arc. `hϑc_bsCanon` (Z4Discharge:21) is
correct in both cases:
- `σ > τ₁`: `Glue.contOn_ϑ_bsOfMod`. That is committed, with premises Num.TipS, SigmaTipBox, SymAbout, the solution
  clause on `[τ₁,σ]`, `a ≤ ¼` from (F2), and `MemReg` from `BS σ`.
- **`σ = τ₁`:** `regionV τ₁ τ₁ 14 Ymax` is the single slice `{τ₁} × [14, Ymax τ₁]`. Continuity there is that of the
  C¹ ray chart `y ↦ ϑ(τ₁,y)` (`MemReg.ray.ϑ_contDiffOn`), and the `congr` step identifies `p = (τ₁, p.2)`. Sound.

**Arc identification (`arc_in_chart`, Z4Arc:116).** I re-derived the numbers.
- `Φ(τ) = ϑ(τ, λ₁y_c/λ)` is continuous by `hϑc ∘ (id, λ₁y_c/λ)`; the point lies in `regionV` because `λ ≤ λ₁`.
- `Φ(τ₁) = ϑ₁(y_c) ∈ J(t₁)`, and `mem_arc_of_preconnected'` keeps `Φ(τ) ∈ J(t(τ))`. The exit step: leaving `J` would
  need `|ξ_C| ≥ 150λ₁`, but `q_re·150 ≤ 1e-5 + 0.09308·q_re·37.6135` with `q_re ≥ 0.9838` is false.
- `J(t)` has hand-off ray coordinate in `(112, 568)λ₁` (`300 − 187.61`, `380 + 187.61`). The chart ends sit at
  `≤ 14λ₁ + 1e-5λ₁` and `700λ₁ − 1e-5λ₁`, so neither end is in J. Then the IVT on the injective chart finishes the
  argument.

No Horizon is used; `eta_cone` gets its horizon from (F2) through `frame_bounds`.

**Fixes.**
- **Z4-1 (statement follow-up, before Z6).** `b4Open_v2_statement` (Statements.lean:239) has no `hϑc`. Its proof
  needs the strict OBounds at σ, which now come only from `memB4_closure_v2c` (Z4 v2c). v2b Z4 is not derivable, per
  Z4P round 1. Write `b4Open_v2c_statement` as v2b plus
  `ContinuousOn (fun p => B.ϑ p) (U1P.regionV B.τ₁ σ yG0 B.Ymax)` after `PathData`, in a new file. Glue discharges it
  at `late_open` with `hϑc_bsCanon` from `BS σ`.
- **Z4-2 (records).** `ufineStrip2_statement` (v2b) and `memB4_closure_v2` remain in the tree, unprovable or
  unusable. Mark them historical in a docstring (new-file rule permitting) so no one wires them.
- Z4-3 (minor). Two lints for unused hypotheses (Z4Jet `hF`, Z4L2 `ha0`) are harmless.

### 3.5 Z5AP: `h6GeomCone_v2_holds`: OK

**Horizon bypass (`meet_of_overlap_H`, ConeDev:27).** It is the proof of `meet_and_mem_of_handoff_overlap` with two
premises in place of the Horizon: a height `H` on `|η_c|` over the whole base arc on `[t₁,t]`, and the end-face gap
`(H + 0.08 X_c L_c)·0.16 < X_m L_m − 1.5 L_m`. The downstream lemmas (`endFaces_disjoint_of_common_pt`,
`noEndMeet_of_faces`, `lemmaO4_meet/mem`) are the committed ones, so it is sound.

The premises are discharged honestly. `H = 37.6135λ₁` comes from `Glue.eta_cone`, which uses (F2) only. The gap
`(37.6135 + 12)·0.16 = 7.94` is checked against `X_m L_m − 1.5L_m`, which is 75 (cone member, `X = 3`, `Lrel = 50`) or 56.5 (far 490,
`X = 2`, `Lrel = 113`), by `norm_num`.

The member deviations come from `memberDev_cone'/far'`. These apply the committed `memberDev_of` to the same
cylinders with unit `λ₁(1+10⁻⁵)` and `Glue.horizon_shift`. `tratio_*` gives `(t−t₁)/L⁴ ≤ 1.6001e-7 / 6.134e-9` from
`(1−4e-6)(t−t₁) ≤ λ₁⁴`. No `ā` enters.

**End-face drift (`member_point`, ConeMember:60).** The statement is the right one:
- slope `≤ tan(arctan 0.08 + dA)` with `dA ≥ d₁ + m₂^M Δ`;
- curvature `L_C|k| ≤ (1+s₀²)^{3/2} m₂^C + (L_C/L_M)(d₂ + n₃^M √Δ)`;
- `Δ ≥ d₀·0.16/0.9742`, `Δ ≤ ½`, `dA ≤ 1/10`.

The route is frame-invariant: tangent angle in C's frame at `p` equals the angle at the `t₁` point `p_e ∈ J_M ∩ J_C`
(≤ arctan s₀^C) plus the change along M (`d₁ + m₂Δ`). Kernel-checked. The instances, `Δ = 3.73e-4` (cone, from
`d₀ = 0.00227`) and `1.53e-4` (far, `d₀ = 0.00093`), satisfy `d₀·0.16/0.9742 ≤ Δ` with room (3.728e-4, 1.527e-4).
This closes the "numbers only" gap of `H6/EndFace.lean` §4.

**`lenC490 = 115` exactly (ConeFinal:206, 409–413).** `ψ ≥ 40` gives `x ≥ 0.7`: with `|g·q_im| ≤ 0.75227·AXcone`
(= 0.07002) and `0 < q_re ≤ 1`, `x·q_re ≥ 0.8 − 0.0700`, so `x ≥ 0.72998`. The Lean bound 0.7 is valid with room.
The piece length is then `50(X − x₃) ≤ 50·2.3 = 115 = lenC490`, equality in exact arithmetic, which is legitimate.
- No float is involved, and `norm_num [lenC490]` closes it.
- The tightness is only in the bookkeeping. A sharper `x ≥ 0.7299` would give 113.5.
- Cover.lean's `cone_piece_490` (110.95) is not used here.

**Unused premises.** `_hsym`, `_hend` and `0 ≤ sS, kS, nS` are unused, which is harmless (stronger theorem).

`ϑ₁(490) ∈ farCentres` is `left_mem_uIcc`, so the cone part rightly needs no `hfar`. The `t = t₁` case uses C's own
(H5) data against `sCov_ge`, `kCov_ge` and `K3_ge`.

---

## 4. What remains for zone III

1. **Z5c far: `h6GeomFar_v2_statement`** (Statements.lean:216, unchanged):
   ```lean
   ∀ S I γ θ₀ B τ' sS kS nS, IsCDF I γ → U1.SymAbout I γ θ₀ → Icc B.t1 ((B.P τ').t) ⊆ I →
     PathData S γ θ₀ B τ' → H5 γ B.t1 B.lam1 B.ϑ₁ B.θend → (B.θend = θ₀ + π ∨ B.θend = θ₀ - π) →
     (hfar : B.ϑ₁ 700 ∈ farCentres B.ϑ₁ B.θend) → MemB4 γ B τ' → AxisAngles (B.f B.τ₁) →
     0 ≤ sS → 0 ≤ kS → 0 ≤ nS → UFineStrip γ B.t1 B.lam1 B.ϑ₁ ((B.P τ').t) (stripSet2 …) sS kS nS →
     OBounds farFam γ B.t1 B.lam1 (farCentres B.ϑ₁ B.θend) ((B.P τ').t)
       (farSlope2 devC devF) (farK2_2 devC devF) (farK3_2 devC devF)
   ```
   - **Content:**
     - R1, centres < 640: pieces cone 300, cone 380, far 490 (lower side), own, upper side;
     - R2, centres ≥ 640: own plus two side members at `ξ_F = ±145λ₁` (IVT along F's t₁ arc). The
       `210 > 146.84` argument places them in `farCentres`, or in its mirror via `Mirror.mirror_end`;
     - `frameChange_holds` per piece, and the sums `farK3_2`.
   - **Reuse:** ConeDev (memberDev_far', member_C0, meet_of_overlap_H), ConeCase, ConeMk (generalised from the
     cone base: `hetaC` becomes a far-base height `H_F`. The gap against a cone member needs
     `(H_F + 0.08·2·113)·0.16 < 75`, i.e. `H_F < 450.7λ₁`, which is easy; against a far member, `< 56.5`), ConeMember, ConePiece, Mirror, and Cover's `far_R1_cells`/`far_R2_side`.
   - **Size:** 2.0–3.5k lines. The cone part took 3.2k.
   - **Risk:** far K₃ has room 3.8e-5 (relative, R_ZS §4). The cone proof replaced the gate's piece lengths by
     cruder Lean derivations (115 vs 110.95), with no slack left. If the far own (232) or side (120) piece lengths are
     derived as crudely, `farK3_2 ≤ farK3Lit` cannot absorb it. Run an exact pre-check of the Lean-route piece lengths
     against `lenFown`/`lenFside`/`lenF300`/`lenF380` before writing the far proof.
2. **`hfar` producer:** `B.ϑ₁ 700 ∈ farCentres B.ϑ₁ B.θend`. No Lean producer; this is Micah's decision (R_ZS G-1):
   (a) a hand-off hypothesis (≈20–50 lines of glue; it touches the main theorem's hypothesis list), or
   (b) a derivation, which needs S₁ tip-chart numerics that do not exist.
3. **Z6: `b4Open_v2_statement`** (Statements.lean:239) is to be restated as **v2c** with `hϑc` (Z4-1). As typed:
   ```lean
   ∀ S I γ θ₀ B σ ρ, σ < ρ → IsCDF I γ → U1.SymAbout I γ θ₀ → Icc B.t1 ((B.P ρ).t) ⊆ I → PathData S γ θ₀ B σ →
     (∀ τ ∈ Icc σ ρ, 0 < B.lam τ ∧ FrameLaw B τ ∧ MemReg S γ θ₀ B τ) → |B.alpha B.τ₁| ≤ alpha1 →
     H5 … → (θend = θ₀ ± π) → (hfar : …) → MemB4 γ B σ → AxisAngles (B.f B.τ₁) → StripReg B σ →
     UFine B Bf σ → ∀ᶠ τ in 𝓝[≥] σ, MemB4 γ B τ
   ```
   - **v2c:** add `ContinuousOn (fun p => B.ϑ p) (U1P.regionV B.τ₁ σ yG0 B.Ymax)`.
   - **Content:** strict OBounds at σ (`memB4_closure_v2c_Z4` + cone + far), arc extension past t(σ), continuity of
     graph functions in time, uniformly over the compact centre sets.
   - **Size:** 1.0–2.0k lines (R_ZS said 0.6–1.0k; the uniformity over the family is the expensive part).
4. **Glue to `late_open` / `late_closed`:**
   - a `PathData` producer for `bsCanon` from `BS(σ)` and the solution clause: none exists, 100–200 lines;
   - a `StripReg` producer from U-1(d) (`U1P.f_smoothV_of_modulation`): none exists, 80–150 lines;
   - `UFine B Bf σ` (Lemma U track);
   - `AxisAngles`: done (`axisAngles_τ₁`); `hϑc`: done (`hϑc_bsCanon`);
   - the final wiring into `late_open_statement`: 150–300 lines.
5. **Records:** commit `Zone3V2/Print.lean` or delete it; mark the v2b Z4 and closure as superseded (Z4-2).

**Zone III total still to do:** about 3.5–6.5k lines plus the hfar decision.
