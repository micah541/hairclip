# UNITM_M3: unit M, F-2 wiring, M3 (E2 done, E0 open), hair block assembly

29 Nov 2026, Opus. Lean: `CWFlow/Hairclip/ModM/` (uncommitted; **new files only**: `Exports2.lean`, `E02Block.lean`,
`M3Lemmas.lean`, `E2Mod.lean`). No existing file was edited; U1P/, Cells/, E02S/ untouched. Records: `LOG.md` (real
times, successor plan), `logs/` (every compile), `tools/gate_e0.py` → `out/gate_e0.json`, `out/` lints and numerics
table, `snap/` (4 Lean files + gate script, `SHA256SUMS`). Nothing here says step 3 is closed.

## Hygiene
- Each file compiled with `lq.sh … 4000`, one at a time, autoImplicit false, final compiles rc=0 in dependency order
  (`logs/c_*.log`); sources unchanged afterwards.
- 11 axiom guards, all `[propext, Classical.choice, Quot.sound]`. No sorry/axiom/native_decide/implemented_by/
  maxHeartbeats/set_option (only `set_option pp.parens` for a `#print`). No lake, no commit.
- `int_lint`, `int_plus_lint`: 0 hits / 4 files. `numerics_table --strict` on ModM: 148 OK, 0 FAIL. No new literal.
- No statement weakened. The only numeric facts used are closed `norm_num` facts at `e02C`/`modC` (`1/AG_MIN ≤ CB1`,
  `0 < kDetlo`, signs of `CA0, CA1, CB0, CB1, RA2, RB2, GABN, NF12, N3E2, NH2R, XW_COEF`).

## Proved
| file | content |
|---|---|
| `Exports2` (task 1, RM4 F-2) | `modBounds2_holds`, `modBoundsR2_2_holds`, `modFine2_holds`: the three exports stated on `ModHyp2` (with `Bf`), conclusions unchanged, via `ModHyp2.toModHyp`. Top-level hypotheses are now `NumNl0 + F3Reg` in place of `NlPair`. |
| `E02Block` (RM1b F-1 (a), (b); R_WP20 N-1) | `ModHairNum` (`NumMod, NumNl0, F3Reg, NumModE0, NumEIT, Continuous D.f3`); `ebox_of` (`EBox ← E0Box + H8Box + JetBox16`); **`modHyp2_of_E02`, `modHyp_of_E02`** (ModHyp from the E02 list + `ModHairNum`; `valid ← EIBox.Bf`, `d1core ← EIBox.Bc`, `ModArith` = `modArith_hair`, `NlPair` = `nlPair_of_modC3`); **`E02_hair_block_statement`** (= `E02_hair_statement` + `ModHairNum`) and **`E02_hair_block_of_mod`**: it follows from `E0_mod_hair_statement` and `E2_mod_hair_statement` with the proved E02S pieces (split, lin, comm, `E0_nl_hair`, `E2_nl`). Aliases `E02S.E0_nl'`, `E0_nl_hair'`, `E2_nl'`. |
| `M3Lemmas` | `a1_diff`, `b1_diff` (w-parts of `A₁, B₁`, exact algebra); `L²(ρ)` calculus `nrm_add_le`, `nrm_cmul`, `nrm_le_pt`, `nrm_comb`. |
| `E2Mod` (task 2, E2 half) | `dAB_pt` (pointwise `|χ(A₁(u)−A₁(u₀))| ≤ (1+C_{A0})|w̃| + C_{A1}|χw′|`, B with `C_{B0}, C_{B1}`, from `NumE0T.drift`); `chiAB_norm` (`‖aχA₁(u)+bχB₁(u)‖ ≤ |(a,b)|(u0pr + wprt)`); **`E2_mod_hair : E2_mod_hair_statement`** (lead by `q2lead` with `y = M⁻¹l`, `(a,b)−y` by `ModFine`, `β` and `|(a,b)|` by `ModBounds`, forcing, `‖D_ρw̃‖ ≤ D_q`; the right side is `rhsE2mod e02C eiC` exactly, by `ring`). |

## Gate (before the E0 proof)
`tools/gate_e0.py` (exact Fractions on the Lean literals, input hashes recorded): every E0 composite node passes on
the `N3P` route (`NumSpectral.proj123`) as well as on the `N3Pi` route — LOOPC, H12AB, H12B room 1.9e-2, HOB 4.1e-3,
NEEDE 4.5e-4, FNEED vs `f572` 6.6e-2, `Π₃^true + (N(α_E) − 25)α_E ≤ PI3` 0.150 (relative). So the E0 proof does not
need a Lean derivation of `N3Pi`. **Not gated:** the map of the E-loop `w`-parts and `d_lead` onto
`BETA0_dlead·A + QB·Qs + BTs + BETAF·F_n` (successor plan 1a); no E0 proof was started.

## Statements that need review
1. `E02_hair_block_statement` and `ModHairNum` (is the extra hypothesis set right; `Continuous D.f3` kept separately
   from `F3Reg`, as RM4 F-3 discusses).
2. `modHyp2_of_E02` / `ebox_of` (the E02 list really gives `ModHyp`; needs `H8Box`, so E2 only in the combined form).
3. `modBounds2/modBoundsR2_2/modFine2_statement` against `Statement.lean` (only `ModHyp → ModHyp2`, `+Bf`).
4. `E2_mod_hair` uses `E2_mod_hair_statement` of `E02Hair.lean` unchanged (RM1b: "not checked true" — now proved).
5. `chiA0/chiB0`, `dAB_pt`, `chiAB_norm` (the `u0pr`, `wprt` forms).

## Still open
- **`E0_mod_hair_statement`** (M3 core) — hence `E02_hair_block_statement` is proved only conditionally on it
  (`E02_hair_block_of_mod`). Plan in `LOG.md` §Successor plan 1 (a new β-row assembly that keeps the E-loop α-lead
  exact, a second gate on its remainder, then the E0 lemma (i)–(v) pieces, all inputs located).
- Task 3: `bridgeM_statement`, `subM_statement`, `ContSet` instance for `BmodM` (closedness of `CoreBoxes`) — not started.
- Task 4: R-2 strip derivation from `NumModFF.kapR + f3c1`, `ModHyp` on `NumModFF` — not started.
- Records: aggregator + `lake build` + commit (Micah's go); pin of the gate output.
