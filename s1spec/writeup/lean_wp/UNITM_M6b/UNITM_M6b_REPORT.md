# UNITM_M6b: unit M, M6b (`NlIBP`), `NumNlInt`, and `NlPair` from certified and structural inputs

29 Nov 2026, Opus. Lean: `CWFlow/Hairclip/ModM/` (uncommitted; new files only). Records: `LOG.md` (real times),
`logs/` (every compile), `tools/` (`sym_reflect.py` sympy precheck → `out/sym_reflect.json`; `c.sh` compile wrapper),
`out/` (lints, numerics table), `snap/` (9 new files, `SHA256SUMS`).

Nothing here closes step 3.

## Hygiene

- Every new file was compiled with `lq.sh … 4000`, one at a time, `autoImplicit` false. The final in-order recompile of
  all 9 files gave `rc=0` (`logs/c_*_fin.log`).
- Guards are std only (`[propext, Classical.choice, Quot.sound]`): 16 in `NlPairM6bAll.lean`, plus the guards in
  each file.
- None of these appear: sorry, axiom, native_decide, implemented_by, maxHeartbeats, set_option. No lake, no commit.
- `int_lint` and `int_plus_lint` give 0 hits in 9 files.
- `numerics_table --strict` on ModM: 148 OK, 0 FAIL. No new numeric literal was added.
- The snapshotted UNITM_M6 files are unchanged (`cmp` against `UNITM_M6/snap/`, 16/16 equal). E02S/, U1P/ and
  Cells/ were not touched. No statement was weakened.
- Precheck (step 5): the sympy check `tools/sym_reflect.py` passes (`all_ok`). Under `(m, q, u₁, u₃) ↦ −(m, q, u₁, u₃)`,
  `F` is invariant, `c₀₁₀` and `c₁₁₀` are odd, and the rest are even. In Lean this is `Fgr_reflect`, proved by `ring`.
- No step used numeric literals, so no exact-rational precheck was needed.

## Proved (new files)

| file | content |
|---|---|
| `NlPairBD` (pure Mathlib) | `BD n f`: `f` is `C^{n−1}` on an open `O`, `f^{(n−1)}` is differentiable off a finite `E`, and `f^{(n)}` is bounded on `[a, b]` off `E`. `BD` is closed under `+`, `·` and **composition with a `C^∞` function of a `Fin m` jet** (`bd_comp`, by induction through the chain rule). This replaces a Faà di Bruno formula. Also `bd_of_reg` (the `s5/s5b`, `c4/c4b` pattern) and the consequences `bd_hasDerivAt`, `bd_contOn_iter`, `bd_top`. |
| `NlPairGReg` (step 3) | `S5Reg D B` (the `s5/s5b` fields; `S5Reg.of_eiReg`); `Fv` (`F` on `ℝ⁹`, `C^∞` where `al ≠ 0`); `dF_eq_fderiv`; `dC_i = Gi∘(masked jet)`; `u₀ ∈ BD 5`, `f₃, χ ∈ BD 4` (χ smooth off its two breaks: existing `EI.contDiffAt_chi`, `EI.chi_jet_bound`); `Ψ_j ∈ BD 4`; **`bd_g : g_i = dC_iΨ_j ∈ BD i`**; `bd_g0` (`g₀` is continuous). |
| `NlPairChain` (step 2) | the quadratic chain rule via the jointly smooth `Φ_Y, Φ_A, Φ_B` and the slot-derivative lemmas `hd_full/hd_c/hd_s/hd_r`, `lin3`; `D3f_sub` (`Θ` is affine in `z₂`); the flux `Rfl = B_lin + ΨD₄w‴ + P`; **`flux_hasDerivAt`**: `R′ = ΨN(w) − (wΛ + QR)` at every point where `g_i ∈ C^i`, `Ψ ∈ C³`, `w ∈ C⁴` and `al ≠ 0`. |
| `NlPairBdry` (step 5) | germ parity `ideriv_even0`, `ideriv_odd0` (the odd case is new, RM3 F-2); `p_neg`, `q_neg`, `psi2_neg`, `m_neg`, `rho_neg`; `Fgr_reflect`, `dF_reflect`, `dCf_neg`, `PsiI_neg` (on `(−1, 1)`, via `F3Reg.even`); **`Rfl_zero`** (`R(0) = 0` by parity, using `A(0, s, 0) = B(0, s, 0) = 0`); **`Rfl_end`** (`R(x_χ₁) = 0`, `χ` flat). |
| `NlPairCont` (steps 4, 6) | `Pex_eq_F` (`P_ex` through `DΦ_A`, `DΦ_B`); continuity where `al ≠ 0` of `QR` along the jet (`cont_QRJ`) and of `N(w)` (`cont_NAt`). |
| `NlPairIBP2` | step 1, `psiPair_eq`: `Ψ_i-pairing = ∫Ψ_iN(w)`. Steps 6/7, `lam_GA`: `Λ_j` is a.e. bounded and measurable. `cont_Rfl`. **`nlIBP_hair : tip box → F3Reg D Bf → NumE0T S D C → 6(1−AG_MIN) < 1 → NlIBP S D B`** (FTC `K6.integral_eq_of_flux`, exceptional set `B ∪ B_f ∪ {x_χ₀, x_χ₁}`). |
| `NlPairFinal2` | `numNlInt_of` (`S5Reg + F3Reg + NumE0T + tip + NlIntGam → NumNlInt`); `nlPair_of_modC2`. |
| `NlPairGam` (step 7, `γ` part) | `par_deriv_pt`, `pd2_cd` (parametric mixed partials of a jointly `C^∞` function are `C^∞` in the parameter); `Q₀ = Φ₀(P(x), ·)` everywhere; `Q₁, Q₂ = Φ₁, Φ₂(P(x), ·)` on the jet box; `gam_cont`; **`nlIntGam_of`**; **`nlPair_of_modC3`**; `ModHyp2` and `ModHyp2.toModHyp`. |
| `NlPairM6bAll` | aggregator: 16 guards, plus `#print`/`#check` of the new statements. |

**Final theorem (step 8):**

```lean
theorem nlPair_of_modC3 {S : Shrinker} {D : SlowData} {B Bf : Finset ℝ}
    (hlo : -2.25 ≤ S.sigmaTip) (hhi : S.sigmaTip ≤ -2.249) (h0 : NumNl0 S D modC) (hf : F3Reg D Bf)
    (hT : NumE0T S D e02C) : NlPair S D modC B
```

- `NlIBP` and `NumNlInt` are no longer hypotheses. Following RM3 F-1, `NumNlInt` is built inside the proof after the
  state is introduced, from that state's `EIReg.s5/s5b`. It is not a top-level hypothesis and not in `ModHyp2`.
- The earlier `nlPair_of_modC` (UNITM_M6) is conditional on `NlIBP` and `NumNlInt` (RM3 F-5).
  `nlPair_of_modC3` discharges both.
- RM3 F-3: `ModHyp2` is `ModHyp` with `nl : NlPair` replaced by `nl0 : NumNl0` and `f3r : F3Reg D Bf`;
  `ModHyp2.toModHyp` works at `modC`/`e02C`.
  - Hypothesis-ledger note: `F3Reg` is structural [hand]. It holds because `f₃ = χF − aη₁ − bη₃`
    (`lyap_copy.py:203`), taken as its even extension.
  - Owed: one text sentence saying that `f₃` on the line is the even extension.

## Statements that need review

1. `S5Reg`: it is exactly `EIReg.s5/s5b`.
2. `BDf.BD`: the definition, and that `bd_comp` covers the use made of it.
3. `Rfl` (the flux) and `flux_hasDerivAt`. In particular, the value `ΨN − (wΛ + QR)` matches the `f − g` of
   `integral_eq_of_flux`.
4. `NlIntGam`: an intermediate structure, now proved. `numNlInt_of`, `nlIBP_hair`, `nlIntGam_of`, `nlPair_of_modC2`,
   `nlPair_of_modC3`.
5. `ModHyp2`: it has the same fields as `ModHyp` apart from `nl`. The fields were copied by hand, so check them against
   `Statement.lean:209–232`.
6. The `Φ₀, Φ₁, Φ₂` representatives (`Q0_rep`, `G1_rep`, `G2_rep`), and `R1A`/`R2A` against `R1c`/`R2c` (`dF2_eq`).

All of these are printed in `logs/c_NlPairM6bAll_fin.log`.

## Still open

- **Records:**
  - ModM is untracked: no `ModM/All.lean` import of the new files, no lake build, no commit (Micah's go needed);
  - the Fable review of UNITM_M6 and of this unit;
  - pin stage for `agent_mod/ibp` and the G1 replay (R-4).
- **Text:**
  - the `f₃` even-extension sentence;
  - `nlPair_of_modC` wording, which is conditional (F-5);
  - docstring and report-header fixes listed in RM3 F-4.
- **RM3 F-4 (`lam_gram2` where `NlPairRed`'s role is re-exported):** not done. This unit re-exports nothing from
  `NlPairRed`; `nlPair_of_modC3` goes through the unchanged `nlPair_of`. A re-export that uses `lam_gram2` would need
  a new version of `NlPairRed`, which is snapshotted under review.
- **Inputs of `nlPair_of_modC3` that remain hypotheses:**
  - `NumNl0` (certified, ibp_run; pin owed);
  - `NumE0T` (certified);
  - `F3Reg` (structural, [hand]);
  - the tip box.
