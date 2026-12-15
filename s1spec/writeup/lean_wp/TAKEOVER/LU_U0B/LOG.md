# LU_U0B: Exact Lean-Shaped Rational Replay Gate (`Z3D.ZoneIIICore`)

Pure Python stdlib exact `fractions.Fraction` replay (`tools/u0b_replay.py`, zero `flint`/`arb`), checking every arithmetic/transcendental step via closed Lean-shaped bounds (`H6.sqrt_le_q`, `Zone3V2.rpow_pExp_le_of`, `Real.sum_le_exp_of_nonneg` for `log`, `Real.exp_bound` for `log(3/2)`, `H6.tanAdd_bounds` vs `tanAdd_sharp`).

- **Command:** `python -I s1spec\writeup\lean_wp\TAKEOVER\LU_U0B\tools\u0b_replay.py` (`EXIT_CODE=0`, `8.83 s`)
- **Logs / Output:** `out/u0b_replay.log`, `out/u0b_replay.json`
- **Inputs pinned:** `s1spec/writeup/lemmaO_v32/lemmaR_consts.json` (`sha256: 56b67482...`, `R4_upper = 0.366035` at `L_m = 50.0`).
- **Exact constants:** `cdU` (`LemmaU/Profile.lean:47`), `H_F2 = (1 - 4 ā) / (1 - 4·10⁻⁶)` (exact `FrameLaw` / `Zone3V2.Cone.tratio` horizon overhead on `N2_3`).

## 1. Key Findings

1. **`H6.tanAdd_bounds` alone is NOT sharp enough for `R1` (`boxIII.b0`)**: replacing `cos d` by `1` in the numerator of `(s cos d + sin d)/(cos d - s sin d)` adds `s·d²/2 ≈ 2.6e-6` (`~2.6e-5` rel), making `R1 + tan=H6` fail `boxIII.b0 ≤ 0.10032` (`0.100320932`, `-9.29e-6`).
2. **`tanAdd_sharp` (`tan d ≤ d / (1 - d²/2)`, `(s + tu)/(1 - s·tu)`) fixes `R1` completely**: even with the repo's existing `H6.devC`/`H6.devF` (`R1`), `eps = 1e-5` frame drift, `ell = 0.40546`, and `1e-6` Jacobian safety on `ramp`, **every single check passes**:
   - `cell_1/4`: `ALL_OK(1e-6J) = True` (`boxIII.b0` room `+1.66e-5`, `ramp.N2_3` room `+1.88e-5`).
   - **`pointwise_contH3_N8` (8 sub-intervals on `[253-ε, 379.5+ε]`, continuous `(H3)` window `[rh/1.5, rh]`, no cell scan!)**: boosts `boxIII.b0` room 11× to **`+1.95e-4`** (`0.1003005 ≤ 0.10032`), `ramp.N2_3(H_F2, 1e-6J)` to **`+3.84e-5`** (`25349.026 ≤ 25350`), `intIII` R6 to `+33.4% / +30.9% / +8.36%`, `boxOutIII` to `+75.5% / +65.9%`.
   - Note: `pointwise_contH3_N1` (single interval without 8-way split) fails `ramp.N2_0` (`-1.2e-3`) because `U1(379.6)/253` inflates `bz`; 8 sub-intervals completely eliminates that blowup.
3. **`R2` (exact `LemmaO/NumbersCone.lean` + `NumbersFar.lean` + `H6.cone_C0_dev`)** gives even cleaner rooms (`boxIII.b0` `+2.33e-4`, `ramp.N2_3(H_F2, 1e-6J)` `+5.44e-5`), with `R2_sharpC0` (`C0 = 0.00226525`) adding tiny extra room on `N2_0`/`bz`.
4. **No literal pad in `LemmaU/Spec.lean` or `Z3D/Box.lean` is needed.** Current repo literals already pass across the board with exact Lean-shaped rational enclosures.

## 2. Matrix Summary (selected configurations)

| Config (`variant \| tan \| ell \| eps \| scan`) | `boxIII.b0` room | `boxIII.b1` room | `boxIII.bz` room | `ramp.N2_0` room | `ramp.N2_3(H_F2, 1e-6J)` room | `intIII` R6 worst room (`k=2`) | Status |
|---|---|---|---|---|---|---|---|
| `R1 \| H6 \| 0.40546 \| 1e-5 \| cell_1/4` | **`-9.29e-6` FAIL** | `+7.65e-4` | `+8.34e-4` | `+5.43e-4` | `+1.57e-5` | `+8.29%` | FAIL (`b0`) |
| `R1 \| sharp \| 0.40546 \| 1e-5 \| cell_1/4` | `+1.66e-5` | `+7.66e-4` | `+8.34e-4` | `+5.44e-4` | `+1.88e-5` | `+8.36%` | PASS |
| **`R1 \| sharp \| sharp \| 1e-5 \| pointwise_contH3_N8`** | **`+1.95e-4`** | **`+9.97e-4`** | **`+8.03e-4`** | **`+4.82e-4`** | **`+3.84e-5`** | **`+8.36%`** | **PASS** |
| `R2 \| H6 \| 0.40546 \| 0 \| cell_1/4` | `+2.92e-5` | `+1.02e-3` | `+1.10e-3` | `+1.08e-3` | `+3.17e-5` | `+8.31%` | PASS |
| `R2 \| sharp \| 0.40546 \| 1e-5 \| cell_1/4` | `+5.50e-5` | `+1.02e-3` | `+1.10e-3` | `+1.08e-3` | `+3.47e-5` | `+8.38%` | PASS |
| **`R2 \| sharp \| sharp \| 1e-5 \| pointwise_contH3_N8`** | **`+2.33e-4`** | **`+1.25e-3`** | **`+1.07e-3`** | **`+1.02e-3`** | **`+5.44e-5`** | **`+8.38%`** | **PASS** |
| `R2_sharpC0 \| sharp \| sharp \| 1e-5 \| pointwise_contH3_N8` | `+2.34e-4` | `+1.25e-3` | `+1.08e-3` | `+1.03e-3` | `+5.44e-5` | `+8.38%` | PASS |

## 3. Arb Cross-Check (`D5A/gate/out/d5a_gate.json`, `d5a_gate_r6_R1_4.json`)

Every exact `Fraction` enclosure is `>=` the corresponding D5A `arb` bound (excess: `R1.Z1` `+2.67e-5 / +1.02e-6 / +7.28e-7`, `R1.N2` `+1.46e-6..+5.91e-6`, `R1.intIII_R6` `+3.07e-3 / +2.04e-4 / +9.25e-4`; `R2` identical range).
