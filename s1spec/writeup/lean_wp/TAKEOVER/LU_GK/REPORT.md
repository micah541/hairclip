# LU_GK Report: Exact Rational G-K Gate for Lemma U

- **Script:** `s1spec/writeup/lean_wp/TAKEOVER/LU_GK/tools/gk_gate.py`
- **Output:** `s1spec/writeup/lean_wp/TAKEOVER/LU_GK/out/gk_gate.json`
- **Determinism:** Two independent runs via `python3 -I` produced byte-identical `gk_gate.json` (`sha256 = ADBA0BA990F00470C25D16014C99680D81EE812B2C035189DFE5AD5175BBB026`), `EXIT_CODE=0`, `discrepancies = 0`.

## Scope and Exact Verification
All arithmetic inside `gk_gate.py` uses pure `fractions.Fraction` (no floating-point or interval arithmetic; `tables_exact.pkl` is decoded via a stdlib `pickle.Unpickler` mapping sympy numeric atoms directly to `Fraction`).

1. **Upstream M2 jet identities (`LU_M2/out/gk_coeff_list.json`):** All 8 checks verified `True` (`C1_calG`, `C2_dqA`, `C2_dqB`, `C3_A2_faa`, `C4_A1_leibniz`, `C5_A0_leibniz`, `C6_dq_integral_rep_numeric`, `C6_pUmax_le_M1`).
2. **Inner-ramp `comps_*` (`NumUHairComps.lean`):** Evaluated exact Faà di Bruno / Leibniz symbolic `At` at `U = 1/80`, `M1 = 52/100`, `p = 5123/5000`, `Fa_*_ramp`, `Fb_*_ramp` against `tables_exact.pkl`. All **20** `comps_*` lists (`Kraw_00..23`, `Kz_*`) match exact keys and satisfy `exact_q <= lit_q`.
3. **Outer-ramp `comps_*` (`NumUOuter.lean`):** Evaluated exact `At` at `U = 9/100`, `M1 = 52/100`, `p = 5123/5000`, `Fa_*_base`, `Fb_*_base` against `tables_exact.pkl`. All **20** `comps_*` lists (`Ko_00..23`, `Kzo_*`) match exact keys and satisfy `exact_q <= lit_q`. Every outer key referenced in `PUOuterDefs.coefRhs` matches `expected_outer` (`puouterdefs_keys_match = true`).
4. **Total `(m, c)` entries checked:** **70** (`discrepancies = 0`).
5. **Outer foot weights, `W33`, and structural zeros:** Using `M0z = 4/25`, `M1z = 267/500`, `M0 = 15/100`, `M1 = 52/100`, `ell1_lo = 4.054651e-1`, `chip_hi = ceil_12((15/8)/ell1_lo)`, `delo = 1/1000`:
   - `footw_out_0 == 0`, `W33_out_0 == 0`, `W33_out_1 == 0` verified exact `0`.
   - `lit_footw_out_1 = 4.38743233423e3 >= exact_q` (`slack_q = 11547619133/3125000000000000000`).
   - `lit_footw_out_2 = 4.83352165244e5 >= exact_q`.
   - `lit_W33_out_2 = 8.00001493991e0 >= exact_q = 80000149399/10000000000` (`slack_q = 1e-11`).
