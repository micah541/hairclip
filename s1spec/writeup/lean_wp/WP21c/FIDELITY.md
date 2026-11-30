# WP-21c fidelity table (level 2 of the E_I lemma)

Lean term ↔ text (`ei` = `fix27_texts_v44/ei_lemma_v4c_v44.tex`) ↔ verifier (`V` = `step3nl_v4c/verifier/rhs_iv.py`,
`_ei_v4`) ↔ constants (fields of `EIS.NumEIW` / `EIS.NumEIT` / `EIArith`, all `@cert`-tagged in `EIS/`; the EI2 files
add no literal). Every row of `EIS.I2` / `EIS.L2` is matched by `I2_eq` (`Level2.lean`, `ring`) to the right side of
exactly one Lean bound. Writer: WP-21c agent; to be re-read by the RC reviewer.

| `I₂`/`L₂` summand (EIS/Expr.lean) | Lean bound (EI2/) | text | verifier | constants / sups |
|---|---|---|---|---|
| `−½V₄² − MU2·V₂² + E1·V₁V₂ + E0·V₀V₂` | `t1L2_C` (generic `t1_level2`, flux `QT1`) | ei:129 (i) level 2; RC3 §4 | :180 "4.1"; `I2n` | `MU2` (`mu2Hair = mu1Form(…, a₂, a₂′, a₂″, 2a₂′+a₁, 2a₂″+a₁′, a₂″+2a₁′+a₀)`, `mu2Hair_eq`), `E1` (`e1Hair = a₁″ + 2a₀′`, `e1Hair_eq`), `E0` (`e0Hair2 = a₀″`, `c1j_e0'`) |
| `(CF0·D₄ + CF1·W₃ + CF2·B + CF3·W₁)·𝒟_V` | `t2L2_IR` | ei:130 (ii) | :182 "4.2" | `CF0..CF3` = `sup_IR |commCoef 3..0|·(W/ρ)^½`; `[L₁,ζ]g = −Σ coefⱼ g^{(j)}` (`commG_eq`); shape norms |
| `c̄·V₄𝒟_V + C₁·V₃𝒟_V` | `t3L2_C` | ei:131 (iii) | :183 "4.3" | `IR/ZA/ZB_c, _c_a, _c_b`, `s_{g1}` (`sups_tier3`) |
| `R_Q·𝒟_V` | `t4L2_IR` (majorant copied from `EI.t4_level0`) | ei:132 (iv) | :184 "4.4" | `k4_1..4`, `k3_1..3`, `IR_c*`, `S2r` |
| `Σ_Z·𝒟_V` | `t5Z1L2` (13 majorants `GZ`) | ei:133 (v) | :170–174 `NZ`, :185 | `ZA/ZB_d010..d300`, `_a`, `_b`, `ZA/ZB_A1`, `ZA/ZB_B1`, `hd_B0` (`hB0`, `HB0`), `ZA/ZB_kU`; `s_Z`, `s_G` (I8), `PSI1` |
| `r_{Wρ}R₅·𝒟_V` | `t5IRL2` (13 majorants `cIR`/`fIR`) | ei:134 (vi) | :175–179 `R5`, :186 | `IR_d010..d300`, `_a`, `_b`, `IR_A1`, `IR_B0`, `IR_B1`, `IR_kU`, `RWR`; `S2r`, `S1z`, `S2z` |
| `C_{0W}·𝒟_V` | `t6L2` (norm bound copied from `EI.t6_level0`) | ei:135 (vii) | :187 "4.7" | `C0P`, `C0Hb`, `S_all34` |
| `AB(T2·V₂² + 2Q2B·V₁V₂ + Q2B·V₀(V₃ + PSI1·V₂))` | `t8L2_identity` (generic `t8_level2_identity`), `t8L2_bound` | ei:137 `T₈` | :188 | `T2` (`(ψ′q/2 + 5q′/2 − 1, ψ′/2 + 5|k|/2)`), `Q2B` (`(q″, (cos θ)″)`), `PSI1` |
| `AB·TC2·QUF·W₁𝒟_V` | `t9kD_IR` (`T₉` part); `t9_Z1` (= 0 on `Z₁`) | ei:137 `T₉` | :189 | `TC2`, `IR_kU`, `QUF` (EIArith) |
| `ABx·|α|·NAB·𝒟_V` (+ `ABc·|α|·NAB` in `L₂`) | `wl2_t10` | `T₁₀` | :189, `L_list` | `NAB` |
| `BTx·np₃·𝒟_V + ABx·NP12·𝒟_V` (+ `BTc`, `ABc` parts in `L₂`) | `wl2_t11` | `T₁₁` | :190, `L_list` | `NP3`, `NH2`, `NP12` |
| `AB(DQ0^G·V₁ + DQ1^G·V₀)𝒟_V + AB·E_{At}𝒟_V` | `wl2_g12`, `t9kD_IR` (`κ_D w` on IR), `wl2_kD_Z1` (Hardy) | `T₁₂` | :191 | `DQ0`, `DQ1`, `EA0` (G), `IR_EA1`, `RWR`, `hd_EA1` (`hEA1`, `HEA1`) |
| `F^{(2)}_{nW}(α)·𝒟_V` in `L₂` | `t7L2` | `T₇` | `L_list` (`fnwd`) | `FNWd` |
| `𝒟_V ≥ ‖D₂v‖_W` | `wl2_D2v_le` | ei:74 | :142 | `two_PSI1 ≥ 2·PSI1` (EIArith), `PSI1`, `PSI2` |
| `K₂^OR` | `hK` in `ei_level2` (the OR parts of `T₂, T₄, T₅, T₆` and `orMod`) | ei:80 | flux lemma | – |

Splits of `|(a,b)| ≤ AB = AB_x + AB_c` and `|β| ≤ BT_x + BT_c` between `I₂` and `L₂`: `mod_level2`, identity `e`
(`ring`), as `EIMod.mod_level0` at level 0.
