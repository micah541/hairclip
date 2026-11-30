# WP-18a report: Toolkit I (25 Nov 2026)

Status: delivered. 6 new files in `CWFlow/Hairclip/Toolkit/` (985 lines). All compile (`lq.sh … 4000`, one at a time, rc=0).
- No sorry, axiom, native_decide or maxHeartbeats.
- 25 `#guard_msgs` axiom guards pass: [propext, Classical.choice, Quot.sound].
- Import lint: heavy=[], at most 2879 MB. int_lint: 0 hits.

No existing file was edited and nothing was committed. Hashes are in `snap/SHA256SUMS`; the log is `WP18a_LOG.md` and the raw logs are in `logs/raw_*_F.log`.

## Contents (namespace `CWFlow.Hairclip.Toolkit`; K6/IBP is imported and reused, not duplicated)
| File | Lemmas | Text / fidelity key |
|---|---|---|
| WL2 | `mul_le_young`, `abs_mul_abs_le_young`; Cauchy–Schwarz from **integrability only** (`integral_W_abs_mul_le_of_ii`, `abs_integral_W_mul_le`, `integral_W_coef_mul_le_of_ii`; jumps of v⁗ allowed); `wl2_le_of_sq_le`, `wl2_le_iff_sq_le`, `wl2_le_mul_of_abs_le`, `wl2_le_of_abs_le`, `wl2_const_mul`, `wl2_add_le` (Minkowski), `wl2_mono_interval` (zone ≤ global norm), `wl2_le_ratio` (W ≤ r²ρ ⇒ ‖f‖_W ≤ r‖f‖_ρ), `wl2_sq_add_adjacent` (zone rule), integrability helpers | `ei:77`; `RWR` = sup_IR (W/ρ)^{1/2} (`c1_cut_sups.py:80-86`) |
| Interp | `interp_identity` (flux W f f′ + ½Wψ′f²), `interp_sq_le`, `interp_le`, `interp_level0` (V₁ ≤ √(V₀(V₂+cV₀))), `interp_level2` (V₃ ≤ √(V₂(V₄+cV₂)), Jet4 with jumps) | `ei:40`; hypothesis ψ′²−ψ″ ≤ 2c is the definition of `c1W` (½ sup(ψ′²−ψ″)₊, SOB_NOTES (I1_W), key `W/c1W/R=60` = 0.8477) |
| Sobolev | `WJet1` (+ `WJet2.toWJet1`, `mono`); `sq_le_right`, `sq_le_right_K`, `abs_le_right_K` (f(b)=0: W f² ≤ Ψ‖f‖²+2‖f‖‖f′‖); `sq_le_left`, `sq_le_left_K`, `abs_le_left_K` (f(a)=0, ψ′≥0: f² ≤ 2K‖f‖‖f′‖); `hardyPhi`, `abs_le_hardy`, `wl2_le_hardy` | `ei:42,133,134`; SOB_NOTES (I2),(I2_W): `KW`/`W/K_W_region/*`, `rho/K_region/*`, `PSI1W`; `supv2`, `S1z`, `S2z`; `c4_hardy.py`: Φ = ∫_{x0}^x 1/W, h² ≥ ∫_Z W A², H² ≥ ∫_Z W A²Φ (= `HD[α][hA0,HA0,hB0,HB0,hEA1,HEA1]`, `C0Hb` with x0 = 34.25) |
| CutoffIBP | `cutoffDer`, `cutoff_ibp_identity` (I10: ⟨v,ζf′⟩_W = −∫W(ζv′+(ζ′−ψ′ζ)v)f, f′ may jump), `abs_sub_le_kappa`, `wl2_cutoffDer_le` (≤ V₁+κV₀), `abs_integral_cutoffDer_le`, `cutoff_ibp_three_zones` (global V₁,V₀ × zone ‖f‖, the form of `rhs_iv.py:161-163`) | `ei:77,133-136,151(b,e)`; `KAP_IR/Z1/OR/KAP` = sup(|ζ′|+ψ′ζ) (`c1_cut_sups.py:87-91`) ≥ \|ζ′−ψ′ζ\| |
| HairKWIR | `kwir := (1+16.25²)²`, `kwir_eq` (= 70258.12890625 exactly), `one_le_kwir_mul_wW` (on IR, via `Step3.wW_eq`), `sq_le_IR_kwir` (hair instance: f(10.25)=0 ⇒ f² ≤ 2·KWIR·‖f‖‖f′‖, norms over the hair-clip `wW` on [10.25,60]) | `KWIR` raw 70258.12890625001 (`c1_cut_sups.py:85`), `rhs_iv.py:62,135-136` |
| All | index | – |

Flux identities checked in sympy (`tools/flux_check_18a.py`; `logs/flux_check_18a.txt`): interp, I10 and the Sobolev FTC all have residual 0. Lean then checks each R′ with `ring`.

## Notes for the users of the toolkit (21a/21b/21d) and for the reviewer
- The certified constants enter as hypotheses: `c` in `interp_*`, `Ψ` and `K` in the Sobolev lemmas, `h`/`H` in `wl2_le_hardy`, `κᵢ` in `cutoff_ibp_three_zones`, `r` in `wl2_le_ratio`. Tagging them as `Num` fields is left to WP-13b and the packages.
- **Semantic point for RC (H, Φ).** `c4_hardy.py` bounds ∫W A²Φ box by box with W_up(x_lo) and Φ_up(x_hi). That bound matches hypothesis `hH`, provided the Lean `W` and the script's `W` (`int_common.W_up('2')`) are the same function.
- **Semantic point for RC (KAP sup).** `KAP_*` is a sup of |ζ′|+ψ′ζ. Using it in Lean also needs 0 ≤ ψ′ζ, which `abs_sub_le_kappa` makes explicit.
- **Not in scope.** I8 (‖v″²‖_W ≤ sup|v′|(3V₃+Ψ₁V₂)) and the derived-sup assembly belong to 21c/21d.
- **Sobolev regularity.** The Sobolev and Hardy lemmas assume continuous f, f′ (C¹). That is enough for v′, v″ and w; v‴ with a jump-differentiable f″ is not needed by any listed key.
- `WJet2.toWJet1` lives in the Toolkit namespace, so call it as `WJet2.toWJet1 h`, not `h.toWJet1`.
