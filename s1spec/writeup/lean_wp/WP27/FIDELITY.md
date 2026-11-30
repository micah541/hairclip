# WP-27 fidelity table: Lean ↔ `author_items/author_items.tex` (Prop 1 = `P`, l.52–57; Cor 2 = `Pcor`, l.97–113)

No verifier constants are involved (the proposition is qualitative; PLAN_CORE_v2 row 27: "fidelity target: none").
Lean files: `CWFlow/Hairclip/P3/` (repo `agents/lean/CWFlow`, HEAD 40142fe, uncommitted).

## Statement (`P3Statement.lean`)

| Lean | text | match / deviation |
|---|---|---|
| `dxk a b h k t x` = `iteratedDerivWithin k (h(t,·)) [a,b] x` | `∂_x^k h`, `h ∈ C^∞([t0,T)×[a,b])` (l.53) | same; derivatives within the closed interval (smooth up to `x = a, b`) |
| `gv` = `√(1 + h_x²)` | `v` (l.48) | same |
| `kap` = `h_xx · (v³)⁻¹` | `κ = h_xx v⁻³` (l.48) | same |
| `phi 0 = kap`, `phi (j+1) = v⁻¹ ∂_x phi j` | `φ_j = ∂_s^j κ`, `∂_s = v⁻¹∂_x` (l.48) | same |
| `dth t0 T h t x` = derivative of `h(·,x)` within `[t0, T)` | `h_t` | same (one-sided at `t0`) |
| `P3Hyp.eqn`: `dth = −∂_x(v⁻¹ ∂_x κ)` on `[t0,T)×[a,b]` | (G) `h_t = −∂_x(v⁻¹∂_xκ)` (l.49–51) | same |
| `P3Hyp.smooth`: `ContDiffOn ℝ ∞ h (Ico t0 T ×ˢ Icc a b)` | `h ∈ C^∞([t0,T)×[a,b])` | same |
| `P3Hyp.slope/curv/energy` | (i) `sup|h_x| ≤ Σ`, (ii) `sup|κ| ≤ K`, (iii) `∫_a^b κ_s² dx ≤ E`, all `t ∈ [t0,T)` (l.54–55) | same (`κ_s = phi 1`, measure `dx`) |
| `a < b`, `t0 < T` (`T : ℝ`) | `a < b`, `t0 < T < ∞` | same |
| `∀ c d, a < c → c ≤ d → d < b` | "every compact `J ⊂ (a,b)`" | equivalent (every compact subset lies in such `[c, d]`) |
| part 1: `∀ m, ∃ C, ∀ t ∈ [t0,T), x ∈ [c,d], |phi m| ≤ C` | `sup_{[t0,T)×J} |∂_s^m κ| < ∞` | same |
| part 2: `∀ j ≥ 1, ∃ C, |dxk j| ≤ C` | `∂_x^j h (j ≥ 1)` bounded on `[t0,T)×J` | same |
| part 3: `∀ j, ∃ C, |∂_x^j (dth slice)| ≤ C` | `∂_x^j h_t (j ≥ 0)` bounded | same (`∂_x^j` within `[a, b]` of the slice of `h_t`) |
| part 4: `∀ j, ∃ g, TendstoUniformlyOn (dxk j) g (𝓝[<] T) [c,d]` | "`h(t,·)` converges in `C^∞(J)` as `t ↑ T`" | same (every derivative, incl. `j = 0`, converges uniformly) |
| `P3_uniform_statement`: one `C` for all `h` with `P3Hyp` (same `a,b,t0,T,Σ,K,E`) and `h(t0,·) = h₀` on `[a,b]` | "bound depending only on `m, J, a, b, Σ, K, E, T − t0` and `h(t0,·)`" (l.56) | **narrower**: `t0`, `T` fixed (the text's `T − t0` is translation invariance, evident and not formalised); dependence on `h(t0,·)` only through `[a, b]` |
| `P3_corA_statement` | Cor 2 (A) (l.99–100): `|h_x| < ¼`, `|h_xx| ≤ K₂`, `‖h_xxx‖_{L²(−X,X)} ≤ K₃` ⟹ `|κ| ≤ K₂`, `∫κ_s² ≤ 2K₃² + (9/4)XK₂⁴` | analytic content only, as `P3Hyp (−X) X t0 T ¼ K₂ (2K₃² + 9/4·X·K₂⁴)`; hypothesis `|h_x| ≤ ¼` (weaker than `< ¼`). **Not formalised**: the step-3 inputs (member B4, the tracked graph arc of §2, the cylinder frames) and part (B) (ray window, B3U) |

## Proof (by step of the text)

| text | Lean | note |
|---|---|---|
| Step 1 (l.59–62): `∂_tφ_j = −φ_{j+4} + Q_j + ζφ_{j+1}`, `ζ = −h_xφ_2`, `Q_0 = −κ²φ_2`, `Q_{j+1} = ∂_sQ_j − κφ_2φ_{j+1}`, weights `i+k+l = j+2` | `Evolution.pdt_Phi` (all `j`), `Qs`, `Qs_deg`, `hasDeriv_qev` | proved in Lean for every `j` (the note checks `j = 0, 1` by sympy); `Q_j` is a list of monomials with exactly the text's recurrence; algebraic cofactors from `tools/cofactor.py` (sympy), checked by `linear_combination` |
| `∂_s(v⁻¹) = −h_xκv⁻¹`, `∂_sh_x = κv²` | `Fields.pdx_W` (`∂_xW = −Pκ`), `pdx_P` (`∂_xP = κV³`), `pdx_V`, `pdx_Phi` | same, in `x`-form |
| Step 2 (l.64–66): (sob) | `Sob.sob_pt`: `φ_l² ≤ (β−α)⁻¹An_l + v̄(An_l + An_{l+1})` | linearised `2√A√B ≤ A + B`; uses Lemma O's `sq_le_avg` |
| Step 3 (l.67–73): `Y_j′` by two IBPs; `|χ_s| ≤ cη³`, `|χ_ss| ≤ c(η² + η⁴|φ_1|)`; (EI) | `Energy.flux_identity` (one flux identity, `R = χφ_jφ_{j+3} − (χ_sφ_j + χφ_{j+1})φ_{j+2}`), `energy_hasDerivAt`, `ei_pointwise`, `EIInt.EI_integral` | `η ∈ C²` (Lemma O quintic smoothstep, shifted: `Glue.ctf`), `η = 0` at the window ends (the note: `C_c^∞(int J)`); (EI) with explicit `c = 16c₁², 4c₂²`, `c₁ = 4M₁ + ΣK`, `c₂ = 12M₁² + 4M₂ + 12M₁ΣK + K²`, and `2Σ` on both cubic terms (text: `c` and `2Σ`) |
| Step 4 (l.74–76) | `StepsPt.step4_pt`, `Steps.step4`, `InductionB.intW2` | same estimates (`D/4` per pair) |
| Step 5 (l.78–84) | `step5_pt`, `Steps.step5_ptw`, `StepsAlg.step5_alg`, `Steps.step5`, `intW3` | `φ_2²φ_1` term: `g = η²φ_2`, `g² ≤ ‖g‖‖g′‖` (`sob_cpt`), then `|φ_1| ≤ (1 + φ_1²)/2` instead of Cauchy–Schwarz `a_1a_2`; same conclusion `Y_1′ + D_1 ≤ c(1 + a_2²)` |
| Step 6 (l.86–105): `P(m)`, four cases of `Q_m`, Grönwall | `mono_sorted` (the four cases), `mono_any` (any order), `qsum_le` (sum over `Q_m`), `step6_pt`, `step6_algA/B`, `Steps.step6`, `Gronwall.gronwall_D`, `Close.close_step`, `InductionA.close_S`, `InductionB.good_succ`, `good_all` | `σ ∈ L¹` replaced by the explicit continuous majorant `c_A(1 + a_2² + a_3²)`, `B` by `c_B(1 + a_m² + a_{m+1}²)`; Grönwall with an integrable coefficient proved here; `P(m)` carried uniformly over the class (dependence clause) |
| Step 7 (l.107–108) | `Step7.phi_bound0`, `Step7Poly` (`PolyF`: algebra of `h_x, v, v⁻¹, φ_n`, closed under `∂_x`; `dxk_bdd`, `dth_bdd`, `dth_poly: h_t = −vφ_2`), `Step7Conv` (`pdt_pdx_iter`: `∂_t∂_x^j = ∂_x^j∂_t`; `dxk_lip`; `lip_unif`) | same; the commutation `∂_t∂_x^j h = ∂_x^j h_t`, implicit in the text, is proved on rectangles |
| general `t0` | `Step7.shift`, `P3Hyp.shift`, `dth_shift` | time translation `t ↦ t + t0` |
| Cor 2 (A) (l.99–100): `κ_s = v⁻⁴h_xxx − 3h_xh_xx²v⁻⁶` | `Main.Phi1_formula`, `P3_corA_holds` | same formula and constant |
