# WP-16 report: graph operator over S1 and the w-equation (Nov 24, 2026)

**Status: done, statement and proof both compiled, with no sorry.** The only input this package does not prove is the
normal-graph chart at (τ, x). It enters as the hypothesis Prop `NormalGraphChartAt` inside the statements and is WP-15's
job (see "Dependency" below). Effort: about 4 agent-hours against an estimate of 15–30 h; 1,188 Lean lines in 9 new
files. No existing file was edited and nothing was committed.

## Files (repo `CWFlow/Hairclip/`, snapshot `snap/` + `SHA256SUMS`)
| File | Content |
|---|---|
| GraphOpDefs.lean | Jet-level and x-level defs: `alG`, `Jg`, `Jinv`; the seven coefficients `c000..c300` of F_curv, printed from `graph_struct.pkl` by `tools/gen_coeffs.py` (no hand transcription); `Fcurv`, `Fquar`, `Fgr` (=F); `c0`, `Lop` (=L); `A1`, `B1`, `Gmod`; `cq` (= c = 1−J⁻⁴); `d100, d010, d200, d110, d300, d000`; `Nlow`, `Nop`; `FAt, LAt, graphRHS, PhiF, NAt, cAt, NlowAt, MAt` |
| GraphOpAlgebra.lean | `Nop_eq`/`NAt_eq` (N = c w⁗ + N_low exactly); `cq_eq` (c = 1 + u⁗-coefficient); `d110_eq`, `d300_eq` (the text's closed forms); `Fgr_zero` (F(0)=0); `wEq_of_graphEq` (graph eq. + α_τ = λ̃α+β ⇒ w_τ = Lw+Φ_F+N(w)+M) |
| GraphOpStatement.lean | `graphGeom_statement`, `kssNu_reparam_statement`, `NormalGraphChartAt` (the WP-15 hypothesis), `graphEquation_statement`, **`wEquation_statement`** |
| GraphOpAssemble.lean | `graphEquation_of` (geometry + reparam + WP-14 `rescaledFrame` ⇒ graph eq.), `wEquation_of` |
| GraphOpKssStages.lean | Generated (`tools/gen_geom.py`, `write_stages.py`): `kap0`, `k1fun`, `kap1s`, `k2fun` and the two `HasDerivAt` stages |
| GraphOpFrenet.lean | S1 Frenet/profile ODE from the `Shrinker` fields: T′ = kν, ν′ = −kT, k′ = m, m′ = p/4, p′ = −kq, q′ = 1+kp; jets of a C⁴ function; al′, (J⁻¹)′ |
| GraphOpKss.lean | **`graphGeom`**: for g = S1 + uν, |g′| = J, ν_g = (al ν − u′T)/J, κ_ss[g] = −(al/J)·F_curv(u) |
| GraphOpReparam.lean | **`kssNu_reparam`**: κ_ss·ν is invariant under a local C⁴ reparametrisation with φ′ ≠ 0 (either sign) |
| GraphOpMain.lean | **`graphEquation`**, **`wEquation`**; `#guard_msgs` axioms [propext, Classical.choice, Quot.sound] for these and for `graphGeom`, `kssNu_reparam`, `NAt_eq`, `Fgr_zero`, `d300_eq` |

Checks:
- Every file: lint `heavy=[]` (≤ 2,886 MB); `lq.sh … 4000` rc=0 in a final ordered pass (`logs/final_pass_summary.txt`, which records sha256, lint and rc per file).
- Grep: no sorry/axiom/native_decide/implemented_by/maxHeartbeats 0. `set_option maxHeartbeats 1000000 in` is used on the generated `k2fun` def and `stage1`.

## Faithfulness map (text → Lean)
| Text (`ei_lemma_v4c_v44.tex:64`, `EI_SPEC.md` §2.1–2.2) | Lean |
|---|---|
| u_τ = F(u) − a(p+u−u′q/al_g) + b(sin θ + u′cos θ/al_g), al_g = 1−ku | `graphRHS S a b u x` = `FAt` + `Gmod`; `alG`; `graphEquation_statement` |
| F = (J/al)(−κ_ss) + ¼(p+u−u′q/al) (graph_eq.py), polynomial in u″,u‴,u⁗ with 7 monomials (graph_struct.pkl) | `Fgr = Fcurv + Fquar`; `Fcurv` is the pickle polynomial. `graphGeom` **proves** it equals (J/al)(−κ_ss) of the actual graph curve |
| L = −∂⁴ − k²∂² − (5km+q/4)∂ + c₀, c₀ = ¼−3m²−kp | `Lop`, `l1`, `c0`, `LAt` |
| Φ_F = F(u₀) − λ̃(αψ̂₃ + 2α²ĥ₂) | `PhiF` (`SlowData.lamt`, `u0` of WP-8) |
| N(w) = F(u₀+w) − F(u₀) − Lw = c w⁗ + N_low, c = 1−J⁻⁴ | `Nop`/`NAt`, `cq`/`cAt`; `NAt_eq` |
| N_low = d₀₁₀w‴+d₁₀₀w″+d₂₀₀w″²+d₁₁₀w″w‴+d₃₀₀w″³+d₀₀₀, d_tj0(x;U₀,U₁,a₂,a₃,a₄) | `Nlow`, `d010…d300` (functions of U₀, U₁, a₂, a₃); `d000` = G(U₀,U₁) − G(u₀,a₁) − c₀w + (5km+q/4)w′ as in the text |
| d₁₁₀ = 10J⁻⁶U₁, d₃₀₀ = 3J⁻⁶(1−6J⁻²U₁²) | `d110_eq`, `d300_eq` |
| M = −βψ̂₃ − 2αβĥ₂ − aψ₁ − bψ₂ + aA₁(u) + bB₁(u), ψ₁ = p, ψ₂ = −sin θ | `MAt`; ψ₂ is WP-8's `psi2 = ⟨1,ν⟩` (= −sin θ, `inner_one_nu`) |
| w = u − αψ̂₃ − α²ĥ₂, α_τ = λ̃α + β | WP-8 `wOf`; hypothesis `HasDerivAt α (lamt α + β)` |
| The flow and frame | WP-14 `frameCurve`, frame ODE hypotheses, `IsCDF` |

## Verifier cross-check (`tools/check_d.py`, `logs/check_d.log`)
- The hand d-formulas equal, monomial by monomial, the verifier's expansion `Pw = Poly(Fpert − Lw − Fpert|w=0)`. This is the same construction as `pb_nlin.py:13–19`, which `v4cert/c2_t3d.py:38` reuses.
- The text's closed forms for c, d₁₁₀ and d₃₀₀ and F(0) = 0 also check out.
- `graph_struct.pkl` is identical in `step3nl/` and `step3nl_v4c/` (sha256 646b4444…).
- **Positive finding:** the Lean proof `graphGeom` independently confirms that the pickle polynomial equals (J/al)(−κ_ss) of the normal graph. This is the verifier's foundational symbolic object.

## Discrepancy found (convention only, no numerical effect)
- **Sign of b.** WP-14's frame ODE (`U1_regularity_v44.tex:139`: ξ′ = −λb, velocity … + b e₁) and the graph equation of `EI_SPEC.md` §2.1 (+b(sin θ + u′cos θ/al_g)) use opposite signs.
  - With T = e^{iθ}, ⟨e₁, ν⟩ = −sin θ.
  - So b_graph = −b_frame, and `graphEquation`/`wEquation` state this explicitly: `graphRHS S (a τ) (-b τ)`, `MAt … (a τ) (-b τ)`.
  - EI_SPEC already notes that only |a|, |b|, |β| are used.
  - Suggested text fix: one sentence in `U1_regularity` or `EI_SPEC` §2.1 fixing the sign.
- No discrepancy found between the text formulas and the verifier code for L, c₀, c, the d's, Φ_F or M.

## Dependency on WP-15 (not duplicated)
`NormalGraphChartAt S Γ u ϑ τ x` asks for an open O ∋ x on which:
- u(τ,·) and ϑ(τ,·) are C⁴, and ∂ₓϑ(τ,x) ≠ 0;
- Γ(τ, ϑ(τ,y)) = Ψ(y, u(τ,y));
- the identity u_τ(τ,x) = (J/al)·⟨Γ_τ(τ,ϑ(τ,x)), N_graph(x)⟩ holds.

WP-15's statement should conclude this predicate, or something that implies it. The lemma κ_ss·ν invariance needed to match WP-14's slice geometry with the graph geometry is proved here (`kssNu_reparam`).

`rp_deriv` and `rp_deriv2` copy WP-6's sign-free `deriv_reparam`/`deriv2_reparam` (`Gauge/Reparam.lean`, credited in the file), so that this package does not import a package still in progress.

## Not in Lean (outside WP-16 or not needed)
- That Lw is the linearisation of F at 0 (`graph_eq.py` check (ii)). It is not needed, because N is *defined* as F(u₀+w) − F(u₀) − Lw (as in EI_SPEC), so the w-equation is exact either way.
- The verifier's bounds on the d's (|d₀₀₀| ≤ A₀|w| + A₁|w′| etc.) and the v-equation T₁…T₁₂: these belong to WP-21.
