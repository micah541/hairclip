# W1A report — TipRay chart block A1–A3 (Wave 1A), 2026-12-08

Repo `C:\Users\micahw\hairclip` (HEAD fa9efc4 + untracked work), Lean `lean/CWFlow/Hairclip/TipRay/`. New files only;
no existing file edited; no commit. A0 (Python gate) was already done in `GATES/` — not redone. A4 is wave 2 per
DESIGN1 §6 → no A4 Lean; generator text prepared (below).

## Files (all compiled with `lq_hc.sh`, 1 thread, autoImplicit=false, rc=0, no messages)
| file | lines | sha256 | compile |
|---|---|---|---|
| `TipRay/Transport.lean` (A3) | 317 | 749b939a12b553e3c5c147c49194741dcff454e0912f0aebb4c29667ab400792 | try 2 rc=0, 30 s |
| `TipRay/Gen.lean` (A1) | 236 | ca0df6c7151c0a585ac1f236d52f7a161cc93ffd69031d7e9d8e66c42056f5da | try 1 rc=0, 25 s |
| `TipRay/Crude.lean` (A2) | 150 | 2837be5a2d537943a6ab2dee3221d323b90a78784e73ace3a3edc356446fdc10 | try 1 rc=0, 35 s |

Imports: Transport = `Defs2Far` + Mathlib (IFT 1D, log deriv); Gen = `Glue.TipRayCompare` + `U1P.U1DBridge`; Crude = Gen.
All light. 0 sorry/admit/axiom/native_decide/implemented_by/maxHeartbeats. `#guard_msgs in #print axioms` =
`[propext, Classical.choice, Quot.sound]` on: sDer_comp_eq, Ttop_iter_four, Top_iter_four, ratio_eq_eps,
tip_ray_first_gen, tip_ray_first_ramp, trc_level1_core, Uprof_lip_b1c, be0_of_s0. Full `#check` output:
`print_statements.log`.

## Statements (namespace `CWFlow.Hairclip.TipRay`)
**A3 Transport** (generic):
- `def Top Y g := fun σ => Y σ / deriv Y σ * deriv g σ`; `Ttop r g := r·g′`; `ratio Y := Y/Y′`; `eps Y := Y/(σY′) − 1`;
  `Top_eq_Ttop : Top Y = Ttop (ratio Y)` (rfl); `ratio_eq_eps : σ ≠ 0 → Y′ ≠ 0 → ratio Y σ = (1 + eps Y σ)·σ`.
- `sDer_comp_eq (k) (hY : ContDiffAt ℝ ∞ Y σ) (hG : ContDiffAt ℝ ∞ G σ) (hY' : 0 < deriv Y σ) (hY0 : 0 < Y σ)
  (hvG : ∀ᶠ s in 𝓝 σ, v (Y s) = G s) : sDer k v (Real.log (Y σ)) = (Top Y)^[k] G σ` — exactly DESIGN1's statement
  (proof: Mathlib `HasStrictFDerivAt.toOpenPartialHomeomorph` for Λ = log∘Y, induction on an open set; no smoothness of v).
- `Ttop_iter_two` (pointwise), `Ttop_iter_three/four` (on an open N with the jet differentiabilities):
  `(r d)^2 = r²g″ + r r′ g′`, `(r d)^3 = r³g‴ + 3r²r′g″ + (r²r″ + r r′²)g′`,
  `(r d)^4 = r⁴g⁗ + 6r³r′g‴ + (4r³r″ + 7r²r′²)g″ + (r³r‴ + 4r²r′r″ + r r′³)g′`; `Top_iter_two/three/four` the same with
  r = ratio Y. Helpers: `contDiffOn_Top`, `contDiffOn_Top_iter`, `contDiffOn_ratio`, `differentiableAt_iterate_deriv`,
  `exists_nbhd_comp`, `Ttop_congr`.

**A1 Gen**:
- `slopeOf_restrict` — as designed.
- `tip_ray_first_gen` — exactly DESIGN1's statement (Y ∈ [31,58], |Y − (x − yShift)| ≤ 1.1e-3, level-1 identity with
  `slopeOf Ymax h`).
- `tip_ray_first_ramp (S) (hN : Num.TipS S) (hR : ArmRampS S) (hc) (hch : IsCharts … Ymax …) (hY : 700 ≤ Ymax)
  (hk : |k u| ≤ 1/2 on [−60,60]) (hd : |u′| ≤ 1) : ∀ x ∈ Icc 15 60, 14 < rayY(Ψ(x,u x)) → rayY(Ψ) ∈ Icc yG0 700 ∧ (level-1 identity)`.
  Stronger range than DESIGN1 ([15,60] vs [16,34.25]); DESIGN1's [check] resolved: the IVT step needs no position bound —
  `tipY_monotoneOn` (Y′ = α_g r_Y − u′ r_H ≥ ½·0.99 − 0.1 under ArmRampS + (GS)) forces the link abscissa x₀ ≤ x.
  Takes (GS) bounds hk/hd (gives |u| ≤ 61 internally). Helper `tip_to_ray_of_link_le` (IVT half of `tip_to_ray`).

**A2 Crude**: `trc_level1_core`, `Uprof_lip_b1c` (+ `abs_dUprof_le_b1c`), and
`be0_of_s0` — exactly DESIGN1's statement (`|wD1 (B.w Ds τ) x| ≤ r·0.0153 + 1.1e-5` on [34.25, 60]). The design's
hγ/ht are used (curve differentiability via `curve_contDiff`).

## Deviations / notes
1. A3 iterate identities are given in the r-form (`r = Y/Y′`, `d/dσ`), which is the atomised stage form gate A0
   verified for A4 (`GATES_REPORT.md` §A.1). DESIGN1's ε/D form (`T² = (1+ε)²D² + (1+ε)(Dε)D`) is NOT stated
   separately; it is the same polynomial identity under `ratio_eq_eps` (r = (1+ε)σ) if A4 wants it (~100–150 lines).
2. Name `Top` collides with Mathlib's class `_root_.Top` when `TipRay` is opened (`#print Top` shows both);
   overload resolution worked in these files, but A4 writers should write `TipRay.Top` if elaboration is ambiguous.
3. Gen/Crude compiled against `Glue/TipRayCompare.olean` of build b03 (18:50). Wave 0 rebuilds Glue importers; the
   TipRay files will be rebuilt by the next lake build (no statement they use is touched by wave 0, as far as read).
4. No design statement found false or unprovable.

## A4 preparation (wave 2; not compiled, not in the repo)
`tools/gen_a4_atoms.py` (sha 2b324bc4…) → `out/a4_atoms_lean.txt`: Lean-syntax defs over a provisional atom record
`CA` for N-jets (3,5,9,15,24 monomials), Yp-jets (same), r-jets (1,8,43,169) and direct iq-jets (1,5,24,88,274;
gate A0's Faà-di-Bruno iq/P form is smaller and should be preferred). Counts agree with GATES §A.1. A4 owner to
adopt or discard; the `CA` record is only a proposal (DESIGN1's `CJet` uses `Fin 5`).

## Open items
- A4 (Jets + generated stages), A5 ChartNum (+ Fable statement review), A6 Canon — later waves. Use `sDer_comp_eq` +
  `Top_iter_*` + gate A0's atomised objects; ramp chart via `tip_ray_first_ramp`, core via `tip_ray_first_gen`.
- A6 still needs the smooth-representative version of the level-1 identity on the ramp (as `tip_ray_second` does for the
  core) — not in A1–A3.
- Aggregator / lake build / commit: not done (main session, Micah's OK).

---

# A4 section (coordinator request, 2026-12-08 evening)

The chart identity `Topᵏ Fx − Dᵏ b`, k = 0..4, in atomised form: proved and compiled. New files only (TipRay/), no commits.

## Files (lq_hc.sh, rc=0, guards = [propext, Classical.choice, Quot.sound])
| file | lines | sha256 | content |
|---|---|---|---|
| `TipRay/CE.lean` | 77 | f2d3e6e35ad764268e5b15c15de8a206a68b2eb5f6d564786c508472758fabfa | polynomial expressions `CE α` over atoms, `eval`, total derivative `d R` (sum/product rule, unsimplified); `CE.hasDerivAt_eval` (one induction) |
| `TipRay/Jets.lean` | 466 | 92e2b0e14980fc50cde7aa9ad9ec31e7f6aab86883038811ac4722036746afe7 | `ChartSys O`, level-1/2/3 objects, main theorems |
| `TipRay/JetsShrinker.lean` | 92 | c307f02dc146be695432bfeaf98246dde364453d1cb2406edb75a3f020c7881e | `chartSysOf S cs hub hO` (shrinker + smooth tip chart ū, x = σ + cs), `chartSysOf_Fx` |
| `TipRay/JetsSimp.lean` | 110 | 1422b036df8353c663dd9e513efb9973e4acce0eec52172964d96c857a4aa9a6 | generated (`tools/gen_jets_simp.py`): gate-A0 polynomial / Faà di Bruno forms |

## Design (how "never expand" is realised)
- `ChartSys O`: functions `Y, rY, rH, u, k i, b i` of σ with the DESIGN1 §2.1 rules on O (`Y′ = (1−k₀u)rY − b₀rH =: Yp ≠ 0`,
  `rY′ = −k₀rH`, `rH′ = k₀rY`, `u′ = b₀`, `k_i′ = k_{i+1}`, `b_i′ = b_{i+1}`); `Fx = ((1−k₀u)rH + b₀rY)/Yp`.
- Level 1 (base atoms): `NJ i`, `PJ i` = iterated `CE.d` of N and Yp. Level 2 (mid atoms Y, iq = 1/Yp, N_i, P_i;
  rules Y′ = P₀, iq′ = −iq²P₁): `FXJ j = Fx⁽ʲ⁾`, `RJ j = r⁽ʲ⁾` (r = Y·iq = Y/Y′). Level 3: `ECE k = Σ_j c_kj(r-jets) Fx⁽ʲ⁾`
  (A3 `Ttop_iter_*` r-form). Every derivative fact is definitional via `hasDerivAt_eval`; the only `ring` uses are the
  atom-rule checks, the iq derivative, `ECE_eval_*` (readable form) and the JetsSimp stage identities.
- JetsSimp (gate form, for A5/A6 certificate evaluation): `NJ_eval_i`, `PJ_eval_i` = gate `Njet`/`Ypjet` polynomials
  (i ≤ 4); `IQ m` = Faà di Bruno in (iq, P₁..P₄); `FXJ_eval_j = Σ C(j,i) N_i IQ_{j−i}`, `RJ_eval_j = Y IQ_j + Σ C(j,i) P_{i−1} IQ_{j−i}`
  (j ≤ 4). Largest unsimplified tree closed by ring ≈ 3000 nodes (`tools/ce_size.py`); compiles in seconds.

## Main statements (namespace `CWFlow.Hairclip.TipRay.ChartSys`, `C : ChartSys O`, `hO : IsOpen O`, `σ ∈ O`)
- `top_iter_Fx : ∀ k ≤ 4, (Top C.Y)^[k] C.Fx σ = (ECE k).eval (C.menv σ)`.
- `D_iter_b : ∀ k ≤ 4, (Ttop (fun s => s))^[k] (C.b 0) σ = Dat k σ (fun m => C.b m σ)` (Stirling: Dat 4 = σb₁ + 7σ²b₂ + 6σ³b₃ + σ⁴b₄).
- `chart_id (hk : k ≤ 4) : (Top C.Y)^[k] C.Fx σ − (Ttop id)^[k] (C.b 0) σ = (ECE k).eval (C.menv σ) − Dat k σ (C.b · σ)`.
- `top_iter_U (hpos : Y > 0 on O) : ∀ k, (Top C.Y)^[k] (U(α, Y ·)) σ = pExp^k · U(α, Y σ)`.
- `top_iter_eq_E (hk : k ≤ 4) : (Top C.Y)^[k] (fun s => C.Fx s − Uprof α (C.Y s)) σ = (ECE k).eval (C.menv σ) − pExp^k · Uprof α (C.Y σ)`
  (DESIGN1's `top_iter_eq_E`, with the atomised RHS instead of `EA + Σ EB·b_i`).
- `chartSysOf S cs hub hO : ChartSys O` with Y σ = rayY(Ψ(x, ū x)), rY/rH = rayY/rayH(T x), u = ū x, k_i = k⁽ⁱ⁾(x),
  b_i = ū⁽ⁱ⁺¹⁾(x), x = σ + cs, on any O where (1 − kū)rY − ū′rH ≠ 0; `chartSysOf_Fx`: Fx = (α_g rH + ū′rY)/(α_g rY − ū′rH).
Full `#check` output: `print_statements_A4.log`.

## Deviations / not done
1. The EA/EB split (linear in b₂, b₃, b₄ plus b₂² at k = 4) and chiAdd/β of DESIGN1 A4 are NOT stated: they are a
   presentation of the same polynomial for A5's fixed-number premise and depend on A5's field design. With the
   atomised objects + JetsSimp gate forms, A5's certificate can evaluate `ECE k` directly (gate A0 verified the
   identity ECE k ≡ certified χ_k + Dᵏb + …, `GATES_REPORT` §A.3); an EA/EB lemma, if wanted, is one ring identity per k
   on the gate polynomials (k = 4 has ~1500 monomials: expansion — do it only if A5 really needs it).
2. `chart4_of_charts` / `chartIdC_of_charts` (link to the ray chart `slopeOf`, `sDer` of `v`, `ChartIdC`) are A6-type
   glue (need `tip_ray_first_*` + `sDer_comp_eq` + `top_iter_eq_E`); not started, per instruction.
3. A5 statements: not drafted. They need RampBox (raw verifier doubles), `cjetOf` (u := w₀ + αψ̂₃ + α²ĥ₂, b₀ := w₁ + P(x), …)
   and the EA/EB/β presentation — design decisions for the A5 statement review, not natural to draft here.
4. No statement found false.
