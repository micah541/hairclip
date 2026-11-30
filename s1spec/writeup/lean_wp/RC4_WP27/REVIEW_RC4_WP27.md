# RC4 review of WP-27: (P3′) interior regularity in Lean

Date: 27 Nov 2026 (reviewer ≠ writer; PLAN_CORE_v2 §4, AT-core §1). Read-only review; **nothing was compiled**.
Reviewed: `agents/lean/CWFlow/CWFlow/Hairclip/P3/` (19 files, 3,324 lines, uncommitted, HEAD 40142fe per the record),
record `lean_wp/WP27/` (report, FIDELITY.md, logs, snap), source `author_items/author_items.tex` l.44–113
(Prop. `P`, Cor. `Pcor`), consumers in `lemmaU/bulk/fix27_texts_v44/`.

## Verdict: **OK WITH FIXES** (none blocking)

`P3_statement`, `P3_uniform_statement`, `P3_corA_statement` are faithful to Proposition 1 / Corollary 2 (A) and
not vacuous. What I checked myself vs. what I take from the record is separated below.

## 1. What was checked

| Item | Result | How |
|---|---|---|
| Hashes of the 19 Lean files = `snap/SHA256SUMS` | 19/19 equal | `sha256sum`, this review |
| Forbidden constructs (`sorry`, `axiom`, `native_decide`, `implemented_by`, `maxHeartbeats`, `unsafe`, `opaque`) | none; the only `set_option` is `pp.parens` on the four `#print`s (`P3Statement.lean:103–113`) | grep |
| `int_lint.py` | 0 hits / 19 files | rerun |
| Imports | `Prelude`, `LemmaO/{Partials,CutoffEnergy,Smoothstep,OneD}`, `K6/IBP` and P3 files only | grep |
| Guards | 10 `#guard_msgs` axiom guards: `Main.lean:181–186` (3 theorems), `All.lean:13–22` (same 3 + `pdt_Phi`, `good_all`), `Close.lean:107`, `Gronwall.lean:128`; all `[propext, Classical.choice, Quot.sound]`; `All.lean:25–27` re-types the three theorems at the statement `def`s | read |
| Compile logs | `logs/final_*.log`: 19 files rc=0, 0 errors; warnings are linter only (unused variables/simp args, 3 deprecations, one "tactic never executed") | read; **not re-run** |
| Log/source consistency | last source mtime 23:06 (`All.lean`), final rebuild 23:07–23:13, snapshot 23:14 | timestamps only (see F-4) |
| `#print` of the statements, fully parenthesised | present, `logs/final_P3Statement.log`; agrees with the source text of `P3Statement.lean` | read |
| Statement ↔ note | §2 | read both |
| Consumers | §3 | read v44 texts |
| Vacuity / junk values | §4 | by hand |
| T-1..T-5 | §5 | by hand |

Not checked: the proofs (kernel's job; I rely on the logs), the import-closure size claim (2894 MB), a full
`lake build`.

## 2. Statement fidelity (FIDELITY.md re-read against the tex)

All rows of the "Statement" table of FIDELITY.md are correct. In particular:

- (G): `P3Hyp.eqn` (`P3Statement.lean:62–64`) is `h_t = −∂_x(v⁻¹∂_xκ)`, the first form of tex l.49–51; the
  second form `−vφ_2` is derived (`Step7Poly.lean:135`, `P3Hyp.dth_poly`).
- (i)–(iii) are `slope/curv/energy` (`:66–70`), for all `t ∈ [t0,T)`, measure `dx`, as tex l.54–55.
- "every compact `J ⊂ (a,b)`" ↔ `a < c ≤ d < b` (`:76`): equivalent for the four conclusions (all monotone in `J`).
- Conclusions 1–3 (`:77–80`) = tex l.56; conclusion 4 (`:81`) = "converges in `C^∞(J)`" read as uniform
  convergence of every `∂_x^j h` (see F-1).
- Cor 2 (A): constant `2K₃² + (9/4)XK₂⁴` (`:101`) = tex l.100 (re-derived: `(a−b)² ≤ 2a²+2b²`,
  `9·(1/16)·2 = 9/8` per unit length, times `2X`). `Main.lean:138–139` matches.
- Step 1 recurrence: `Qs` (`Evolution.lean:36–38`) is exactly `Q_0 = −κ²φ_2`, `Q_{j+1} = ∂_sQ_j − κφ_2φ_{j+1}`;
  `ζ = −h_xφ_2` (`Evolution.lean:121`); `pdt_Phi` (`:208–210`) is (ev) for every `j`.

## 3. Where step 3 uses (P3′), and the T-4 question

- The item is stated at `continuation_v44.tex:83` ("literature; reference to be supplied") and used **once**, at
  `continuation_v44.tex:112` ("Smoothness of the far curve up to T"), feeding (W5) (`:121`, last clause) and Main
  Theorem (v) (`main_v3_v44.tex:133`). It is not used in the bootstrap, the continuation argument or `T < ∞`.
  `bootstrap_v44.tex` does not use it. `lemmaU_v44.tex:462, 531, 543` cite the *old* "(P3)" for continuity in `τ`
  of bootstrap quantities; that is U-1, not this proposition (already noted in `author_items.tex` l.39).
- The use at `:112` needs only finiteness of each bound and the convergence, chart by chart, each chart with its own
  `t0` (`author_items.tex` l.101: "of which only finiteness is used"). **No consumer needs the `T − t0`-only
  dependence, nor the dependence clause at all.** T-4's narrowing is harmless.
- The narrowing is also only in the statement: the proof of `P3_uniform_holds` (`Main.lean:63–69`) takes its
  constant from `phi_bound0 (T := T − t₀)` (`Step7.lean:21`), which depends on `T − t0` only. Stating the clause as
  `∀ … τ h₀ c d m, ∃ C, ∀ t0 h, P3Hyp a b t0 (t0+τ) … → …` would be the text's form with the same proof (optional).

## 4. Vacuity and junk values

- `P3Hyp` is satisfiable: `h ≡ 0` (any `a<b`, `t0<T`, `Σ,K,E ≥ 0`); non-trivially, a circular arc
  `h = √(1−x²)` on `[−½,½]` (stationary, `κ_s = 0`). `Cls` (`InductionA.lean:24`) likewise.
- Inverses: only `(gv^3)⁻¹` and `gv⁻¹` (`P3Statement.lean:46, 51, 63, 96`), with `gv = √(1+h_x²) ≥ 1`
  unconditionally (`Step7Poly.lean:32`, `one_le_gv`). No division by a quantity that can vanish; no `1/4`-type
  integer division (`int_lint` 0).
- `derivWithin`/`iteratedDerivWithin` on `Icc a b` (`a<b`) and `Ico t0 T` (`t0<T`): unique-differentiability sets;
  the junk value 0 of a non-differentiable function cannot occur under `P3Hyp.smooth` (all of `h_x, v, κ, φ_j` are
  smooth on the closed rectangle, `Fields.lean` `sm_*`).
- Interval integrals: integrands are continuous under `smooth`, so no junk 0 from non-integrability. In
  `P3_corA_statement` the hypothesis `∫ h_xxx² ≤ K₃²` (`:99`) is the text's `‖h_xxx‖ ≤ K₃` for `K₃ ≥ 0` and weaker
  for `K₃ < 0` (Lean theorem stronger). No sign hypotheses on `Σ, K, E, K₂` are needed (they follow, or the
  hypothesis is unsatisfiable).
- Conclusion 4: the filter `𝓝[<] T` is non-trivial, and `dxk` is evaluated only at `t < T` near `T`, inside `[t0,T)`.

## 5. Text findings of the report

| | Verdict | Check |
|---|---|---|
| T-1 (`Q_1` has no `φ_1³`) | **correct** | `∂_s(−κ²φ_2) − κφ_2φ_1 = −3κφ_1φ_2 − κ²φ_3`; same from `Qs 1` (`Evolution.lean:36–38`). Tex l.82 lists a term with coefficient 0; harmless |
| T-2 (`∂_t∂_x^j h = ∂_x^j h_t` implicit in Step 7) | **correct** | tex l.108; Lean `Step7Conv.lean:82` `pdt_pdx_iter` |
| T-3 (`< ¼` vs `≤ ¼`) | **correct** | tex l.99 has `|h_x| < ¼`; only `≤` used (`Main.lean:128–129`) |
| T-4 (`T − t0` vs fixed `t0, T`) | **correct**, and harmless (§3) | |
| T-5 (`η ∈ C²`, zero at the ends, suffices) | **correct** | `χ = η⁴/v`: `χ, χ_s` carry `η³`, so both boundary terms vanish; Step 5's `g = η²φ_2` vanishes at the ends (tex l.65) |

## 6. Findings

**F-1 (should-fix, small; Lean or one text sentence).** `P3Statement.lean:81`: conclusion 4 gives, for each `j`
separately, some limit `g_j` of `∂_x^j h(t,·)`. It does not say `g_j = g_0^{(j)}`, i.e. that the limit curve is
smooth. The consumer does use that (`continuation_v44.tex:112`: "`γ(T)∖{p_*}` is smooth"; `main_v3_v44.tex:133`).
It follows by the standard theorem on uniform limits of derivatives (Mathlib `hasDerivAt_of_tendstoUniformlyOn`),
so this is a missing corollary (`g_0 ∈ C^∞` on `(c,d)` with derivatives `g_j`), not a gap in the proposition; the
tex's "converges in `C^∞(J)`" is literally what Lean states. Add the corollary when the consumer is formalised
(WP-28), or keep that step [hand] and say so.

**F-2 (should-fix; interface, needed before any Lean consumer).** `P3Statement.lean:92–101` vs
`LemmaO/Defs.lean:112–134`. Cor 2 (A) is fed by a Lemma O member, whose Lean form is `GraphCDF X t₁ h` + `HypA`:
equation `dt = −∂_x Gop` with `Gop = a(h_x)h_xxx + b(h_x)h_xx²` (`Defs.lean:120–127`), time `derivWithin` on the
closed `Icc 0 t₁`. `P3_corA_statement` wants (G) in the `v⁻¹∂_xκ` form, `dth` within `Ico t0 T`. The two agree
(`Gop = κ_s`, which is `Main.Phi1_formula`, `Main.lean:74`), but no lemma states
"`GraphCDF` + `HypA` on `[0,t']` for every `t' < T` ⟹ `P3Hyp`". The report's "Not covered" says the step-3 link is
not formalised; this bridge is the concrete missing piece and is short (est. 60–120 lines). Until it exists, (W5)
"smooth away from `p_*`" cannot be assembled from Lean objects.

**F-3 (note; scope).** Cor 2 (B) (ray window, tex l.101) is not formalised (stated in the report). At
`continuation_v44.tex:112` the windows `[ρ,1.5ρ]` with `ρ ≤ 168λ₁` are covered only by (B); (A) covers the Lemma O
members. So Lean currently supports the (P3′) step on the Lemma O part of the far curve only. Belongs to WP-28
planning; not a defect of WP-27.

**F-4 (records).** `logs/final_*.log` and `rebuild_summary.txt` carry no source hashes; the tie between the
compiled sources and `snap/` rests on timestamps (consistent: last edit 23:06, rebuild 23:07–23:13, snapshot 23:14).
`tools/rebuild_all.sh` should print `sha256sum` of each file into its log (same finding as RC2 B-2). Also owed
before the package enters `All2.lean`: one `lake build` including `CWFlow.Hairclip.P3.All` (per-file compiles only
so far), and the commit (Micah's go); P3 is imported by no `All*.lean` yet.

**F-5 (note; text round).** `continuation_v44.tex:83` says "all derivatives are bounded on interior subregions".
Prop. 1 and Lean give all `∂_x^j h` (`j ≥ 1`), `∂_x^j h_t`, `∂_s^m κ`; not `h` itself (it converges, `j = 0` of
conclusion 4, hence is bounded near `T` only through that) and no higher time derivatives. The use at `:112` needs
space derivatives only. Reword `:83` to the proposition's list when (P3′) is re-pointed to Prop. 1/Cor. 2; fix the
old "(P3)" citations at `lemmaU_v44.tex:462, 531, 543` in the same round.

**F-6 (cosmetic).** `Main.lean:80` unused simp argument `pow_one`; unused-variable and deprecation warnings in
`EIInt`, `Energy`, `Evolution`, `Glue`, `InductionA`, `Sob`, `Steps`, `StepsAlg`, `StepsPt` (see `final_*.log`);
one "this tactic is never executed". No effect on the statements.

**F-7 (optional).** State the dependence clause in the text's `T − t0` form (§3); proof unchanged.

## 7. AT-core checklist

| AT-core item | Status |
|---|---|
| `int_lint` 0 hits | pass (rerun) |
| `*Statement.lean` ends with parenthesised `#print`, kept in log | pass |
| `Num` fields tagged | n/a (no constants; plan row 27 "fidelity target: none") |
| Fidelity table, re-read by reviewer | pass (§2) |
| No junk values / inverses guarded | pass (§4) |
| Exact expressions carried | pass (`E = 2K₃² + (9/4)XK₂⁴` exact) |
| Hashes = snapshot, guards, no sorry | pass (§1) |
| Full `lake build`, commit | **owed** (F-4) |
