# step3nl_v4c_outer2_addendum: report (tag v4c_outer2_add, 28 Nov 2026)

Route ROUTE_OUT2 §2 (option 1, approved by Micah). Certified python-flint arb, prec 200, outward, on the chain's own outer cells (N = 1200,
`outer_L2.Cells`/`tenc`) and tables (`tables_exact.pkl`, `at_eval`). Read-only on the chain; nothing outside this directory written.
Labels: [cert] arb outward; [sym] sympy exact. Not pinned in any manifest yet (pin at the next manifest stage).
Nothing here says (D1), Lemma S(A) or step 3 is closed.

## Finding addressed
- `fix13_v37chain/t2_A/rigor/outer_L2.py:100` (`level_classes`): `c0 = A(v*mult*co)` drops the Leibniz factor of eps = e^{-4s}
  (`ramp_rep.py:132`: `c0 = A(v*mult*4**p*co)`); identity [sym] `writeup/lean_wp/R_OUT2/tools/leib_check.py` (residual 0 with (−4)^p).
  Affects level 2 only (routes T4, P(i) top pair, P(i) (2,3)); classes (0,2), (1,2), (2,2), (2,3), (2,2,2) grow; (2,4), (2,2,3) unchanged.
- `outer_L2.py:210`: T5 evaluated as sup[θ*²/(4δ'a_oΘ)] + sup[|θ*''|/2] (sum of sups); the text's Lemma T and the script's docstring (l.16)
  state sup[θ*²/(4δ'a_oΘ) + |θ*''|/2]. This stage uses the stated (combined) form, evaluated cell by cell.

## Result [cert]
Parameters (exact rationals; all free in Lemma T / R5'): μ₀₂ = 131/20, μ₁₂ = 463/100, δ₍₂,₄₎ = 423/10000, chain μ = 131/1000, δ_T5 = 93/10⁷.
Reserve used 0.24952314767 ≤ δ_o = 1/4 (asserted): T3 0.0423, chain 0.197223148, outer foot 0.01.

| | new bound [cert] | pinned outer_L2.json | ratio | SAlit (SA/Consts.lean) | ratio | ≤ pinned | ≤ SAlit |
|---|---|---|---|---|---|---|---|
| κ₂₀ | 6.22682341195e-9 | 6.23115864852e-9 | 0.999304265 | 6.23115865475e-9 | 0.999304264 | yes | yes |
| κ₂₁ | 3.91118867114e-8 | 3.91448135104e-8 | 0.999158846 | 3.91448135496e-8 | 0.999158845 | yes | yes |
| κ₂₂ | 1.22137610129e-5 | 1.24150809396e-5 | 0.983784244 | 1.24150809521e-5 | 0.983784243 | yes | yes |

(ratios are upper ends.) Parts of κ₂₂ [cert, upper]: fixed (T2 (2,2), T6/T7 sup|θ'| parts, interp. remainder, outer foot) 1.60920e-6,
mixed halves of (0,2),(1,2) 1.96965e-9, T3 (2,4) 7.06765e-7, (2,3) chain 9.89583e-6 (81.0% of κ₂₂; chainA 323767.787, T5 combined 1.55982e-10).
Class sups with 4^p [cert]: (0,2) 1.9013201e-9, (1,2) 1.6894983e-8, (2,2) 1.4553567e-7, (2,3) K 22730.346, (2,2,2) K 113666.49,
(2,4) 7.6534129e-8, (2,2,3) K' a1 19482.090, b0 26787.874.

- Regression [cert]: the as-coded enumeration with the chain's parameters reproduces the pinned outer_L2.json level-2 κ exactly (|rel| = 0).
- Information [cert]: with T5 as the sum of sups (same parameters) κ₂₂ would be ×1.00219 of pinned — the combined sup is needed.
- Cross-check: identical (|rel| 0) to the review run `R_OUT2/out/out2_rec_N1200.json`.
- Point term at ln 350 unaffected (D1_L2 LOG_D3, sympy: ≤ 0).

## Records
- `tools/outer2_addendum.py` (sha256 dc872a5d390ff734063f59afea179fff1e1a049aeb8927986f6b2c827ab793d4)
- `out/outer2_addendum.json` (sha256 e7f369c2614eed7b5c5f9fe22c4eb978ca820535ea887994e65659c162fcc299): args block (argv, env, flint, prec,
  22 input sha256; 4 pinned in manifest_v38 asserted equal: outer_L2.json, weights_t2.json, arlib.py, v36cfg.py; 18 unpinned incl.
  outer_L2.py, ramp_rep.py, tables_exact.pkl, weights_exact.py, SA/Consts.lean — listed in the json).
- Double run (logs/run2.log, logs/run3.log, default output path): JSON byte-identical (no timing in the JSON), logs identical apart from maxrss/time.
  91 MB, 6 s per run.
Run: `cd /home/claude/s1spec/step3nl_v4c_outer2_addendum && (ulimit -v 800000; PYTHONHASHSEED=0 PYTHONDONTWRITEBYTECODE=1 nice -n 19 python3 -B tools/outer2_addendum.py)`

## Limits
- Shares the chain's tables, `at_eval`, `Cells`/`tenc` (independent only in the class enumeration with 4^p, the parameter choice and the T5 form).
  T3, T6, T7 tools and envelope divisibility read, not re-derived (as ROUTE_OUT2).
- Unpinned until the next manifest stage; `outer_L2.py` itself is not rerun or edited (its level-2 class weights stay wrong as coded; this
  addendum certifies the pinned κ₂ₖ by a different computation). Erratum: ERRATUM_LINE.md; text: STEP5_TEXT_FIX.md.
