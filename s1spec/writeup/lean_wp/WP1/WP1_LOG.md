# WP-1 log (Lemma O: coefficients, cutoffs, statements) — resumable
Repo: /mnt/c/Users/micahw/agents/lean/CWFlow, new files only under CWFlow/Hairclip/LemmaO/. No commits.
Plan: /home/claude/s1spec/writeup/lean_plan/PLAN.md (WP-1, R1-R6).

## 2026-11-24
- Read PLAN, lemmaO.tex, lemmaO_v2.tex, lemmaO_v3/v32.tex, lemmaO_v32_interval.py, author_items §2.
- Prelude.lean (WP-0) does not exist yet -> importing light Mathlib modules directly (R1 fallback);
  lint of the import set: 4031 modules, 2811 MB, heavy=[].
- Design: Lean constants follow lemmaO_v2.tex (cylinder [-X,X]) with the v3/v3.2 kappa = K3 + min(sqrt(2X) M, K3),
  exactly as lemmaO_v32_interval.py `consts` (the numbers WP-5 checks). v1 (lemmaO.tex) = X = 2 with larger kappa.
- Files: Defs.lean (all defs, no proofs) -> OStatement.lean (statements) -> Coef.lean, Smoothstep.lean, OneD.lean (proofs).
- Prelude.lean appeared (WP-0) -> all my files import CWFlow.Hairclip.Prelude only (2874 MB, heavy=[]).
- Defs.lean compiled rc=0 (fixes: `ω` is a token -> `wd`; Real.sign absent -> if-then-else; C3 explicit Params arg).
- OStatement.lean compiled rc=0: OHyp, E1_statement, E3_statement, mean_statement, lemmaO_statement.
  => WP-2/3/5 can start from these files.
- Next: Coef.lean (coefficient lemma), Smoothstep.lean (S, cutoffs), OneD.lean ((S),(L4),(Y),(S')).
- Coef.lean compiled rc=0, no warnings; #guard_msgs axiom checks for coef_lemma, hasDerivWithinAt_G, hasDerivWithinAt_Gx pass.
  (technique: coefficients rewritten in u = (1+p^2)^-1 powers, `congr_deriv` instead of `convert`.)
- Next: Smoothstep.lean.
- Smoothstep.lean compiled rc=0 (S, S', S'' everywhere, C^2, bounds S1, S2, int S'^2 = 10/7, cutoffs and nesting).
- OneD.lean compiled rc=0, 20 s (after replacing slow nlinarith): Cauchy-Schwarz, (S), (L4), (Y) generic, (S'), l2_mul_le.
  Pitfall noted: `∫ x in a..b, f x + ∫ ...` parses with the second integral inside the first integrand; parenthesise.
- Next: CutoffL2.lean (||zeta_p'||^2 = 2 S11 / w, used by the mean lemma), axiom guards, records.
- CutoffL2.lean compiled rc=0. WP1Check.lean (36 #guard_msgs axiom checks) compiled rc=0.
- tools/defs_crosscheck.py: Lean defs vs lemmaO_v32_interval.consts agree (rel 0) for cone and far cases [est].
- Final compile of all 7 files in sequence: rc=0 (logs/compile_*.log with sha256); snapshot/ + SHA256SUMS; WP1_REPORT.md written.
- DONE. Nothing committed.
