# HJWN log (HJWCert split: HJWCertN -> HJWCert)

Task: SCOPE_CERTA §1. New Lean files only under lean/CWFlow/Hairclip/HJWN/. No python stage run.

- Read SCOPE_CERTA §1, HJW_L_REPORT, R_A F-2, HJW/Defs.lean, bb.py (find_qstar/qcut/bound_cell), hjw_stage.py, tail_cert.py.
- Certified numbers available: hjw_export.json optionU.qstar = 256.0, tail.qstar = 256.0 (B&B radial cut,
  normalised radius q with rad2 = s^2 q^2, rad2 = eps D4^2 + mu epsI V4^2). Use Q2 := qstar^2 * hi (rational; no sqrt).
- Design: radial lemma at granularity nu = lambda^(1/4) (D4,V4 ~ nu^4; W3,V3 ~ nu^2; S2r, supv2, R.rs _ 2, w2tip ~ nu);
  target nu^8. Generic degree-combinator predicates (RL lower / XU upper) + recursive tactic, to avoid ~2k lines of
  hand term-by-term proofs.

## 2026-12-17 (session 2)
- Deg.lean (XU/RL combinators, `xu`/`rl` tactics, smoke tests): rc=0 (25 s).
- Defs.lean (rad2, radSmul, hH, HJWCellQ, Q2 = q*^2 hi, HJWBoxBound, HJWRadialTest, HJWCertN; qU/qT @cert
  hjw_export.json optionU.qstar / tail.qstar = 256, dir=exact): rc=0.
- XScale.lean (totS_H_xsmul, hPart_xsmul at fixed alpha): compiling.
- XScale.lean: rc=0 (45 s). hPart_xsmul axioms clean (guard).
- numerics_table.py --lean-dir lean/CWFlow/Hairclip/HJWN: 2 rows, 2 OK, 0 FAIL, pinned.
- Radial.lean (radLow, RadRel, radRel_sups, cubE0_rad, I0/I2/R0p/R2p_rad, totS_H_rad, hH_rad) and
  Assemble.lean (hPart_shell, hPart_pos, hPart_zero, hjwCellBound_of, hjwCert_of_N) written; compiling
  (shared lock busy, waiting).
- Radial.lean: first try timed out (default-transparency unification in rl/assumption over ~300 sign hyps);
  fixed with `with_reducible` in rl'/nnc and by splitting I2/R0p into atom lemmas (ABs..C0W_rad). rc=0 (60 s).
- Assemble.lean: rc=0 (40 s) after LT ambiguity fix. hjwCert_of_N, hjwCellBound_of guards clean.
- All.lean: rc=0, 3 axiom guards clean. Forbidden-token scan clean. No tracked file touched.
