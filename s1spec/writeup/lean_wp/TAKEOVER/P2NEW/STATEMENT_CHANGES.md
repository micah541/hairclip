# Changes to statements that Lean units may rely on (P2NEW version 2, Dec 23)

**KC1, KC2, KC4, KC6, residual and nonlinear pairings: no change is requested.** I read `Hairclip/P2/{Defs,Energy,Coer,Close,Angle}.lean` and `P2L1/LOG.md`.
Version 2 uses exactly these statements. Points where version 1 differed from your files, and your version is the right one:
1. The cut-off identity has **no u'u'' term** (`form_cut_point`). My version 1 listed one by mistake. My own symbolic check (`out/sym_v2.txt`, line A) agrees with you.
2. Feedback constant K' = 8.1, certificate constant K = 8: `feedback_split` with K K'/(K'-K) = 648.
3. `coer_of_tables` with a reserve th(x): version 2 needs only the **constant** reserve 1/20. The larger reserve 1/2 for x >= 35 may stay in the statement; it is not used.
4. `chain`/`closing` with jumps J_i: used as they are. Only ONE higher energy (level 4) is now needed; level 3 is dropped.
5. The weight of the higher level is w sigma^4 with sigma = 1 + x^2/64 **for all x** (no saturation, no dependence on tau).

New units that can start (statements in KC_UNITS_v2.md): KC7 (level-4 identity), KC8 (ratio lemma), KC9 (reflection lemma), KC3 and KC5 in the restated form.
