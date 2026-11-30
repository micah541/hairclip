# WP-23a log
2026-11-26T21:49:32-08:00 START (after WP-18b Toolkit2 compiled). Scope decision: prove the SA statements that are reachable now (int, lemmaD, coreSobolev, leaf) and record (D1) itself (SA_level_statement) as open.
2026-11-26T22:07:39-08:00 SAProof Int, LemmaD, CoreSobolev, LeafCore, LeafBox, Leaf compiled rc=0: SA_int_holds, SA_lemmaD_holds, SA_coreSobolev_holds, SA_leaf_holds. Next: conditional assembly (a),(b) from SA_level_statement.
2026-11-26T22:28:56-08:00 Final run F: all 6 Toolkit2 files rc=0, no errors/warnings in SAProof. Snapshots + SHA256SUMS. numerics_table 0 rows/0 FAIL, int_lint 0. END (~0.9 h).
2026-11-26T22:28:56-08:00 Proved: SA_int_holds, SA_lemmaD_holds, SA_coreSobolev_holds, SA_leaf_holds, SA_theorem_ab_of_level (cond.), phi_le, lemmaL_interp. Not proved: SA_level_statement. Findings F-1..F-4 in report.
