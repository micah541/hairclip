# WP-13b report: numerics_table.py

Tool: `/home/claude/s1spec/writeup/lean_plan/tools/numerics_table.py` (+ `test_numerics_table.py`, 16 tests pass; `--selftest`).
Run: `nice -n 19 python3 -B numerics_table.py [--markdown OUT.md] [--migrate OUT.txt] [--strict] [--require-pin]`.
Exit 1 on any FAIL / UNREADABLE (--strict: also on legacy tags; --require-pin: also if a certificate sha256 is not in
FINAL_manifest_v38/v33/v32 or constants_v4.json). Exact Fraction arithmetic; arb intervals `[m +/- r]` use the safe-side
endpoint (hi for dir=up, lo for dir=down); constants_v4 entries and arb `bound` give a second direction check.

## New tag format
`@cert file=<path> key=<json path | re:<regex> | -re:<regex>> raw=<n|(n,n,n)> lit=<n|(n,n,n)> dir=<up|down> kind=<a|b|c|d>`
(key with spaces in double quotes; `{c,c_a,c_b}` as last component = tuple; `-re:` negates the captured number;
raw must lie in the certificate interval, lit must occur literally in the declaration that follows the docstring;
a docstring may carry several `@cert` lines, one per factor, for composite bounds). dir=down is also used for
"Lean bound must stay below the certified limit" (Ybar).

## Current run (see table_output.txt)
36 tags / 45 cert rows (two `@cert <file ...>` format descriptions in Numerics.lean:12 and K6/NumericsK6.lean:7 are skipped
as prose). 29 OK, 0 FAIL, 16 UNREADABLE, all 36 tags legacy (none yet in the new format). 0 certificate files unpinned.
Exit status 1 (UNREADABLE rows). No LemmaO/Numbers*, H6/Numbers etc. tags exist (those files carry no @cert).

Findings beyond format:
* 11 tags (K6/NumericsK6.lean:53-77) cite `writeup/lemmaU/...` which does not exist under /home/claude; the files are under
  `s1spec/writeup/...` (tool falls back and flags it).
* Verifier-copy clauses cite the bare name `constants_v4.json`; it exists in both step3nl_v4 and step3nl_v4c (v4c is the
  pinned one for AF/BF/TQ; PSI1/PSI2 raw values live in the v4 file). Suggestions give full paths.
* MU1: the primary key (min over regions) is not a readable key; use constants.MU1 as primary.
* NLambdaOneUpper (Numerics.lean:40): certificate is ln(lam1); needs a kind=a exp step, not expressible (no transform).
* The S1 tags (turning, X0, k(0), D) cited `prof_tight.txt`/README prose; migrations point to the last-box hull row of
  prof_tight.txt (|theta| >= 3.43211176, ok vs 3.4321), tip_cond.txt (tau_tip), README intervals. Reviewer must confirm
  that `turning` = hull of theta at the last box is the intended quantity (as in the old tag).

Files: table_output.txt (full table), migration_auto.txt (auto replacements, each re-checked), migration_manual.txt
(hand-written replacements for the 16 unreadable rows, each verified with the tool), field_cert_table.md (Markdown field <-> certificate table).
