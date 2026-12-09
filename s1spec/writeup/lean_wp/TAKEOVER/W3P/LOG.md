# W3P log (Dec 9, 2026)

Tasks: N-1 (REVIEW_W2A §1, finding N-1), SPN (ShellProfNum, REVIEW_W2A §4.4), PF1 (MDataArith exact node).
Python only. Nothing pinned or committed was written; no Lean file edited. Every process: `nice -n 19`, `PYTHONHASHSEED=0`,
RSS watchdog `tools/rsswatch.py` (copy of the chart addendum's; this copy polls every 0.5 s instead of 2 s, changed after
the first N-1 attempt below), no `ulimit -v`.

## Inputs
- Certificate code, PINNED in manifest_v39 and asserted: `fix13_v37chain/n1/n1_chart.py` (c29f4d77…),
  `fix13_v37chain/flux/code/chart4_shell.py` (97e66ce9…); their symbolic segments are exec'd verbatim (no copy).
- Certificate data, PINNED and asserted: `fix13_v37chain/flux/out/chart4_shell.json` (88307694…), `flux2_data.json` (f54a7774…).
- Lean text (repo `/mnt/c/Users/micahw/hairclip`, HEAD 2e66bc2 + untracked TipRay files), read and hashed only:
  `TipRay/{Jets,JetsSimp,Split,ChartNum}.lean`, `Flux3/Window.lean`, `Flux2/ConstsR.lean`, `Glue/HairConsts.lean`.
- All sha256 in the `args` blocks of `out/*.json`.

## Runs
1. `n1_sym.py` attempt 1 (`logs/n1_sym.try.*`): stopped by an exec error (`NMAX` not in the exec'd segment) — fixed by
   asserting `NMAX = 4` in the pinned file and setting it.
2. `n1_sym.py` attempt 2: all checks up to [E] passed; the DIRECT Weierstrass cancel `DBETA22 − Ψ(dbeta22V)` grew past the
   watchdog and was killed (peak polled 803.6 MB at 2 s polling, i.e. ≤ 2 s above the 800 MB line; rc −9).
   Replaced by the staged route (three small identities + exact algebra; see W3P_REPORT §1.5). Watchdog polling tightened to 0.5 s.
3. `pf1_spn.py` (`logs/pf1_spn.*`): all pass, peak 66 MB.
4. Final runs: see W3P_REPORT §4 (double run, byte comparison).
5. Final double run (`run.sh`): `n1_sym.json` 8ef47902…, `spn_literals.json` 9392561f…, `pf1_exact.json` 028e0a04…, all IDENTICAL; peaks 108.6 / 66.4 MB.
6. Optional direct stage checks (`tools/n1_extra.py`, watchdog 760 MB at 0.5 s): n1 k=3 True (130 MB), c4 k=3 True (131 MB),
   c4 k=4 killed at 765.1 MB polled (needs > 760 MB; not needed, [D] covers it on generators). Each run once (not part of the double-run set).
7. `numerics_table.py --strict` on the proposed ShellProfNum literal file (scratch copy = `out/ShellProfNum_literals_proposal.lean.txt`): 3 OK, 0 FAIL, pinned.
