# PIN_NOTE (HK16)
FINAL_manifest_v42.json (sha256 efe4719e...) pins neither lean/CWFlow/Hairclip/Numerics.lean nor lean/CWFlow/HairclipMainC.lean (checked: neither path appears among its path/git_path entries; it pins only Hairclip/K6/NumericsK6.lean among Numerics files). The manifest was not touched.
| file | sha256 before | sha256 after |
|---|---|---|
| Numerics.lean | ce4b4bdb2ff20113579306441b3bdb0413978ea130efa1ac42775a33a3f9225b | 7ec83f167f1279b147b1607424bccd38b45b30a2b205238e7d7b5ffc363f2e5b |
| HairclipMainC.lean | eeaf1d6604f4840e71fedf7143ab24d80c417b36821bdfaa50a66935b3b3dcdd | 8839267942671db4938ecbe6e780854b4e4102c8368c4efbb6e7275569480afb |
Pre-copies: /home/claude/hk16_pre/. Tags of rows 0-2 now cite out_v42/final/step4/p2/out_v33/h2f_result_arb.json (rows.N.with_error: 3.136241956057753e-07, 1.003333127725741e-06, 2.4351704821926727e-06); literals 3.1363e-7, 1.0034e-6 unchanged (still cover), G2 2.4351e-6 -> 2.4352e-6; H2f_margins uses 2.4352e-6 (4.1*2.4352e-6 = 9.984e-6 <= 1e-5); docstring margins 3.1885, 4.9834, 4.1065. numerics_table --strict --require-pin --manifest v42: 1566 OK, 0 FAIL, 0 UNREADABLE, 0 unpinned.
