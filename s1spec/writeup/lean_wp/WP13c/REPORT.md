# WP13c: numerics_table.py fixes for RC1 (E-3, S-2)

Old script kept: `lean_plan/tools/numerics_table_pre_rc1.py`. Tests: `test_numerics_table.py` (new class ExactDoubleAndDefs; 20 tests).

1. Exact doubles: JSON floats are parsed to `Fraction(float(text))` (the exact binary double), Lean literals stay exact decimals; comparison direction exact. Failure message names the exact double endpoint.
2. EIS layout: if `lit` is not in the declaration, it is looked up as a `FIELD := <literal>` line of a `def .. where` block in the same directory, for the tagged field or any `C.<field>` the declaration uses (optional `def=` clause restricts the def name). It must equal that literal exactly; the value check against the certificate is unchanged (still a FAIL if lit is on the wrong side).
3. Special keys: `sup/*/name` aggregate (max; `-name` gives min of the value), `%2D` decoding, trailing ` (comment)` stripped, `1/(1 - key)` derived exactly, `dir=exact` (lit == raw, for input rows), numeric strings in `args/env`.

Result `numerics_table_strict.out`: 420 rows, 389 OK, 12 FAIL, 19 UNREADABLE, 47 legacy (was 101 OK, 287 FAIL, 32 UNREADABLE).
The 12 FAIL are all real: exactly the RC1 S-2 literals in SA/Consts.lean (abar, betabar, chiR2, XR1, XR2, b32R, db22R, epsR, dR0, dR2, dC3, dW3); the EIS ones were fixed by the concurrent agent (0 EIS FAIL).
UNREADABLE 19: 3 prose header lines (EIS ConstS/ConstT/NumW, `?` rows, not tags), K6 (4) and Numerics/M1Tip (12), legacy non-JSON/composite tags predating these packages; unchanged. 47 legacy rows need migration (exit stays 1 under --strict).
