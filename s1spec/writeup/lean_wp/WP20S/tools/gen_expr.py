#!/usr/bin/env python3
"""gen_expr.py -- WP-20-S: generate the cubic-form part of E02S/Expr.lean (cubE0) from the monomial keys of
cubic_E0fine_0.001_0.01_0.01.json, mirroring rhs_iv.py:29-37 (groups) and :262-270 (evaluation).  Prints Lean text."""
import json
cf = json.load(open('/home/claude/s1spec/step3nl_v4c/cubic_E0fine_0.001_0.01_0.01.json'))['sup']
REG = ['0<x<=1', '1<x<=2', '2<x<=4', '4<x<=8', '8<x<=12', '12<x<=16.25', '16.25<x<=31.25']
L2 = ['N.A', 'N.W1', 'N.B']
out = []
for i, r in enumerate(REG):
    terms = []
    for mk in sorted(cf[r]):
        a, b, c = eval(mk)
        mono = sorted([0] * a + [1] * b + [2] * c, reverse=True)
        k0, k1, rest = mono[0], mono[1], mono[2:]
        t = '1 / 2 * C.CF%d_%d%d%d * %s * %s' % (i, a, b, c, L2[k0], L2[k1])
        for d in rest:
            t += ' * s%d %d' % (i, d)
        terms.append(t)
    out.append('/-- cubic form, region `%s` (%d monomials; `s%d j` = the region sup of `|w^{(j)}|`). -/\ndef cubReg%d (s%d : Fin 3 → ℝ) : ℝ :=\n    %s' % (
        r, len(terms), i, i, i, '\n  + '.join(terms)))
print('\n\n'.join(out))
