#!/usr/bin/env python3
"""Exact-rational check of the three `score_le` witness sets in SAProof/Leaf.lean (S0_Ehdisp_le, S1_Ehdisp_le,
S1_2Ehdisp_le) and of the SA_leaf_holds strict items, at the OLD and NEW `Ehdisp` (re-tune bhat101).
score_le: Y <= y^2 and X/(0.6931471803 + 1/15) + 2y <= s^2  ==>  sqrt(X/ellCore + 2 sqrt Y) <= s."""
from fractions import Fraction as F
ell = F('0.6931471803') + F(1, 15)
r = F(60, 28)
def chk(name, X, Y, y, s):
    a = Y <= y * y; b = X / ell + 2 * y <= s * s
    print(f'  {name}: Y<=y^2 {a} (room {float(y*y/Y-1):.3e}); X/l+2y<=s^2 {b} (room {float(s*s/(X/ell+2*y)-1):.3e})')
    return a and b
def new_wit(X, Y, digits=12):
    # smallest decimal y (digits sig.) with y^2 >= Y, then s likewise
    from math import isqrt
    def up_sqrt(q, nd):
        # decimal upper bound of sqrt(q) with nd significant digits
        import decimal
        decimal.getcontext().prec = 60
        d = (decimal.Decimal(q.numerator) / decimal.Decimal(q.denominator)).sqrt()
        e = d.adjusted()
        quant = decimal.Decimal(1).scaleb(e - nd + 1)
        v = d.quantize(quant, rounding=decimal.ROUND_CEILING)
        v = F(str(v))
        while v * v < q: v += F(str(quant))
        return v
    y = up_sqrt(Y, digits); s = up_sqrt(X / ell + 2 * y, digits)
    return y, s
for tag, E in (('OLD', (F('1.2004e-6'), F('1.0442e-4'), F('0.056789'))), ('NEW', (F('1.2004e-6'), F('1.0442e-4'), F('0.0567904')))):
    print(tag, 'Ehdisp =', [str(e) for e in E])
    ok0 = chk('S0_Ehdisp_le ', r * E[0], (r * E[0]) * (r * E[1]), F(29988729707, 1250000000000000), F(223972007561, 31250000000000))
    ok1 = chk('S1_Ehdisp_le ', r * E[1], (r * E[1]) * (r * E[1] + r * E[2]), F(261147629703, 50000000000000), F(1036358751257, 10000000000000))
    E2 = tuple(2 * e for e in E)
    ok2 = chk('S1_2Ehdisp_le', r * E2[1], (r * E2[1]) * (r * E2[1] + r * E2[2]), F(261147629703, 25000000000000), F(183204075189, 1250000000000))
    if tag == 'NEW':
        for nm, X, Y in (('S1_Ehdisp_le', r * E[1], (r * E[1]) * (r * E[1] + r * E[2])), ('S1_2Ehdisp_le', r * E2[1], (r * E2[1]) * (r * E2[1] + r * E2[2]))):
            y, s = new_wit(X, Y)
            print(f'  proposed new witnesses {nm}: y = {y} (= {float(y):.13e}), s = {s} (= {float(s):.13e}); check', Y <= y*y, X/ell + 2*y <= s*s)
            if nm == 'S1_Ehdisp_le':
                s1 = s
            else:
                print('    S1core(2E) witness < 0.148:', s < F('0.148'), ' room', float(F('0.148')/s))
        # SA_leaf strict items that use S1 witness (dC1, chiC1 small; printed only as the S-part)
        print('    S1 witness + 0 < 0.6 trivially; p*U60 + S1 < 0.52 needs U60 bound: see Leaf.lean (unchanged literals)')
