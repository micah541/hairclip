#!/usr/bin/env python3
"""WP20P exact-rational pre-check of the numeric nodes used by the E2_comm proof (no floats)."""
from fractions import Fraction as F
import re, sys
src = open('/mnt/c/Users/micahw/agents/lean/CWFlow/CWFlow/Hairclip/E02S/Const.lean').read()
def lit(name):
    m = re.search(r'^  %s := ([^ ]+)' % name, src, re.M); return F(m.group(1))
ok = True
def chk(label, cond):
    global ok; ok &= bool(cond); print(('PASS ' if cond else 'FAIL ') + label)
t22, t12 = lit('t22'), lit('t12')
chk('t22 = %s >= 2.2 (drho hypothesis)' % t22, t22 >= F('2.2'))
chk('t12 = %s >= 1.2 (drho hypothesis)' % t12, t12 >= F('1.2'))
# strip: sigma in [29,32], sigma_tip in [-2.25,-2.249]: xChi0 = 29 - s in [31.249, 31.25], xChi1 = 32 - s in [34.249, 34.25]
x0lo, x1hi = F(29) + F('2.249'), F(32) + F('2.25')
chk('xChi0 >= %s > 30.25 (W = e^-psi <= W(30.25) on the strip, psi increasing)' % x0lo, x0lo > F('30.25'))
chk('xChi0 > 16.25 and xChi1 <= %s < 57 (zeta = 1 on a neighbourhood of the strip)' % x1hi, x0lo > F('16.25') and x1hi < 57)
L = F(3)  # strip length xChi1 - xChi0 = 3 exactly
lhs = L * 1 / (1 + F('30.25') ** 2) ** 2
rhs = 6 / (1 + F('31.25') ** 2) ** 2
chk('3 W(30.25) = %.6e <= 6/(1+31.25^2)^2 = %.6e  [ratio %.6f]' % (float(lhs), float(rhs), float(lhs / rhs)), lhs <= rhs)
print('ALL PASS' if ok else 'SOME FAIL'); sys.exit(0 if ok else 1)
