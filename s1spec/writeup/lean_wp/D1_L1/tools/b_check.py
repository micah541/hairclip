"""D1_L1 unit B: exact-rational evaluation of the Lean constants YC?b?, Ub? (PW1Base.lean formulas, retyped) against the
pre-check (tools/pw1_base.py dC/dS/dO 'YC'/'used', recomputed here by importing its level()); asserts equality."""
import sys, os, re
from fractions import Fraction as F
sys.argv = [sys.argv[0], 'd9']
src = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'pw1_base.py')).read()
exec(src[:src.index('j = 1; n = 3')])
p = F(10246, 10000)
def lean(R, M1, Um, Z0, Z1, M0):
    a = [F1[(R, 'a', k)] for k in range(4)]; b = [F1[(R, 'b', k)] for k in range(4)]
    Ab00 = a[1]*(p*p-p)*Um + b[1]*p*p*Um*Um
    Ab01 = a[1]*(p*p-p)*p*Um + b[1]*(2*p)*p*p*Um*Um + a[2]*M1*(p*p-p)*Um + b[2]*M1*p*p*Um*Um
    Ab02 = (a[1]*(p*p-p)*p*p*Um + b[1]*(2*p)**2*p*p*Um*Um + 2*(a[2]*M1*(p*p-p)*p*Um + b[2]*M1*(2*p)*p*p*Um*Um)
            + (a[3]*M1**2 + a[2]*p*p*Um)*(p*p-p)*Um + (b[3]*M1**2 + b[2]*p*p*Um)*p*p*Um*Um)
    At02 = a[2]*(p*p-p)*Um + b[2]*p*p*Um*Um
    Ab10 = a[0] + b[0]*(M1 + p*Um); Ab11 = a[1]*M1 + b[0]*(2*p*p*Um) + b[1]*M1*(M1 + p*Um); At11 = b[0]
    Ab12 = a[1]*p**2*Um + a[2]*M1**2 + 2*b[0]*p**3*Um + 5*p**2*Um*M1*b[1] + p**3*Um**2*b[1] + b[2]*M1**2*(M1 + p*Um)
    T12b = a[1] + b[1]*(3*M1 + p*Um); T12c = b[0]
    Ab20 = a[0]; Ab21 = a[1]*M1; Ab22 = a[2]*M1**2 + a[1]*p*p*Um
    d = amin(M0) / 10
    g01 = 12*Ab00 + 10*Ab01 + 2*Ab02; g11 = 10*Ab00 + 4*Ab01 + 12*Ab10 + 10*Ab11 + 2*Ab12
    g12 = 12*Ab00 + 4*Ab01 + 16*Ab10 + 12*Ab11 + 2*Ab12 + 12*Ab20; g22 = 2*Ab00 + 9*Ab10 + 3*Ab11 + 17*Ab20 + 6*Ab21 + Ab22
    YC0 = g01/2 + g01/2
    YC1 = g01/2 + g11 + g12/2 + 2*At02*Z0/2 + (10*At11 + 2*T12b)*Z1/2 + (2*T12c*Z1)**2/(4*d)
    YC2 = g01/2 + g12/2 + g22 + 2*At02*Z0/2 + (10*At11 + 2*T12b)*Z1/2 + 2*At02*Z0 + (12*At11 + 2*T12b)*Z1 + (2*T12c*Z1)**2/(4*d)
    return [YC0, YC1, YC2, 2*d, a[1] + 3*b[0]]
ok = True
for R, box, args in (('core', BOX['core'], (F(13,25), F(1,20), F(1,50), F(13,25), F(11,100))),
                     ('seg', BOX['seg'], (F(13,25), F(2,25), F(161,1000), F(61,100), F(3,20))),
                     ('O', BOX['O'], (F(1), F(81,500), F(331,500), F(583,500), F(1,2)))):
    Lv = lean(R, *args); ch = level(box, 1)
    Cv = [ch['YC'][0], ch['YC'][1], ch['YC'][2], ch['used'], ch['L4'][2]]
    for nm, x, y in zip(('YC0', 'YC1', 'YC2', 'U', 'W'), Lv, Cv):
        eq = (x == y); ok &= eq
        print('%-4s %-3s lean %.16g chain %.16g equal %s' % (R, nm, float(x), float(y), eq))
print('ALL EQUAL' if ok else 'MISMATCH'); assert ok
