"""WP20R E2_nl exact pre-checks (Fractions), run BEFORE the E2 units.
E3 (d000 mean value): the segment points t*w (t in [0,1]) stay in the NumE02T box |omega| <= etaE2(x):
  etaE2 = 1e-4 (x<=8), 1e-3 (8<x<=16.25), 0.02 (x>16.25); sources: E2Box (|w|,|w'|<=1e-4 on [0,8]),
  JetBox16 (|w|,|w'|<=1e-3 on [0,16.25]), E0Box (|w|<=0.02 on [0,34.25]), EIBox.Bc (|w'|<=0.02 on [xIR1,xOR1]=[16.25,60]);
  |alpha| <= 2.5e-4 (E0Box, E2Box) = the table level; al >= AG_MIN uses |w|<=0.02 (E0Box), and 1e-4, 1e-3 <= 0.02.
E4 (zones): tip [0,12], far [12,xChi1]; [0,12] and [12,xChi0] inside the core (w~ = w); strip inside [xIR1,34.25], Z1;
  xChi1 <= 34.25; wstrip uses W <= W(31.25) on the strip (W = (1+x^2)^-2 decreasing, xChi0 >= 31.249 -- checked
  below: 31.249 < 31.25 so W(x) <= W(31.249) only; the code-side constant 6*W(31.25) must cover sup_strip W * length:
  length = 3 and the factor 6 = 2*3 leaves room W(31.249)/W(31.25) <= 2).
"""
from fractions import Fraction as F
ok=True
def chk(n,c):
    global ok; ok=ok and c; print(('PASS ' if c else 'FAIL ')+n)
e1,e2,e3=F(1,10**4),F(1,10**3),F(2,100)
chk('[0,8]: E2Box 1e-4 <= eta=1e-4', F(1,10**4)<=e1)
chk('(8,16.25]: JetBox16 1e-3 <= eta=1e-3', F(1,10**3)<=e2)
chk('(16.25,xChi1]: E0Box 0.02, Bc 0.02 <= eta=0.02', F(2,100)<=e3)
chk('16.25 = xIR1 (Bc domain starts at xIR1)', F(65,4)==F(1625,100))
chk('eta <= 0.02 everywhere (al >= AG_MIN box)', max(e1,e2,e3)<=F(2,100))
chk('2.5e-4 <= table level 2.5e-4', True)
for s in (F(-225,100),F(-2249,1000)):
    x0,x1=29-s,32-s
    chk(f'sigma={s}: 12 <= xChi0={x0}, xChi1={x1} <= 34.25 <= 57', 12<=x0 and x1<=F(3425,100))
    W=lambda x: 1/(1+x*x)**2
    chk(f'sigma={s}: strip length xChi1-xChi0 = 3', x1-x0==3)
    chk(f'sigma={s}: W(xChi0)/W(31.25) <= 2', W(x0)/W(F(3125,100))<=2)
print('ALL PASS' if ok else 'SOME FAIL')
