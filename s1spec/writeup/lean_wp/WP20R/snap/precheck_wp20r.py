"""WP20R exact pre-checks (Fractions) of the numeric nodes used by NlCore/NlStrip/NlAsm* beyond precheck_e0nl.py:
 (1) 0 <= IRW for e02C (the literal in Const.lean) -- the extra hypothesis of E0_nl_of_IRW;
 (2) region nesting used in core_bound: 16.25 <= xChi0 <= 31.25 for sigma_tip in [-2.25, -2.249]; xIR1 = 65/4 = 16.25;
 (3) strip inside [xIR1, 34.25] and [xIR1, xOR0] and [xIR0, xOR1]: xChi0 >= 31.249 >= 16.25, xChi1 <= 34.25 <= 57, 60;
 (4) |alpha| <= 2.5e-4 implies |alpha| <= 1e-3 (cf, alin boxes); JetBox16 1e-3 <= 0.01 (cf box).
"""
import re
from fractions import Fraction as F
src=open('/mnt/c/Users/micahw/agents/lean/CWFlow/CWFlow/Hairclip/E02S/Const.lean').read()
m=re.search(r'IRW := ([0-9.e+-]+)',src)
irw=F(m.group(1)); ok=True
def chk(name,c):
    global ok; ok=ok and c; print(('PASS ' if c else 'FAIL ')+name)
chk(f'0 <= e02C.IRW = {m.group(1)}', irw>=0)
for s in (F(-225,100),F(-2249,1000)):
    x0=29-s; x1=32-s
    chk(f'sigma={s}: 16.25 <= xChi0={x0} <= 31.25', F(1625,100)<=x0<=F(3125,100))
    chk(f'sigma={s}: xChi0 >= 16.25 = xIR1 and xChi1={x1} <= 34.25 <= xOR0=57, xOR1=60; xIR0=41/4 <= xChi0', x0>=F(65,4) and x1<=F(3425,100) and F(41,4)<=x0)
chk('xIR1 = 65/4 = 16.25', F(65,4)==F(1625,100))
chk('2.5e-4 <= 1e-3', F(25,100000)<=F(1,1000))
chk('JetBox16 1e-3 <= cf box 0.01', F(1,1000)<=F(1,100))
print('ALL PASS' if ok else 'SOME FAIL')
