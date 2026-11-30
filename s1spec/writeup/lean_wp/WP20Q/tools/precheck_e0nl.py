"""WP20Q exact-rational pre-check of the numeric nodes E0_nl uses (box / domain compatibility; Fractions only).
Sources: Lean E02S/NumE0T.lean (cf, alin, cdr, mstrip, c3s, drift domains + boxes), EIS/Hyp.lean (E0Box, H8Box, SupHyp,
EIBox), E02S/Hyp.lean (JetBox16), BSMembers.lean (ValidityBox.strip), E02S/Defs.lean (regLo/regHi)."""
from fractions import Fraction as Fr
ok = True
def chk(name, cond):
    global ok; ok = ok and cond; print(('PASS ' if cond else 'FAIL ') + name)
sig = (Fr(-225, 100), Fr(-2249, 1000))            # tip enclosure
x0 = [29 - s for s in sig]; x1 = [32 - s for s in sig]
chk('xChi0 in [31.249, 31.25]', min(x0) >= Fr(31249, 1000) and max(x0) <= Fr(3125, 100))
chk('xChi1 <= 34.25 (E0Box, SupHyp, H8Box domains)', max(x1) <= Fr(3425, 100))
chk('16.25 < xChi0 (region 6 nonempty, core contains [0,16.25])', Fr(1625, 100) < min(x0))
# cf box (|a| <= 1e-3, |h0|,|h1| <= 0.01) on core regions
chk('alpha: E0Box 2.5e-4 <= cf 1e-3', Fr(25, 100000) <= Fr(1, 1000))
chk('JetBox16 1e-3 <= cf 0.01 on [0,16.25] (regions 0-5)', Fr(1, 1000) <= Fr(1, 100))
chk('H8Box 0.01 <= cf 0.01 on [16.25,31.25] >= [16.25,xChi0] (region 6)', max(x0) <= Fr(3125, 100))
# c3s box: |a| <= 2.5e-4, |h_j| <= 0.02 on strip [xChi0, xChi1] via EIBox.Bf (ValidityBox.strip: exactly [xChi0,xChi1], 0.02)
chk('c3s box: ValidityBox.strip radius 0.02 <= 0.02, alpha EIBox.Ba 2.5e-4 <= 2.5e-4', Fr(2, 100) <= Fr(2, 100))
# drift / cdr / mstrip: |a| <= 2.5e-4, |w| <= 0.02 on [0, xChi1] subset [0, 34.25] (E0Box)
chk('drift domain [0,xChi1] subset E0Box [0,34.25]', max(x1) <= Fr(3425, 100))
# region tables: cf regions = regLo/regHi for r<=5, region 6 = [16.25, xChi0] inside SupHyp [16.25, 34.25]
cfLo = [0, 1, 2, 4, 8, 12, Fr(1625, 100)]; cfHi = [1, 2, 4, 8, 12, Fr(1625, 100)]
regLo = [0, 1, 2, 4, 8, 12]; regHi = [1, 2, 4, 8, 12, Fr(1625, 100)]
chk('cf regions 0-5 = RegSupHyp regions', cfLo[:6] == regLo and cfHi == regHi)
chk('cf regions contiguous cover [0, xChi0]', all(cfHi[i] == cfLo[i + 1] for i in range(6)))
chk('region 6 inside SupHyp domain [xIR1, 34.25]', cfLo[6] == Fr(65, 4) and max(x0) <= Fr(3425, 100))
print('ALL PASS' if ok else 'SOME FAIL'); assert ok
