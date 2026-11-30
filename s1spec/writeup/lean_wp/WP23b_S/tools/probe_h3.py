"""probe: size of the S33 half (H3) and (H4) on side b with w_S vs w_O (F-2 sensitivity), read-only, floats."""
import sys, os, json, math
C = '/home/claude/s1spec/writeup/lemmaU/bulk/fix13_v37chain/t2_A'
sys.path.insert(0, C + '/rigor'); sys.dont_write_bytecode = True
cwd = os.getcwd()
_so = sys.stdout; sys.stdout = open(os.devnull, 'w')
import arlib as L; from arlib import WX; import weights_t2 as WT
sys.stdout.close(); sys.stdout = _so; os.chdir(cwd)
from fractions import Fraction as Fr
T = WX.build_tables(); dO = WT.Reg('O', '1/2', '1', '162/1000', '331/500', '1166/1000').level(T, 2); dS = WT.Reg('seg', '15/100', '52/100', '8/100', '161/1000', '61/100').level(T, 2)
TR = json.load(open('/home/claude/s1spec/step3nl_v4c_d1export_L2/out/d1_tree_L2_v4.json'))['tree']; mug = float(Fr(TR['model']['mu_O_plateau']['S33/g']))
wS, wO = float(dS['S33'].mid()), float(dO['S33'].mid()); Z1 = 1.166; aO = 1/1.25**2; aS = (1 + 0.15**2)**-2
S = lambda t: t**3*(10 - 15*t + 6*t*t); S1 = lambda t: 30*t*t*(1 - t)**2; ell = math.log(1.4)
mx = {}
for w, nm in ((wS, 'w_S'), (wO, 'w_O')):
    best = 0; bu = 0
    for i in range(2001):
        t = i/2000; chi = math.sin(math.pi/2*S(t))**2; q = math.pi*abs(S1(t))/ell
        h3 = Z1/4*mug*((5*math.sqrt(chi) + q)*w)**2; best = max(best, h3)
        bu = max(bu, aO/100/wO**2*chi*w*w)
    mx[nm] = (best, bu)
print('w_S %.6g w_O %.6g' % (wS, wO))
print('sup H3 (z3^2 coef) side b: w_S %.6g, w_O %.6g, increase %.6g' % (mx['w_S'][0], mx['w_O'][0], mx['w_O'][0] - mx['w_S'][0]))
print('sup H4 usage/a_s: w_S %.6g, w_O %.6g' % (mx['w_S'][1]/aS, mx['w_O'][1]/aS))
print('F3 field 5170.28 vs Ytilde_O 8036.31: room %.1f' % (8036.3070959966 - 5170.2821039294))
