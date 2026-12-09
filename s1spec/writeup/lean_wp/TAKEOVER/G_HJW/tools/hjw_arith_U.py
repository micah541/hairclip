"""G_HJW option U arithmetic: X'_U = (N + 2C')/2 + tau_march (r1U^+ LU + PhiU) + Phi*/rho + C' (arb, outward), against Lean literals."""
import json, os
from flint import arb, ctx
from fractions import Fraction as Fr
ctx.prec = 200
OUT = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'out')
u = json.load(open(os.path.join(OUT, 'unc_uniform.json'))); d = json.load(open(os.path.join(OUT, 'unc_cells.json')))
X = lambda v: arb(repr(v)); Q = lambda s: arb(Fr(s).numerator) / arb(Fr(s).denominator)
twoC = Q('5.304e-26'); Nt = Q('2.8075531294006589e-15'); kJ = Q('0.04242965427210914'); th = Q('0.05')
MU = Q('2/25'); EPSI = Q('3/100000'); MU1 = Q('0.1555226466184065'); MU2 = Q('0.6555212977195293'); c1W = Q('0.8477000000000001')
n = {0: MU * MU1, 2: MU / 2 + MU * EPSI * MU2, 4: MU * EPSI / 2}
J = {0: '6.0245e-12', 1: '8.4668e-12', 2: '1.8738e-12', 4: '6.2463e-8'}
Dsum = sum((X(c['D']) for c in d['cells']), arb(0)); tl = d['tail']
Xc = (Nt + twoC) / 2 + Dsum * (X(u['r1']) * X(u['Ly_hi']) + X(u['Phi'])) + X(d['tail_Phi'][0]['Phi']) / X(tl['rho']) + twoC / 2
out = dict(Xc_U=float(Xc.upper()), tau_march=float(Dsum.upper()))
for m in (0, 1, 2, 4):
    if m == 1:
        I0, I2 = Xc / (th * n[0]), Xc / (th * n[2]); lam = (n[0] / n[2]).sqrt(); need = c1W * I0 + (lam * I0 + I2 / lam) / 2
    else: need = Xc / (th * n[m])
    out[f'm{m}_room_const'] = float((Q(J[m]) * (1 + kJ) / need).lower()) - 1
json.dump(out, open(os.path.join(OUT, 'hjw_arith_U.json'), 'w'), indent=1); print(out)
