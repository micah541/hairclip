"""G_HJW: Lean-shaped window arithmetic from out/unc_cells.json against the Lean literals (SA/Consts.lean J0..J4, s0..s4, kappaJ,
c1W; Cells/Table.lean A15 twoC = 2C'; EIS eiC MU1, MU2).  arb, outward; exact rationals where the input is a literal.
Routes for the constant  X' (theta int_window NEGV <= X' + Xs T):
  chainShape : (1/2) Lup_max + P + (1/2) L*(1+1e-9) + Phi*/rho + C'          (no cancellation of Lambda(tau_t); = what kappa_J W1 covers)
  L1         : (1/2) (max(Lup_max, L*) + 2C') + P + Phi*/rho + C'             (whole-window integration, Lambda(tau_t) cancels)
  L2         : (1/2) (max barrier value N + 2C') + P + Phi*/rho + C'         (Lambda(t0) <= Lbar + 2C', Lbar <= max(L0_k, N))
with P = sum_k (r1_k^+ hi_k + Phi_k) D_k  (hi_k = Ly_hi; Lean: Lambda <= Lbar + 2C' <= hi_k on step k, checked below), slope Xs = Phi* LF/L* + F0.
F0 is charged to the slope on march cells too (F0 <= Xs), so the chain's kappa_W3 (F0 tau_march) is not needed."""
import json, os, sys
from flint import arb, ctx
from fractions import Fraction as Fr
ctx.prec = 200
HERE = os.path.dirname(os.path.abspath(__file__)); OUT = os.path.join(os.path.dirname(HERE), 'out')
d = json.load(open(os.path.join(OUT, 'unc_cells.json')))
X = lambda v: arb(repr(v)) if isinstance(v, float) else arb(v)
Q = lambda s: arb(Fr(s).numerator) / arb(Fr(s).denominator)
# Lean literals
J = {0: '6.0245e-12', 1: '8.4668e-12', 2: '1.8738e-12', 4: '6.2463e-8'}; S = {0: '3.4546e-18', 1: '4.8551e-18', 2: '1.0745e-18', 4: '3.5818e-14'}
kJ = Q('0.04242965427210914'); twoC = Q('5.304e-26'); c1W = Q('0.8477000000000001')
MU = Q('2/25'); EPSI = Q('3/100000'); MU1 = Q('0.1555226466184065'); MU2 = Q('0.6555212977195293'); th = Q('0.05')
Cp = twoC / 2
n = {0: MU * MU1, 2: MU / 2 + MU * EPSI * MU2, 4: MU * EPSI / 2}
# Lean A15 barrier start values L0_k and tail N (Table.lean)
L0 = ['2.5e-15', '2.51240180797828556580229e-15', '2.59554227834306609191467e-15', '2.66108820782301672520129e-15', '2.70953517750502351186476e-15',
      '2.74984544838677947145048e-15', '2.7738671656653943870716e-15', '2.79001131766675909762395e-15', '2.7984008519241466358117e-15', '2.80678813258264019407739e-15']
Nt = Q('2.8075531294006589e-15'); hiLean = ['2.6276250000026282e-15', '2.6084367061613401e-15', '2.6841154694989813e-15']  # first three only, for the check below
cells = d['cells']; tl = d['tail']; tr = d['tail_rate_calls']; tp = d['tail_Phi']
P = arb(0); rows = []
for c in cells:
    ck = (max(X(c['r1']), arb(0)) if c['r1'] > 0 else arb(0)) * X(c['Ly_hi']) + X(c['Phi'])
    P += ck * X(c['D']); rows.append(dict(k=c['k'], r1=c['r1'], Phi=c['Phi'], c_k=float(ck.upper())))
# Lean: on step k, Lbar <= max(L0_k, L0_{k+1}) and + 2C' <= hi_k
L0n = [Q(v) for v in L0] + [Nt]
hi_ok = all(((max(L0n[k].upper(), L0n[k + 1].upper()) + twoC) <= X(cells[k]['Ly_hi'])) for k in range(len(cells)))  # arb <= arb is certain-compare
assert len(tr) == 1 and tr[0]['U'] <= 0, 'tail anchor r1* must be <= 0'
Ls = X(tl['L_star']); rho = X(tl['rho']); LF = X(tl['sqrt_LF']) ** 2; F0 = X(tl['floor_terms']['F0']); Phis = X(tp[0]['Phi'])
Lupmax = max(X(c['Ly_hi']) for c in cells) if False else None
Lupmax = X(max(c['Ly_hi'] for c in cells))
Xs = Phis * LF / Ls + F0
routes = {
    'chainShape': Lupmax / 2 + P + Ls / 2 * (1 + arb('1e-9')) + Phis / rho + Cp,
    'L1': (arb.max(Lupmax, Ls) + twoC) / 2 + P + Phis / rho + Cp,
    'L2': (Nt + twoC) / 2 + P + Phis / rho + Cp,
}
def jtarg(m, Xc_, Xs_):
    if m != 1: return Xc_ / (th * n[m]), Xs_ / (th * n[m])
    I0c, I0s = Xc_ / (th * n[0]), Xs_ / (th * n[0]); I2c, I2s = Xc_ / (th * n[2]), Xs_ / (th * n[2])
    lam = (n[0] / n[2]).sqrt()          # = sqrt(I2/I0), same for const and slope
    return c1W * I0c + (lam * I0c + I2c / lam) / 2, c1W * I0s + (lam * I0s + I2s / lam) / 2
out = dict(P=float(P.upper()), Xs=float(Xs.upper()), stored_Xc=d['unc']['X_const'], stored_Xs=d['unc']['X_slope'], hi_cover_ok=bool(hi_ok), cells=rows, routes={})
for nm, Xc_ in routes.items():
    r = dict(Xc=float(Xc_.upper()))
    for m in (0, 1, 2, 4):
        cn, sl = jtarg(m, Xc_, Xs)
        litc = Q(J[m]) * (1 + kJ); lits = Q(S[m])
        r[f'm{m}'] = dict(need_const=float(cn.upper()), lit_const=float(litc.lower()), room_const=float((litc / cn).lower()) - 1,
                          need_slope=float(sl.upper()), lit_slope=float(lits.lower()), room_slope=float((lits / sl).lower()) - 1,
                          holds=bool(cn < litc and sl < lits))
    out['routes'][nm] = r
json.dump(out, open(os.path.join(OUT, 'hjw_arith.json'), 'w'), indent=1)
print('P (march sum) =', out['P'], ' Xs =', out['Xs'], ' stored Xc, Xs =', out['stored_Xc'], out['stored_Xs'], ' hi cover', hi_ok)
for nm, r in out['routes'].items():
    print(nm, 'Xc=%.6e' % r['Xc'], '  '.join('m%d c-room %.3e s-room %.3e %s' % (m, r[f'm{m}']['room_const'], r[f'm{m}']['room_slope'], 'OK' if r[f'm{m}']['holds'] else 'FAIL') for m in (0, 1, 2, 4)))
