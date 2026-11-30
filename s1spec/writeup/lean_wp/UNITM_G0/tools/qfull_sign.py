"""UNITM_G0: sign convention of the Qfull form (design G-d, R-4), line by line against mod_forms.py / bloop_forms.py, with a
float eigenvalue evaluation [float, not a bound] of candidate Lean readings on {f1,f2,f3}^perp.
Chain (bloop_forms.py:3-6, 50-51, 59-66, 81): variables y = (y_a, y_b, <w,gA>, <w,gB>, <w,g0>), y_a = <w,ha>, ha = Minv11 Lf1 + Minv21 Lf2
(i.e. (y_a, y_b) M = (<Lw,f1>, <Lw,f2>), the q2lead system), form  y^T C y  with C[0][2] = c13/2, C[1][3] = c24/2, C[0][4] = c15/2,
C[1][4] = c25/2;  Qfull = (c13, c24, c15, c25) = (-1, +1, H33 e13, H33 e23),  e13 = <gA,f3>,  e23 = -<gB,f3>  (bloop_forms.py:58).
So   Qfull(w) = -y1<gA,w> + y2<gB,w> + H33 (e13 y1 + e23 y2) <g0,w>.
Float reference (bloop.json Qfull_f123perp_midF_heuristic): eigs [-5.7446, ..., 1.3424]."""
import json, sys, numpy as np
V = '/home/claude/s1spec/step3nl_v4c/agent_mod/bloop/'
R7 = json.load(open(V + 'gram7_g3.json'))['G']; P = json.load(open(V + 'pair_f3.json'))
LY = json.load(open('/home/claude/s1spec/step3/lyap_consts2.json')); LX = json.load(open('/home/claude/s1spec/step3nl_v4c/agent_mod/lemma/lyap_extra.json'))
mid = lambda p: (p[0] + p[1]) / 2
G8 = np.zeros((8, 8))
for i in range(7):
    for j in range(7): G8[i, j] = mid(R7[i][j])
for i, n in enumerate(("Lf1", "Lf2", "gA", "gB", "g0")): G8[i, 7] = G8[7, i] = mid(P[n])
G8[5, 7] = G8[7, 5] = 0.0; G8[6, 7] = G8[7, 6] = 0.0            # |<f1,f3>|, |<f2,f3>| <= 4e-7 (psif3): midpoint 0
G8[7, 7] = mid((LX['nf3_lo'] ** 2, LX['nf3_hi'] ** 2))
M = G8[5:7, 5:7]; Mi = np.linalg.inv(M)
F = [5, 6]
G2 = G8 - G8[:, F] @ Mi @ G8[F, :]
G3 = G2 - np.outer(G2[:, 7], G2[7, :]) / G2[7, 7]
G5 = G3[:5, :5]
T = np.zeros((5, 5)); T[0, 0], T[0, 1], T[1, 0], T[1, 1] = Mi[0, 0], Mi[1, 0], Mi[0, 1], Mi[1, 1]; T[2, 2] = T[3, 3] = T[4, 4] = 1
Pm = P['_mid_F_nonrigorous']; m = lambda n: mid(Pm[n])
H33 = 1 / m('g0'); gAf3 = m('gA'); gBf3 = m('gB')


def eigs(c13, c24, c15, c25):
    C = np.zeros((5, 5)); C[0, 2] = C[2, 0] = c13 / 2; C[1, 3] = C[3, 1] = c24 / 2; C[0, 4] = C[4, 0] = c15 / 2; C[1, 4] = C[4, 1] = c25 / 2
    Cp = T.T @ C @ T
    ev = np.sort(np.linalg.eigvals(Cp @ G5).real)
    return [round(float(ev[0]), 4), round(float(ev[-1]), 4)]


readings = {
    'chain (bloop_forms): -y1<gA> + y2<gB> + H33(<gA,f3> y1 - <gB,f3> y2)<g0>': eigs(-1, 1, H33 * gAf3, -H33 * gBf3),
    'Lean-correct, overall sign flipped (equivalent under |.|)': eigs(1, -1, -H33 * gAf3, H33 * gBf3),
    'DESIGN_NUMMOD G-d as written, e13=<gA,f3>, e23=-<gB,f3>: y1<gA> + y2<gB> + H33(e13 y1 + e23 y2)<g0>': eigs(1, 1, H33 * gAf3, -H33 * gBf3),
    'DESIGN as written, e23=+<gB,f3>': eigs(1, 1, H33 * gAf3, H33 * gBf3),
    'Q1 only (mod_forms.py Q1: C[0][2]=-1/2, C[1][3]=+1/2)': eigs(-1, 1, 0, 0),
    'loop only (chain signs)': eigs(0, 0, H33 * gAf3, -H33 * gBf3),
    'Q1 + loop with flipped loop sign': eigs(-1, 1, -H33 * gAf3, H33 * gBf3),
    'gB sign flipped (cos theta flip): -y1<gA> - y2<gB> + H33(<gA,f3> y1 + <gB,f3> y2)<g0>': eigs(-1, -1, H33 * gAf3, H33 * gBf3),
}
out = dict(readings=readings, reference_bloop_midF=json.load(open(V + 'bloop.json'))['Qfull_f123perp_midF_heuristic']['float_eigs'],
           H33_mid=H33, gA_f3_mid=gAf3, gB_f3_mid=gBf3)
json.dump(out, open(sys.argv[1], 'w'), indent=1, sort_keys=True)
for k, v in readings.items(): print(f'{v}   {k}')
print('reference', out['reference_bloop_midF'])
