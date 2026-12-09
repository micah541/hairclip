#!/usr/bin/env python3
"""Z0 review: numbers of the proposed restatement (strip [145, 253] lambda_1, window rho = 150 extended down by ln(150/145)),
with ROUNDED literals as Lean would carry them; checks the closure strictly below (1/4, K, K).  arb, outward.
usage: nice -n 19 python3 -B z0_h6_proposal.py"""
import importlib.util, os, sys, json
HERE = os.path.dirname(os.path.abspath(__file__))
sys.argv = [sys.argv[0]]
spec = importlib.util.spec_from_file_location('rep', os.path.join(HERE, 'z0_h6_replay.py'))
import io, contextlib
rep = importlib.util.module_from_spec(spec)
with contextlib.redirect_stdout(io.StringIO()): spec.loader.exec_module(rep)
A = rep.A; up = rep.up
eps = A(150).log() - A(145).log()
wm = rep.wmin_on(eps); print('eps = ln(150/145) <=', up(eps), ' wmin_ext >=', float(wm.lower()), ' (wmin = %.12f)' % float(rep.wmin_on(0).lower()))
r = rep.run(rep.BF, lo=A(145), eps=eps, route='A', extra_ang=A('1e-3'), cone_len=(100, 85, 115), far_len=((100, 85), (232, 120, 120)), label='P route A, strip [145,253]')
print(json.dumps(r, indent=0))
# tilt e (z3lib.tilt) with Lean devs: conclusion regions shrink to L(1-e) in ray coordinate
p, U1, ell = rep.p, rep.U1, rep.ell
E = [A('2e-7'), A('1e-5'), A('1e-5')]; b = A('379.6875'); Eu = [b/28*e for e in E]
S0d = (Eu[0]/ell + 2*(Eu[0]*Eu[1]).sqrt()).sqrt(); F0MAX = U1(b) + S0d; th = F0MAX.atan()
def tilt(X, d0, d1): Hm = X*(A('0.08').atan() + d1).tan() + d0; return (1 - th.cos()) + Hm*th.sin()
eC = tilt(A(3), A('0.00227'), rep.C1c); eF = tilt(A(2), A('0.00093'), rep.C1f)
print('t1 data sup|f| on the last (H3) window (U1(379.6875) + S0): <=', up(F0MAX), ' e_cone <=', up(eC), ' e_far <=', up(eF))
print('cone member 300 conclusion region in ray coord: [%.3f, %.3f];  380: [%.3f, %.3f];  far 490: [%.3f, %.3f]' % (
    up(300 - 50*(1 - eC)), float((300 + 50*(1 - eC)).lower()), up(380 - 50*(1 - eC)), float((380 + 50*(1 - eC)).lower()), up(490 - 113*(1 - eF)), float((490 + 113*(1 - eF)).lower())))
# low-end lemma [est inputs]: xi_C of the ray-chart point at present radius R is < -150 lambda_1
for (R, tana, f3, lab) in ((145, '0.0928', '0.10032', 'fine axis angle, Z1 box on [253,300]'), (145, '0.0928', None, 'fine axis angle, member slope on [253,300]'),
                           (145, '0.182', '0.10032', 'Lean axis_angle_tau1 0.182, Z1 box'), (147, '0.0928', '0.10032', 'R = 147, fine'), (147, '0.182', '0.10032', 'R = 147, crude')):
    a = A(tana).atan(); F0 = A(r['F0s']); f3v = A(f3) if f3 else (a + A('0.0876').atan()).tan()
    dh = (253 - R)*F0 + 47*f3v + A('0.00227')*50*(1 + A('0.0876')**2).sqrt() + A('1e-5')
    xi = -(300 - R - A('1e-5'))*a.cos() + dh*a.sin()
    print('low end: R=%d %-45s |dh| <= %.3f  xi_C <= %.3f  (need < -150)  %s' % (R, lab, up(dh), up(xi), 'OK' if xi.upper() < -150 else 'FAIL'))
# proposed rounded literals and the closure numbers with them
sS, kS, nS = A('0.103'), A('0.0498'), A('0.0567')
assert r['strip']['sS'] <= 0.103 and r['strip']['kS'] <= 0.0498 and r['strip']['nS'] <= 0.0567, r['strip']
sq, tan_add, piece = rep.sq, rep.tan_add, rep.piece
s_cov = tan_add(rep.s0, max(rep.C1c, rep.C1f, key=up) + rep.dAng); sm_c, sm_f = tan_add(rep.s0, rep.C1c), tan_add(rep.s0, rep.C1f)
k_cov = sq(rep.s0)**A('1.5')*rep.m2c + max(rep.C2c, (rep.Lc/rep.Lf)*rep.C2f, key=up) + rep.dCurv
kf_cov = sq(rep.s0)**A('1.5')*rep.m2f + max(rep.C2f, (rep.Lf/rep.Lc)*rep.C2c, key=up) + (rep.Lf/rep.Lc)*rep.dCurv
cone = (max(s_cov, sS, key=up), max(sq(s_cov)**A('1.5')*k_cov, kS, key=up),
        (nS**2 + piece(rep.Lc, s_cov, k_cov, rep.Lc, rep.n3c, rep.G3c, sm_c, 100)**2 + piece(rep.Lc, s_cov, k_cov, rep.Lc, rep.n3c, rep.G3c, sm_c, 85)**2
         + piece(rep.Lc, s_cov, k_cov, rep.Lf, rep.n3f, rep.G3f, sm_f, 115)**2).sqrt())
far = (s_cov, sq(s_cov)**A('1.5')*kf_cov,
       (piece(rep.Lf, s_cov, kf_cov, rep.Lc, rep.n3c, rep.G3c, sm_c, 100)**2 + piece(rep.Lf, s_cov, kf_cov, rep.Lc, rep.n3c, rep.G3c, sm_c, 85)**2
        + piece(rep.Lf, s_cov, kf_cov, rep.Lf, rep.n3f, rep.G3f, sm_f, 232)**2 + 2*piece(rep.Lf, s_cov, kf_cov, rep.Lf, rep.n3f, rep.G3f, sm_f, 120)**2).sqrt())
print('closure with literals (0.103, 0.0498, 0.0567): cone', [up(x) for x in cone], ' far', [up(x) for x in far])
lits = dict(cone=(0.103, 0.0708, 0.0738), far=(0.0876, 0.1316, 0.1663))
for nm, vals, K in (('cone', cone, 0.18), ('far', far, 0.3)):
    for v, l, thr in zip(vals, lits[nm], (0.25, K, K)):
        assert up(v) <= l < thr, (nm, up(v), l, thr)
print('proposed output literals', lits, ' margins cone', [0.25/0.103, 0.18/0.0708, 0.18/0.0738], ' far', [0.25/0.0876, 0.3/0.1316, 0.3/0.1663])
# room: how far may the three strip literals be raised (one at a time, the others at the proposal) before a threshold is met
print('room: sS may go to 0.25 (x%.2f); kS to 0.18 (x%.2f); nS to sqrt(0.18^2 - pieces^2) = %.4f (x%.2f)' % (
    0.25/0.103, 0.18/0.0498, float(((A('0.18')**2 - (cone[2]**2 - nS**2)).sqrt()).lower()), float(((A('0.18')**2 - (cone[2]**2 - nS**2)).sqrt()/nS).lower())))
