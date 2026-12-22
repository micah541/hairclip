#!/usr/bin/env python3
"""graph_factor.py [cert]: the factor in |F_t,j(p) - F_b,j(p)| <= Cg (||chi e||_rho + ||(1 - chi) e||_rho) ||f_j||_rho  (step4_proof_v4, Lemma "graph factor").
For s in [0,1] let G_s = Gam + s e nu~ (in the step-3 frame, divided by lam), u_s its graph over S1.  Exact (sym44.py):
   d/ds u_s(sigma) = e(x) cos(del_s)/cos(d_s) / lam,   dsigma/dx = J_s cos(d_s)/(lam (1 - k u_s)),   J_s = (1 - s k~ e)/cos(del_s),  tan(del_s) = s e'/(1 - s k~ e),
with sigma = X(x) the S1-foot of G_s(x) and d_s the angle of G_s against S1 at the foot.  Hence u_t - u_b = int_0^1 e(x_s(sigma)) m_s ds and
   ||chi (u_t-u_b)||_rho <= sup [ m sqrt( rho(sigma)/rho(x) dsigma/dx ) ] ||e||_{rho,[0,X*]}  (rho(sigma)/rho(x) <= exp(phi' |sigma - x|)).
The cell data (delta, eta, K) are those of fix14_interface/GS_tau1.py (code copied, boxes contain s e for s in [0,1]); shift |sigma - x| <= 2 delta on every cell,
and beyond x = XC also <= shift(XC) + int (|dsigma/dx - 1|).   usage: nice -n 19 python3 -I -B graph_factor.py"""
import sys, os, json, hashlib, math, time
sys.dont_write_bytecode = True
sys.path.insert(0, '/home/claude/s1spec/step4/p2/t9h'); sys.path.insert(0, '/home/claude/s1spec/step3')
from flint import arb, acb, ctx
ctx.prec = 128
import basegeo, s1chart2
import hstail as HT
S4 = '/home/claude/s1spec/step4'; HERE = os.path.dirname(os.path.abspath(__file__))
SUMMARY = f'{S4}/p2/out/h1slab/summary.json'; AMP = f'{S4}/p2/v43/out/amp43.json'
NS = 16; NTC = 16; XEND = 34.6; XC = 6.0
UP = lambda v: math.nextafter(float(abs(v).upper()), math.inf); U = UP
sha = lambda p: hashlib.sha256(open(p, 'rb').read()).hexdigest()
def iv(lo, hi): return arb(lo).union(arb(hi))
t0 = time.time()
PH = json.load(open(SUMMARY))['P_hull']
XCF = iv(PH['xc'][0] - 1e-9, PH['xc'][1] + 1e-9); LAM = iv(PH['lam'][0] - 1e-9, PH['lam'][1] + 1e-9)
amp = json.load(open(AMP))['v43'] if 'per_slab' not in json.load(open(AMP)) else json.load(open(AMP)); i180 = amp['slabs'].index(180)
YB = arb('1.7e-12'); SF0 = arb(repr(amp['per_slab']['0']['aF'][i180])) * YB + arb(repr(amp['per_slab']['0']['bF'][i180]))
CE = arb('1.6031e4'); X0 = arb('2.2490776515'); YCORE = 28.0 + 2.2490776515
def ebox(xl, xu):
    """(|e| bound, |e'| bound) on base arclength [xl, xu]"""
    e0, e1 = arb('1e-5'), arb('1e-5')
    if xu >= YCORE and xu > 34.25:
        yu = arb(xu) - X0
        Ef = arb('1.7') * (CE * YB + SF0 * (yu * yu * yu / 84).sqrt())
        e0 = arb(max(U(Ef), U(e0))); e1 = arb('1.5e-3')
    elif xu >= YCORE:                       # y >= 28 but still x <= 34.25: both boxes hold; take the larger (conservative)
        yu = arb(xu) - X0
        Ef = arb('1.7') * (CE * YB + SF0 * (yu * yu * yu / 84).sqrt())
        e0 = arb(max(U(Ef), U(e0))); e1 = arb('1.5e-3')
    return e0, e1


# ---------------- S1 hull cache
S = s1chart2.S1(); X13 = float((s1chart2.T0 + 5).lower()) - 1e-6
H_IN = 1.0 / 64; H_FAR = 1.0 / 8; XMAX = 80.0
cache = []                                   # (xlo, xhi, G (acb hull), th (arb hull), |k| upper)
x = 0.0
while x < X13 - 1e-12:
    xh = min(x + H_IN, X13)
    c = S.chart_ball(iv(x, xh)); cache.append((x, xh, c['G'], c['th'], U(c['k'])))
    x = xh
x = X13
while x < XMAX:
    xh = x + H_FAR
    c = S.far_chart(iv(x, xh), step=0.25)
    cache.append((x, xh, c['G'], c['th'], U(c['k'])))
    x = xh
c0 = cache[0]                                 # mirror of [0, H_IN] for x in [-H_IN, 0]: G -> conj G, theta -> -pi - theta
cache.insert(0, (-H_IN, 0.0, acb(c0[2].real, -c0[2].imag), -arb.pi() - c0[3], c0[4]))
KB_END = U(HT.profile_bounds(arb(XMAX) - s1chart2.T0 + 8 - arb(1e-6))[0])   # |k| beyond the cache (envelopes decreasing in sigma)
print(f'S1 cache: {len(cache)} intervals ({time.time() - t0:.0f}s); x13 = {X13:.6f}', flush=True)


def s1_hull(xl, xu):
    G = th = None; K = 0.0
    assert xl >= -H_IN and xu <= XMAX, (xl, xu)
    for (a, b, Gc, tc, kc) in cache:
        if b < xl or a > xu: continue
        G = Gc if G is None else acb(G.real.union(Gc.real), G.imag.union(Gc.imag)); th = tc if th is None else th.union(tc); K = max(K, kc)
    return G, th, K


def s1_kmax(xl, xu):
    lo, hi = xl, xu
    if lo < 0: hi = max(hi, -lo); lo = 0.0
    K = 0.0
    for (a, b, Gc, tc, kc) in cache:
        if b < lo or a > hi: continue
        K = max(K, kc)
    if hi > XMAX: K = max(K, KB_END)
    return K



phip = lambda x: x * (1 + x * x) ** (-arb(1) / 3) / 3                    # phi' = |rho'/rho|, increasing in x >= 0
res = dict(Cg=0.0, Cg_in=0.0, Cg_out=0.0, shift_in=0.0, shift_end=0.0, ku=0.0, d=0.0, m=0.0, dsdx=0.0); at = None
for jt in range(NTC):
    TC = arb(-1 + (2 * jt + 1) / NTC, 1.0 / NTC); g = basegeo.Geo(180, 64.0, TC); done = False; run = None; prev = None
    for i in range(len(g.els)):
        for j in range(NS):
            Sb = arb(-1 + (2 * j + 1) / NS, 1.0 / NS); q = g.at(i, Sb)
            xl, xu = float(q['x'].lower()), float(q['x'].upper())
            if xl > XEND: done = True; break
            e0, e1 = ebox(xl, xu); kt = abs(q['k0'])
            e0 = arb('1e-5') if xu <= 34.0 else e0; e1 = arb('1e-5') if xu <= 34.0 else e1      # tip box (Lemma 4b) on x <= 34.249
            beta = arb(0, U(e1 / (1 - kt * e0))); thc = q['th'] + beta; G1, th1, _ = s1_hull(xl, xu); eta = U(abs(thc - th1))
            if xu <= X13:
                qc = g.at(i, arb(Sb.mid())); cc = S.chart_ball(qc['x']); Dc = (qc['Gam'] - XCF) / LAM - cc['G']
                d0 = U(abs(Dc)) + U(e0 / LAM) * 1.5; Dp = U(abs(q['th'] - th1)) + U(abs(1 / LAM - 1)) + U((kt * e0 + e1) / LAM)
                delta = math.nextafter(d0 + U(abs(q['x'] - qc['x'])) * Dp, math.inf) * (1 + 1e-12)
            else:
                c_ = (q['Gam'] - XCF) / LAM; r_ = U(e0 / LAM); c_ = acb(c_.real + arb(0, r_), c_.imag + arb(0, r_)); delta = U(abs(c_ - G1))
            K = s1_kmax(xl - 2 * delta, xu + 2 * delta); ku = 3 * K * delta; d = eta + 2 * K * delta
            assert ku < 0.5 and d < 0.2
            cosd = arb(d).cos(); cdel = arb(U(e1 / (1 - kt * e0))).atan().cos()
            m = arb(U(1 / cosd / LAM))
            J = U((1 + kt * e0) / cdel); lo = (1 - kt * e0) * cosd / LAM / (1 + arb(ku)); hi = arb(J) / LAM / (1 - arb(ku))
            dev = max(U(hi - 1), U(1 - lo))
            if xl >= XC:
                if run is None: run = 2 * delta; prev = xl
                run = math.nextafter(run + max(0.0, xu - prev) * dev, math.inf) * (1 + 1e-15); prev = max(prev, xu); sh = min(run, 2 * delta)
            else: sh = 2 * delta
            C = U(m * (arb(sh) * phip(arb(xu + sh))).exp().sqrt() * hi.sqrt())
            if C > res['Cg']: res['Cg'] = C; at = dict(x=[xl, xu], ku=ku, d=d, shift=sh, hi=U(hi))
            k_ = 'Cg_in' if xl < XC else 'Cg_out'; res[k_] = max(res[k_], C)
            if xl < XC: res['shift_in'] = max(res['shift_in'], sh)
            res['shift_end'] = max(res['shift_end'], sh); res['ku'] = max(res['ku'], ku); res['d'] = max(res['d'], d); res['m'] = max(res['m'], U(m)); res['dsdx'] = max(res['dsdx'], U(hi))
        if done: break
    assert done
    print(jt, {k: f'{v:.6g}' for k, v in res.items()}, at, f'{time.time()-t0:.0f}s', flush=True)
# the piece x > 34.249 reached by the foot map: chi(sigma) <= S(shift/3) there, |e| <= c_e(X) Lam^(1/2), c_e <= 1.7e4 on [34.249, 34.249 + shift]
XE = arb(32) - (s1chart2.T0 - 8); z = arb(res['shift_end']) / 3; chi = 35 * z ** 4; xm = XE + res['shift_end']
H = (xm + 2 * xm ** 3 / 3 + xm ** 5 / 5) - (arb('16.25') + 2 * arb('16.25') ** 3 / 3 + arb('16.25') ** 5 / 5); ce = (arb('890.95') ** 2 + H / arb("0.036")).sqrt()
rhoE = (-(1 + (XE - res['shift_end']) ** 2) ** (arb(2) / 3) / 4).exp(); extra = U(chi * ce * (rhoE * res['shift_end']).sqrt() * res['m'])
out = dict(label='[cert]', **res, worst_cell=at, extra_beyond_34249=extra, Cg_total=math.nextafter(res['Cg'] + extra, math.inf), ok=bool(res['Cg'] + extra < 1.01), x_end=XEND,
           inputs={p: sha(p) for p in (SUMMARY, AMP, os.path.abspath(__file__))}, cpu_s=time.time() - t0)
json.dump(out, open(os.path.join(HERE, 'graph_factor.json'), 'w'), indent=1); print(json.dumps(out, indent=1))
