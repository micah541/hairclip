#!/usr/bin/env python3
"""lambda_factor.py [cert]: a crude constant C with  Lam^{S3}[u_t - u_b]^(1/2) <= C Lam_e^(1/2)  (step4_proof_v4, Lemma "crude transfer of Lambda").
u_b, u_t: normal graphs over S1, in one frame p of the widened hull, of the base Gam and of Gam + e nu~; q = u_t - u_b.  At sigma let x = x_t(sigma).
Exact (sympy, below):  u' = a T, a = 1 - k u, T = tan d;  d' = a kap sec d - k;  u'', u''' are polynomials in (u, T, sec d, kap, kap_s), linear in kap_s.
|q| <= |e|(1 + sup|u_b'| sin d), |x_t - x_b| <= 1.01 sin d |e|, |d_t - d_b| <= |beta| + |k~||x_t - x_b|, beta = atan(e'/(1 - k~ e)).
Each |q^(j)| <= sum_i c_ji |e^(i)|, c per zone (unit length in x, maxima over neighbours), then weighted norms.
Cells of graph_factor.py (same code) for d, ku, shift, up to x = 60.3; the sign sigma < x on the inner ramp is certified separately.
usage: nice -n 19 python3 -I -B lambda_factor.py"""
import sys, os, json, hashlib, math, time
sys.dont_write_bytecode = True
sys.path.insert(0, '/home/claude/s1spec/step4/p2/t9h'); sys.path.insert(0, '/home/claude/s1spec/step3')
from flint import arb, acb, ctx
ctx.prec = 128
import basegeo, s1chart2
import hstail as HT
S4 = '/home/claude/s1spec/step4'; HERE = os.path.dirname(os.path.abspath(__file__))
SUMMARY = f'{S4}/p2/out/h1slab/summary.json'; AMP = f'{S4}/p2/v43/out/amp43.json'
NS = 16; NTC = 16; XEND = 60.3; XC = 6.0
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
    c = S.chart_ball(iv(x, xh)); cache.append((x, xh, c['G'], c['th'], U(c['k']), U(c['k1']), U(c['k2'])))
    x = xh
x = X13
while x < XMAX:
    xh = x + H_FAR
    c = S.far_chart(iv(x, xh), step=0.25)
    cache.append((x, xh, c['G'], c['th'], U(c['k']), U(c['k1']), U(c['k2'])))
    x = xh
c0 = cache[0]                                 # mirror of [0, H_IN] for x in [-H_IN, 0]: G -> conj G, theta -> -pi - theta
cache.insert(0, (-H_IN, 0.0, acb(c0[2].real, -c0[2].imag), -arb.pi() - c0[3], c0[4], c0[5], c0[6]))
KB_END = U(HT.profile_bounds(arb(XMAX) - s1chart2.T0 + 8 - arb(1e-6))[0])   # |k| beyond the cache (envelopes decreasing in sigma)
print(f'S1 cache: {len(cache)} intervals ({time.time() - t0:.0f}s); x13 = {X13:.6f}', flush=True)


def s1_hull(xl, xu):
    G = th = None; K = 0.0
    assert xl >= -H_IN and xu <= XMAX, (xl, xu)
    for (a, b, Gc, tc, kc, _1, _2) in cache:
        if b < xl or a > xu: continue
        G = Gc if G is None else acb(G.real.union(Gc.real), G.imag.union(Gc.imag)); th = tc if th is None else th.union(tc); K = max(K, kc)
    return G, th, K


def s1_kmax(xl, xu):
    lo, hi = xl, xu
    if lo < 0: hi = max(hi, -lo); lo = 0.0
    K = 0.0
    for (a, b, Gc, tc, kc, _1, _2) in cache:
        if b < lo or a > hi: continue
        K = max(K, kc)
    if hi > XMAX: K = max(K, KB_END)
    return K




import sympy as sp
# ---------- symbolic: u'', u''' as polynomials
_u, _T, _s, _K, _Ks, _k, _k1, _k2 = V = sp.symbols('u T s K Ks k k1 k2'); _a = 1 - _k * _u
def Dsig(f):
    dp = _a * _K * _s - _k
    return sp.expand(sp.diff(f, _u) * _a * _T + sp.diff(f, _T) * _s ** 2 * dp + sp.diff(f, _s) * _s * _T * dp + sp.diff(f, _K) * _Ks * _a * _s + sp.diff(f, _k) * _k1 + sp.diff(f, _k1) * _k2)
U1s = sp.expand(_a * _T); U2s = Dsig(U1s); U3s = Dsig(U2s)
def absval(f, B):
    """sum over monomials of |coeff| prod B^pow: a bound for |f| on the box |v| <= B[v]"""
    r = arb(0)
    for m, c in sp.Poly(f, *V).terms():
        t = arb(abs(sp.Rational(c).p)) / arb(sp.Rational(c).q)
        for v, p in zip(V, m):
            for _ in range(p): t *= B[v]
        r += t
    return arb(U(r))
P2 = sp.Poly(U2s, _K, _Ks); P3 = sp.Poly(U3s, _K, _Ks)
C2 = {m: c for m, c in P2.terms()}; C3 = {m: c for m, c in P3.terms()}
assert set(C2) == {(0, 0), (1, 0)} and set(C3) == {(0, 0), (1, 0), (2, 0), (0, 1)}
GR = {(n, m, v): sp.diff(c, v) for n, C in ((2, C2), (3, C3)) for m, c in C.items() for v in (_u, _T, _s)}

phip = lambda x: x * (1 + x * x) ** (-arb(1) / 3) / 3
NZ = 61; KEYS = ('U', 'd', 'k', 'k1', 'k2', 'K', 'K1', 'K2', 'hi', 'sh', 'e0', 'e1')
Z = [{k: 0.0 for k in KEYS} for _ in range(NZ)]; sgn = -1.0
def s1_jets(xl, xu):
    lo, hi = (0.0, max(xu, -xl)) if xl < 0 else (xl, xu); r = [0.0, 0.0, 0.0]
    for c in cache:
        if c[1] < lo or c[0] > hi: continue
        r = [max(r[i], c[4 + i]) for i in range(3)]
    return r
for jt in range(NTC):
    TC = arb(-1 + (2 * jt + 1) / NTC, 1.0 / NTC); g = basegeo.Geo(180, 64.0, TC); done = False; run = None; prev = None
    for i in range(len(g.els)):
        for j in range(NS):
            Sb = arb(-1 + (2 * j + 1) / NS, 1.0 / NS); q = g.at(i, Sb)
            xl, xu = float(q['x'].lower()), float(q['x'].upper())
            if xl > XEND: done = True; break
            e0, e1 = ebox(xl, xu); kt = abs(q['k0'])
            e0 = arb('1e-5') if xu <= 34.0 else e0; e1 = arb('1e-5') if xu <= 34.0 else e1
            beta = arb(0, U(e1 / (1 - kt * e0))); thc = q['th'] + beta; G1, th1, _ = s1_hull(xl, xu); eta = U(abs(thc - th1))
            if xu <= X13:
                qc = g.at(i, arb(Sb.mid())); cc = S.chart_ball(qc['x']); Dc = (qc['Gam'] - XCF) / LAM - cc['G']
                d0 = U(abs(Dc)) + U(e0 / LAM) * 1.5; Dp = U(abs(q['th'] - th1)) + U(abs(1 / LAM - 1)) + U((kt * e0 + e1) / LAM)
                delta = math.nextafter(d0 + U(abs(q['x'] - qc['x'])) * Dp, math.inf) * (1 + 1e-12)
            else:
                c_ = (q['Gam'] - XCF) / LAM; r_ = U(e0 / LAM); c_ = acb(c_.real + arb(0, r_), c_.imag + arb(0, r_)); delta = U(abs(c_ - G1))
            K = s1_kmax(xl - 2 * delta, xu + 2 * delta); ku = 3 * K * delta; d = eta + 2 * K * delta
            assert ku < 0.5 and d < 0.2, (xl, ku, d)
            cosd = arb(d).cos(); cdel = arb(U(e1 / (1 - kt * e0))).atan().cos()
            J = U((1 + kt * e0) / cdel); lo = (1 - kt * e0) * cosd / LAM / (1 + arb(ku)); hi = arb(J) / LAM / (1 - arb(ku)); dev = max(U(hi - 1), U(1 - lo))
            if xl >= XC:
                if run is None: run = 2 * delta; prev = xl
                run = math.nextafter(run + max(0.0, xu - prev) * dev, math.inf) * (1 + 1e-15); prev = max(prev, xu); sh = min(run, 2 * delta)
            else: sh = 2 * delta
            # sign of the foot displacement on the inner ramp: < (P - S1(x)), T1(x) > < 0 at the cell centre and its variation over the cell
            if xu >= 10.2 and xl <= 16.3:
                xm = arb(Sb.mid()); qc = g.at(i, xm)
                xq = qc['x']; xe = arb(xq.mid()); cc = S.chart(xe) if xu <= X13 else S.far_chart(xe, step=0.05)
                Dv = (qc['Gam'] - XCF) / LAM - cc['G']; tg = (Dv * (acb(0, -1) * cc['th']).exp()).real
                h = U(abs(q['x'] - xe)); kk = s1_jets(xl, xu)[0]
                # d/dx <G/lam - S1, T1> = cos(th - th1)/lam - 1 + k1 <G/lam - S1, nu1>;  the e-part adds |e'| + ... <= |e| k1 + |e'| terms, taken as |e| (1 + ..) at the point itself
                var = arb(h) * (abs(1 / LAM - 1) + arb(eta) ** 2 / 2 / LAM + arb(kk) * arb(delta)) + arb('2e-6') * arb(d)     # |e| <= 2e-6 on [10, 16.3] (Lemma 4b: <= 891 Ybar)
                sgn = max(sgn, float((tg + var).upper()))
            k3 = s1_jets(xl - 2 * delta, xu + 2 * delta)
            data = dict(U=3 * delta, d=d, k=k3[0], k1=k3[1], k2=k3[2], K=U(q['k0']), K1=U(q['k1']), K2=U(q['k2']), hi=U(hi), sh=sh, e0=U(e0), e1=U(e1))
            for z in range(max(0, int(xl)), min(NZ - 1, int(xu)) + 1):
                for k_ in KEYS: Z[z][k_] = max(Z[z][k_], data[k_])
        if done: break
    assert done
    print(jt, f'sup sign {sgn:.3e}, d {max(z["d"] for z in Z):.4g}, sh {max(z["sh"] for z in Z):.4g}, {time.time()-t0:.0f}s', flush=True)
assert sgn < 0
A_ = lambda v: arb(v)
eps, epsI, muL, muE = arb('1e-5'), arb('3e-5'), arb('0.08'), arb('0.036')
# norms in units of Y = Lam_e^(1/2)
s1n = (1 / eps.sqrt() + arb('1.0822') ** 2).sqrt(); Bn = 1 / eps.sqrt(); V0 = 1 / muE.sqrt(); V2 = V0 / epsI.sqrt(); V1 = arb('0.8072') * V0 + V2 / 2     # W1, B, V0, V2, V1
rho = lambda x: (-((1 + x * x).log() * arb(2) / 3).exp() / 4).exp()
Wm = lambda x: (1 + x * x) ** -2
r_in = max(U(Wm(iv(10.2 + 0.01 * i, 10.21 + 0.01 * i)) / rho(iv(10.2 + 0.01 * i, 10.21 + 0.01 * i))) for i in range(607)); sr = arb(r_in).sqrt()
E1in, E2in = sr * s1n, sr * Bn                       # ||e'||_W, ||e''||_W on [10.25, 16.25]
z1i, z2i = arb('2.1875') / 6, arb('7.53') / 36; z1o, z2o = arb('2.1875') / 3, arb('7.53') / 9
E3in = V2 + 2 * z1i * E2in + z2i * E1in
YB = arb('1.7e-12'); vsup = (2 * V1 * V2 / Wm(arb('16.25'))).sqrt(); E2pt = (vsup + z1i * arb('16351.2')) * YB        # sup zeta |e''| on [10.25, 16.25]
def coefs(z):
    n = [Z[i] for i in range(max(0, z - 1), min(NZ, z + 2))]; m = {k: A_(max(q[k] for q in n)) for k in KEYS}
    u, d, k, k1, k2, K, K1, K2, e0, e1 = (m[x] for x in ('U', 'd', 'k', 'k1', 'k2', 'K', 'K1', 'K2', 'e0', 'e1'))
    assert U(k * u) < 0.5 and U(k * e0) < 1e-4
    T, s, sd = d.tan(), 1 / d.cos(), (d + arb('1e-4')).sin(); ku = k * u
    dq = 1 + (1 + ku) * T * sd / (1 - ku); dx = sd / (1 - ku) * (1 + ku) / d.cos() * arb('1.0001')      # |q| <= dq |e|, |x_t - x_b| <= dx |e|
    one = arb('1.02')
    lin = lambda *c: [arb(U(arb(v))) for v in c] + [arb(0)] * (4 - len(c)); add = lambda *L: [sum(c, arb(0)) for c in zip(*L)]; mul = lambda a, L: [a * v for v in L]
    assert U(K * e0 + e1) < 2e-3
    dd = lin(K * dx, arb('1.001')); dT = mul(s * s, dd); ds_ = mul(s * T, dd); dU = lin(dq)
    E2 = max(E2pt, arb('0.01') / max(z - 1, 15), key=lambda v: float(v.mid())) if z >= 9 else None
    a1 = lin(K1, K)                                                             # |a'| for a = 1 - k~ e
    D0 = add(lin(0, 0, one), lin(one * (K1 * e1 + K * K), one * 2 * K * e1))    # kap_t(x) - k~(x)
    dK = add(D0, lin(K1 * dx))
    B = {_u: u, _T: T, _s: s, _K: K, _Ks: K1, _k: k, _k1: k1, _k2: k2}
    def dg(n_, m_): return add(mul(absval(GR[n_, m_, _u], B), dU), mul(absval(GR[n_, m_, _T], B), dT), mul(absval(GR[n_, m_, _s], B), ds_))
    q1 = add(mul(T * k, dU), mul(1 + ku, dT))
    q2 = add(dg(2, (0, 0)), mul(K, dg(2, (1, 0))), mul(absval(C2[1, 0], B), dK))
    if E2 is None: return [dU, q1, q2, None]
    J1 = add(mul(one, a1), lin(0, 0, one * e1))                                 # |J'| <= 1.02 (|a'| + e1 |e''|)
    al = K1 * e0 + K * e1                                                       # sup |a'|
    D1 = add(lin(0, 0, 0, one),
             mul(arb('1.05') * E2, add(mul(arb(4), a1), lin(0, 0, 3 * e1))),    # e'' (a/J^3)'
             mul(one, lin(K2 * e1, 2 * K1 * e1, K * e1 + al)), mul(arb('3.2') * al * e1, J1),      # [(k~' e + k~ e') e' / J^3]'
             mul(one * K, J1), mul(arb('2.1') * K1, lin(K, e1)))                # k~ (1/J)', k~' (1/J^2 - 1)
    D1 = mul(one, D1); dKs = add(D1, lin(K2 * dx))
    Kt = K + one * E2 + arb('1e-3') * K
    q3 = add(dg(3, (0, 0)), mul(K, dg(3, (1, 0))), mul(absval(C3[1, 0], B), dK), mul(K * K, dg(3, (2, 0))), mul(absval(C3[2, 0], B) * (K + Kt), dK),
             mul(K1, dg(3, (0, 1))), mul(absval(C3[0, 1], B), dKs))
    return [dU, q1, q2, q3]
CF = [coefs(z) for z in range(NZ)]
infl = arb('1.001')                                                             # unit changes by lam in (0.99999, 1): powers up to 3
sup = lambda j, i, zs: arb(max(U(CF[z][j][i]) for z in zs)) * infl
wr = arb(max(U((A_(Z[z]['sh']) * phip(arb(z + 1.1))).exp().sqrt() * A_(Z[z]['hi']).sqrt()) for z in range(35)))
wW = arb(max(U((1 + 2 * arb(z + 1) * Z[z]['sh'] / (1 + (arb(z) - 0.1) ** 2)) * A_(Z[z]['hi']).sqrt()) for z in range(10, NZ)))
# E part
Aq = arb('1.0049')
core = range(0, 32); strip = range(31, 35)
rs = arb(max(U(rho(iv(31.2 + 0.1 * i, 31.3 + 0.1 * i)) / Wm(iv(31.2 + 0.1 * i, 31.3 + 0.1 * i))) for i in range(32))).sqrt()
ce_s = arb('17000') * (rho(arb('31.2')) * arb('3.1')).sqrt()
Bq = wr * (sup(2, 2, core) * Bn + sup(2, 1, core) * s1n + sup(2, 0, core)) + arb('1.02') * (
     sup(2, 2, strip) * rs * V1 + (sup(2, 1, strip) + 2 * z1o * sup(1, 1, strip)) * rs * V0 + (sup(2, 0, strip) + 2 * z1o * sup(1, 0, strip) + z2o * sup(0, 0, strip)) * ce_s)
# E_I part
def Hs(x): return x + 2 * x ** 3 / 3 + x ** 5 / 5
def cee(z):                                                                     # c_e on x <= z + 1.1
    x = arb(z + 1.1); return arb('890.95') if z + 1.1 <= 16.25 else (arb('890.95') ** 2 + (Hs(x) - Hs(arb('16.25'))) / muE).sqrt()
def enorm(c, zs): return sum((c(z) ** 2 * cee(z) ** 2 * Wm(arb(z) - arb('0.1')) for z in zs), arb(0)).sqrt() * arb('1.01')
inn, out_, allz = range(10, 17), range(16, NZ), range(10, NZ); ro = range(56, NZ)
g_ = lambda j, i: (lambda z: CF[z][j][i] * infl)
V0q = wW * (enorm(g_(1, 0), allz) + sup(1, 1, inn) * E1in + sup(1, 1, out_) * V0)
V2q = wW * (enorm(g_(3, 0), allz) + sup(3, 1, inn) * E1in + sup(3, 1, out_) * V0 + sup(3, 2, inn) * E2in + sup(3, 2, out_) * V1 + sup(3, 3, inn) * E3in + sup(3, 3, out_) * V2
     + 2 * z1i * (enorm(g_(2, 0), inn) + sup(2, 1, inn) * E1in + sup(2, 2, inn) * E2in) + z2i * (enorm(g_(1, 0), inn) + sup(1, 1, inn) * E1in)
     + 2 * z1o * (enorm(g_(2, 0), ro) + sup(2, 1, ro) * V0 + sup(2, 2, ro) * V1) + z2o * (enorm(g_(1, 0), ro) + sup(1, 1, ro) * V0))
parts = dict(A=Aq, sqrt_eps_B=eps.sqrt() * Bq, sqrt_mu_V0=muL.sqrt() * V0q, sqrt_mu_epsI_V2=(muL * epsI).sqrt() * V2q)
C = arb(U(sum((v * v for v in parts.values()), arb(0)).sqrt()))
CW = '/home/claude/s1spec/step4/p2/v43/out/clam_wide_1e-10.json'; cw = json.load(open(CW))
Yb = arb('1e-12'); KK = arb(repr(cw['K'])) * (1 + arb(repr(cw['tail_t']))) * arb('1.0101')       # parameter part, with 1.01 of Lemma gf (1.0101: the products are upper bounds)
CLam = arb(U(C + KK)); tot = arb(repr(cw['sqrtLam_base_Wp'])) + CLam * Yb
out = dict(label='[cert]', sign_sigma_minus_x_inner_ramp=sgn, c={f'{j}{i}': dict(tip=(U(sup(j, i, core)) if j < 3 else None), inner=U(sup(j, i, inn)), outer=U(sup(j, i, out_))) for j in range(4) for i in range(j + 1)},
           sup_zeta_e2=U(E2pt), W_over_rho=r_in, norms=dict(W1=U(s1n), B=U(Bn), V0=U(V0), V1=U(V1), V2=U(V2), e1in=U(E1in), e2in=U(E2in), e3in=U(E3in)), weight_factors=[U(wr), U(wW)],
           parts={k: U(v) for k, v in parts.items()}, C_graph=U(C), C_param=U(KK), C_Lambda=U(CLam), err_at_1e12=U(CLam * Yb), sqrtLam_total=U(tot), margin_vs_5e8=float((arb('5e-8') / tot).lower()),
           Ybar_limit=float(((arb('5e-8') - arb(repr(cw['sqrtLam_base_Wp']))) / CLam).lower()), ok=bool(tot < arb('2.29e-8') and sgn < 0),
           zones={str(z): {k: Z[z][k] for k in KEYS} for z in (0, 5, 10, 16, 31, 45, 60)}, inputs={p: sha(p) for p in (SUMMARY, AMP, CW, os.path.abspath(__file__))}, args=dict(argv=sys.argv), cpu_s=time.time() - t0)
json.dump(out, open(os.path.join(HERE, 'lambda_factor.json'), 'w'), indent=1); print(json.dumps({k: v for k, v in out.items() if k not in ('inputs',)}, indent=1))
