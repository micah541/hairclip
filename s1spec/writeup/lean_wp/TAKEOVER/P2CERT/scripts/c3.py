"""[cert] C3 residual of the base in the angle equation, whole slabs, x in [0, 1.9 l~] (zone by the reflection formula).
 n1 = |S1|_w, n2 = |phi' S1|_w, n3 = |rho''|_omega;  S1 = int_0^x rho.
usage: c3.py OUTFILE slabs... [--scale q] (negative test: the stored kappa DOFs' tau-derivative multiplied by q)"""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from quad import *
import slabc as SC, time
NEED = dict(n1=arb('4.6e-14'), n2=arb('1.25e-14'), n3=arb('2.7e-8'))
D2 = 24
def zeta(z): return 1 - z ** 3 * (10 - 15 * z + 6 * z * z)
def refl_mom(name, B, e, tb, J):
    """moments of the weight at x' = 2 l - x, x on element e (x' >= l > 16)"""
    x, h = B.x[e](tb), B.h[e](tb); f = WEIGHTS[name]
    return mom_piece(f, 2 * B.ell(tb) - x, -h, arb(-1), arb(1), 7, J)
def slab(i, scale=None, a0=None):
    """a0: start of the time interval (default: tau_a on slab 2, -1 otherwise)"""
    a0 = (TCA if i == 2 else arb(-1)) if a0 is None else a0; KT = 2 if a0 > 0 else 8
    B = base(i); D = B.D
    if scale is not None: B.Yd = [p * scale for p in B.Yd]
    st = st0(); core = []; zone = []; S1e = Z0
    x01 = B.ell * F(1, 10)
    for e in range(B.N):
        A = SC.std_element(B, e, st); S1 = T.BP.from_tp(S1e) + A['rt'].int_m1().tmul(A['hh'], D); S1e = S1.at(arb(1))
        core.append((bpmat(S1.mul(S1, D2)), bpmat(A['rkx'].mul(A['rkx'], D2))))
        inz = not bool((B.x[e + 1] - x01)(arb(0, 1)) < 0)
        zone.append((S1, A['th'], A['rkx'], A['kxx'], A['x']) if inz else None); st = nxt(A)
    Dd = B.elld - T.tmul(B.c, B.ell, D) + st['Qe']; the = st['the']; tep = the.derivative() * (2 / B.dt)
    zz = []
    for q in zone:
        if q is None: zz.append(None); continue
        S1, th, rkx, kxx, x = q; dl = T.BP.from_tp(B.ell) - x
        g = S1 + dl.tmul(tep * 2, D) - (T.BP.from_tp(the) - th).tmul(Dd * 2, D); r2 = rkx + kxx.tmul(Dd * 2, D)
        zz.append((bpmat(g.mul(g, D2)), bpmat(r2.mul(r2, D2))))
    best = {}
    for ip, (tb, lo, hi) in enumerate(pieces(KT, a0)):
        key = (KT, ip, str(a0))
        N = {k: Z0 for k in ('n1', 'n2', 'n3', 'z1', 'z2', 'z3')}
        for e in range(B.N):
            hh = loc(B.h[e] * F(1, 2), lo, hi); G, R = core[e]; J = max(G.ncols(), R.ncols())
            for k, nm, P in (('n1', 'w', G), ('n2', 'wp2', G), ('n3', 'w4', R)): N[k] = N[k] + T.tmul(ldot(P, moments(nm, B, e, tb, J), lo, hi, key), hh, 30)
            if zz[e] is None: continue
            G, R = zz[e]; J = G.ncols()
            for k, nm in (('z1', 'w'), ('z2', 'wp2')): N[k] = N[k] + T.tmul(ldot(G, refl_mom(nm, B, e, tb, J), lo, hi, key), hh, 30)
            # omega = W zeta^8 on s-cells: sup of the weight times the integral
            l = B.ell(tb); x, h = B.x[e](tb), B.h[e](tb); NS = 4; mv = [arb(0)] * R.ncols()
            for m in range(NS):
                a, b = arb(-1) + F(2 * m, NS), arb(-1) + F(2 * m + 2, NS); X = 2 * l - x - h * (1 + (a + b) / 2 + arb(0, 1) * F(1, NS)) / 2
                z = (X / l - F(102, 100)) / F(88, 100)
                if z.upper() < 0: ze = arb(1)
                elif z.lower() > 1: continue
                else: z0 = z.lower().max(arb(0)); ze = zeta(z0)                         # zeta is decreasing
                u = (sig(X) ** 4 * (-phi(X, 7)).exp()).upper() * ze.upper() ** 8
                mv = [v + u * (b ** (n + 1) - a ** (n + 1)) / (n + 1) for n, v in enumerate(mv)]
            N['z3'] = N['z3'] + T.tmul(ldot(R, mv, lo, hi, key), hh, 30)
        for a, b in (('n1', 'z1'), ('n2', 'z2'), ('n3', 'z3')): N[a] = N[a] + N[b]
        for k, p in N.items(): best[k] = amax(best.get(k), lsup(p))
    r = {k: v.sqrt() for k, v in best.items()}
    r['Dd'] = T.tsup_sub(Dd, -1, 1, 64); r['tep'] = T.tsup_sub(tep, -1, 1, 64); return r
if __name__ == '__main__':
    a = sys.argv[1:]; sc = None; wh = None
    if '--whole' in a: a.remove('--whole'); wh = arb(-1)
    if '--scale' in a: k = a.index('--scale'); sc = arb(a[k + 1]); a = a[:k] + a[k + 2:]
    f = a[0]; done = set(json.loads(l)['slab'] for l in open(f)) if os.path.exists(f) else set()
    for i in range(int(a[1]), int(a[2]) + 1):
        if i in done: continue
        t0 = time.time(); r = slab(i, sc, wh); d = dict(slab=i, **{k: up(v, 7) for k, v in r.items()}, ok={k: bool(r[k] <= NEED[k]) for k in NEED}); d['ok']['Dd'] = bool(r['Dd'] <= arb('2e-15')); d['ok']['tep'] = bool(r['tep'] <= arb('1.2e-15'))
        open(f, 'a').write(json.dumps(d) + '\n'); print(json.dumps(d), round(time.time() - t0, 1), 's', flush=True)
