"""rate_f.py OUT [--slabs a-b,c]: the clause `rate` of DataF.OK: RD.OK (L/P1F/RateF.lean) for every time cell of every piece of run1.
All quantities by the names of the Lean text: Wk, t2, a0, a1, ar, lp, fe, fp, me, mv (Slab), herm, Pc, cell (RD), pb, pa, pS, eb, er, mc, rd (CellD), low, schur, Piv (RateQ).
Free data chosen here in floating point (exact doubles afterwards): the grid xi, nodal values V, V1, V2 (R_RATE's float Riccati solver `riccati`, no trust needed), weights q = 1/sqrt(slack)."""
import time, resource
import numpy as np
from fcore import *
sys.path.insert(0, T + 'R_RATE/scripts')
from rate_own import riccati, DEFAULT
CODE = sha(rd(os.path.abspath(__file__)) + rd(T + 'P1FIN/scripts/fcore.py') + rd(T + 'R_RATE/scripts/rate_own.py'))
TIGHT, FINE, BIG = (.005, .005, .02, .02, 3., 1., .003), (.003, .003, .01, .01, 5., 2., .002), (.02, .015, .06, .04, 3., 1., .01)
LAD = [(1, .16, DEFAULT), (1, .1, TIGHT), (1, .12, BIG), (2, .14, DEFAULT), (2, .1, TIGHT), (4, .14, DEFAULT), (4, .1, FINE), (8, .14, DEFAULT), (8, .1, FINE),
       (16, .14, DEFAULT), (16, .1, FINE), (32, .14, DEFAULT), (32, .1, FINE), (64, .14, DEFAULT), (64, .1, FINE), (128, .1, FINE)]
IJ = [(i, j) for i in range(4) for j in range(i, 4)]
U = lambda x: F(arb(F(x).abs_upper()))
FA = [math.factorial(e) for e in range(10)]

class Slab:
    def __init__(s, CI, pr):
        s.K, s.M = len(CI) - 1, len(CI[0]); ctx.prec = 160
        s.C = arb_mat(s.K + 1, s.M, [arb((int(v), -pr)) for r in CI for v in r]); s.aC = arb_mat(s.K + 1, s.M, [abs(x) for x in s.C.entries()])
    def cell(s, sm, dl, N):
        """time cell sm + dl u; fields on x_r = pi r/H, H = N/2"""
        ctx.prec = 160; K, M = s.K, s.M; X = arb_poly([A(sm), A(dl)]); W = [arb_poly([1]), X]
        for k in range(2, K + 1): W.append(2 * X * W[-1] - W[-2])
        co = [w.coeffs() for w in W]; g = lambda c, e: c[e] if e < len(c) else arb(0)
        a = arb_mat(2, K + 1, [g(co[k], e) for e in (0, 1) for k in range(K + 1)]) * s.C
        ar = arb_mat(1, K + 1, [sum((abs(x) for x in co[k][2:]), arb(0)) for k in range(K + 1)]) * s.aC
        ctx.prec = 110
        a0, a1, ar = [F(+a[0, n]) for n in range(M)], [F(+a[1, n]) for n in range(M)], [U(ar[0, n]) for n in range(M)]
        pw = [[arb(n) ** p for n in range(1, M + 1)] for p in range(10)]; lp = lambda v, p: U(sum((abs(x) * y for x, y in zip(v, pw[p])), arb(0)))
        def vals(v, p):
            Z = [acb(0)] * N; ph = (acb(0, 1), acb(1), acb(0, -1), acb(-1))[p % 4]           # Re(ph e^{-iy}) = sin(y + p pi/2)
            for n in range(M): Z[(n + 1) % N] += ph * (v[n] * pw[p][n])
            return [F(z.real) for z in acb.dft(Z)[:N // 2 + 1]]
        d4 = lambda u, v: F(sum((x * y * z for x, y, z in zip(u, v, pw[4])), arb(0)))
        s.me = d4(a0, a0) / 2; s.mv = U(abs(d4(a0, a1)) + d4(a1, a1) / 2 + sum((((abs(x) + abs(y)) * z + z * z / 2) * w for x, y, z, w in zip(a0, a1, ar, pw[4])), arb(0)))
        s.l0 = {p: lp(a0, p + 6) for p in (1, 2, 3)}; s.l1 = {p: lp(a1, p + 2) for p in (1, 2, 3)}; s.lr = {p: lp(ar, p) for p in (1, 2, 3)}
        ctx.prec = 96; s.F = {p: vals(a0, p) for p in range(1, 9)}; s.G = {p: vals(a1, p) for p in range(1, 5)}
        f = lambda v: np.array([float(y.mid()) for y in v]); s.N = N
        s.fk = 1 + f(s.F[1]); s.fw = f(s.F[2]); s.fd = [f(s.F[p]) for p in range(2, 7)]; s.fq = s.fd[1]; s.fm = float(s.me.mid()); s.Kx = float(abs(s.fk).max())

def pn(p):
    c = p.coeffs(); return (c[0] if c else arb(0)), U(sum((abs(x) for x in c[1:]), arb(0)))
EE = Fr(1024, 1023)
def endok(V, sg):
    a, b, c = (arb(float(V[i][j])) for i, j in ((1, 1), (1, 2), (2, 2))); return (lt(0, sg * a) and le(b * b, a * c)) or (float(V[1][1]) == float(V[1][2]) == float(V[2][2]) == 0)
def certify(S, mu, g, Ps, Ds, sl):
    Ds, D2 = Ds; ctx.prec = 64; H = S.N // 2; pi = arb.pi(); E = A(EE); mu = arb(mu); half = arb(1) / 2; Kx = S.Kx
    if not (g[0] == 0 and g[-1] == H and all(b > a and (b - a) % 2 == 0 for a, b in zip(g, g[1:]))): return False, 'grid'
    if not (np.isfinite(Ps).all() and np.isfinite(Ds).all() and np.isfinite(D2).all()): return False, 'not finite'
    if not endok(Ps[0], -1): return False, 'left'
    if not endok(Ps[-1], 1): return False, 'right'
    dg = [sl[0] * Kx ** 4, sl[1] * Kx ** 2, sl[2] * Kx ** 3, sl[3] * Kx ** 3]; q = [1 / math.sqrt(x) for x in dg]; qr = [[arb(q[l]) / arb(q[i]) for l in range(4)] for i in range(4)]
    worst = 9e9; cache = {}; F_, G = S.F, S.G
    for c in range(len(g) - 1):
        r = (g[c] + g[c + 1]) // 2; m = (g[c + 1] - g[c]) // 2
        if m not in cache: hh = pi * m / H; cache[m] = (hh, 1 / hh, [hh ** e for e in range(7)])
        hh, ih, hp = cache[m]
        fp = lambda p: [F_[p + e][r] * hp[e] / FA[e] for e in range(6)]
        fe = lambda p: U(S.l0[p] * hp[6] / 720 + (abs(G[p][r]) + abs(G[p + 1][r]) * hh + S.l1[p] * hp[2] / 2) + S.lr[p])
        k = fp(1); k[0] = 1 + k[0]; pk, pw_, pq = arb_poly(k), arb_poly(fp(2)), arb_poly(fp(3)); d0, d1, d2 = fe(1), fe(2), fe(3)
        P = [[None] * 4 for _ in range(4)]; dP = [[None] * 4 for _ in range(4)]
        for i, j in IJ:                                                            # herm
            a, b = arb(float(Ps[c][i][j])), arb(float(Ps[c + 1][i][j])); u, v = hh * float(Ds[c][i][j]), hh * float(Ds[c + 1][i][j]); e, f = hp[2] * float(D2[c][i][j]), hp[2] * float(D2[c + 1][i][j])
            c4 = (e + f - v + u) / 16; c2 = (v - u) / 4 - 2 * c4; c0 = (a + b) / 2 - c2 - c4; z = (u + v - b + a) / 2; c5 = ((f - e) / 2 - 3 * z) / 8; c3 = z / 2 - 2 * c5; c1 = (b - a) / 2 - c3 - c5
            P[i][j] = P[j][i] = arb_poly([c0, c1, c2, c3, c4, c5]); dP[i][j] = arb_poly([c1 * ih, 2 * c2 * ih, 3 * c3 * ih, 4 * c4 * ih, 5 * c5 * ih])
        n1 = lambda p: U(sum((abs(x) for x in p.coeffs()), arb(0)))
        pb = [P[1][0] - half * (pk * pk), P[1][1], P[1][2] - pw_, P[1][3]]; nb = [n1(x) for x in pb]; nk, nw, nq = n1(pk), n1(pw_), n1(pq); n2 = [n1(P[i][2]) for i in range(4)]
        eb = [d0 * (2 * nk + d0) / 2, arb(0), d1, arb(0)]; kP = [pk * P[i][2] for i in range(4)]; Z = arb_poly([0])
        pa = lambda i, j: kP[i] if j == 0 else P[i][0] if j == 1 else P[i][3] if j == 2 else Z
        mc = [[None] * 4 for _ in range(4)]; rd_ = [[None] * 4 for _ in range(4)]
        for i, j in IJ:                                                            # pS, er symmetric in i, j (as polynomials / numbers)
            s = dP[i][j] + E * (pb[i] * pb[j]) + (pa(i, j) + pa(j, i)); e = E * (eb[i] * nb[j] + nb[i] * eb[j] + eb[i] * eb[j])
            if j == 0: e += d0 * n2[i]
            if i == 0: e += d0 * n2[j]
            if i == 0 and j == 0:
                s = s + half * (pw_ * pw_) + pk * pq + (S.me / 2 - mu); e += d1 * (nw + d1 / 2) + nk * d2 + nq * d0 + d0 * d2 + S.mv / 2
            z0, tl = pn(s); mc[i][j] = mc[j][i] = -z0; rd_[i][j] = rd_[j][i] = tl + e
        M_ = [[mc[i][j] - (sum((rd_[i][l] * qr[i][l] for l in range(4)), arb(0)) if i == j else 0) for j in range(4)] for i in range(4)]
        left = [1, 0, 2, 3]
        while left:                                                                # Piv: pivots 1, 0, 2, 3
            e = left.pop(0); p = M_[e][e]
            if not (p.is_finite() and p > 0): return False, ('pivot', e, c, r * math.pi / H, str(p))
            worst = min(worst, float(p.lower()) / dg[e])
            for i in left:
                for j in left: M_[i][j] = M_[i][j] - M_[i][e] * M_[e][j] / p
    return True, dict(cells=len(g) - 1, worst=worst)

def grid_N(K): return max(4096, 1 << math.ceil(math.log2(110 * K)))
def piece(S, q, Q, mu, st):
    why = []; ck = None
    for lv, (sp, step, sl) in enumerate(LAD):
        if lv < st['lv']: continue
        w = 9e9; cells = 0
        for r in range(sp):
            dl = Fr(1, Q * sp); sm = Fr(2 * q, Q) - 1 + (2 * r + 1) * dl; N = max(st['N'], grid_N(st['K']) * (1 if step >= .1 else 2))      # DataF.dl, DataF.sm
            if ck != (sm, dl, N): S.cell(sm, dl, N); ck = (sm, dl, N)
            st['K'] = S.Kx; g, P, D, bl = riccati(S, mu, step, sl)
            res = (False, 'float blow-up %.4f' % bl) if g is None else certify(S, mu, g, P, D, sl)
            if not res[0]: why.append((lv, r, str(res[1]))); break
            cells += res[1]['cells']; w = min(w, res[1]['worst'])
        else: return True, dict(level=lv, cells=cells, worst=w, sp=sp)
    return False, why
def slab(k, only=None):
    t0 = time.time(); j, js = load(k); pr, CI = centre(k, j); Q = int(j['Q']); mus = [x['mu'] for x in j['N']]; bad = []
    if len(mus) != Q or not all(type(m) is float and math.isfinite(m) for m in mus): bad.append('mu')
    S = Slab(CI, pr); del CI; st = dict(lv=0, N=0, K=60.); S.cell(Fr(1, Q) - 1, Fr(1, Q), 4096); st['K'] = S.Kx; lev = {}; cells = 0; w = 9e9; tried = 0
    for q in (range(Q) if only is None else only):
        ok, info = piece(S, q, Q, mus[q], st)
        if not ok and st['lv']: st['lv'] = 0; ok, info = piece(S, q, Q, mus[q], st)
        if not ok: bad.append(dict(q=q, why=info)); break
        tried += 1; lev[info['level']] = lev.get(info['level'], 0) + 1; cells += info['cells']; w = min(w, info['worst']); st['lv'] = max(0, info['level'] - 1) if q % 16 else 0
    return dict(k=k, ok=not bad and only is None and tried == Q, bad=bad, json_sha=js, code=CODE, Q=Q, passed=tried, levels=lev, cells=cells, worst=w, K=round(S.Kx, 2), t=round(time.time() - t0, 1),
                rss=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss // 1024)
if __name__ == '__main__':
    out = sys.argv[1]; n = 0
    while os.path.exists(f'{RUN}/s_{n:05d}.json'): n += 1
    L = list(range(n)); have = {}
    if '--slabs' in sys.argv: L = [x for t in sys.argv[sys.argv.index('--slabs') + 1].split(',') for x in range(int(t.split('-')[0]), int(t.split('-')[-1]) + 1)]
    only = [int(x) for x in sys.argv[sys.argv.index('--sub') + 1].split(',')] if '--sub' in sys.argv else None
    if os.path.exists(out):
        for l in open(out):
            r = json.loads(l)
            if r['ok'] and r['code'] == CODE: have[r['k']] = r['json_sha']
    for k in L:
        if have.get(k) == load(k)[1]: continue
        r = slab(k, only); print(json.dumps(r)[:1500], flush=True)
        if only is None: open(out, 'a').write(json.dumps(r) + '\n')
        if r['ok']: have[k] = r['json_sha']
    if only is None:
        s = dict(all_ok=all(have.get(k) == load(k)[1] for k in range(n)), slabs=n, passed=len(have), code=CODE); json.dump(s, open(out.replace('.jsonl', '_summary.json'), 'w'), indent=1); print(json.dumps(s))
