"""clause rate: RD.OK (RateF.lean) with CellD.OK (RateQ.lean).  usage: rate TAG k[:q,q..] ...   Only the proposal (grid xi, nodal V, V1, V2 in floating point) comes from R_RATE's riccati; q weights chosen here."""
from base import *
import random, numpy as np
sys.path.insert(0, T + 'R_RATE/scripts')
from rate_own import riccati, DEFAULT
A1, A2, A3 = (.005, .005, .02, .02, 3., 1., .003), (.003, .003, .01, .01, 5., 2., .002), (.02, .015, .06, .04, 3., 1., .01)
LAD = [(1, .16, DEFAULT), (1, .1, A1), (1, .12, A3), (2, .14, DEFAULT), (2, .1, A1), (4, .14, DEFAULT), (4, .1, A2), (8, .14, DEFAULT), (8, .1, A2), (16, .14, DEFAULT), (16, .1, A2), (32, .14, DEFAULT), (32, .1, A2), (64, .1, A2), (128, .1, A2)]
FAC = [math.factorial(e) for e in range(12)]; random.seed(1)
class Fl:                                            # Slab.a0, a1, ar, me, mv, lp, SS at x = pi i / H
    def __init__(s, C, pr):
        s.K, s.M = len(C) - 1, len(C[0]); ctx.prec = 200; s.C = arb_mat(s.K + 1, s.M, [arb((v, -pr)) for r in C for v in r]); s.B = arb_mat(s.K + 1, s.M, [arb((abs(v), -pr)) for r in C for v in r]); s.first = True
    def time(s, sm, dl, H_):
        ctx.prec = 200; K, M = s.K, s.M; X = arb_poly([R(sm), R(dl)]); W = [arb_poly([1]), X]
        while len(W) <= K: W.append(2 * (X * W[-1]) - W[-2])
        c = [w.coeffs() + [arb(0)] * 2 for w in W]; r0 = arb_mat(1, K + 1, [x[0] for x in c]) * s.C; r1 = arb_mat(1, K + 1, [x[1] for x in c]) * s.C; rr = arb_mat(1, K + 1, [up(SUM(abs(y) for y in x[2:])) for x in c]) * s.B
        a0, a1, ar = [ok(r0[0, i]) for i in range(M)], [ok(r1[0, i]) for i in range(M)], [up(rr[0, i]) for i in range(M)]; ctx.prec = 120; a0 = [+x for x in a0]; a1 = [+x for x in a1]; s.a = (a0, a1, ar)
        P = [[arb(n) ** p for n in range(1, M + 1)] for p in range(10)]; lp = lambda v, p: up(SUM(abs(x) * y for x, y in zip(v, P[p])))
        s.l0 = [None] + [lp(a0, p + 6) for p in (1, 2, 3)]; s.l1 = [None] + [lp(a1, p + 2) for p in (1, 2, 3)]; s.lr = [None] + [lp(ar, p) for p in (1, 2, 3)]
        s.me = SUM(S2(x) * y for x, y in zip(a0, P[4])) / 2; s.mv = up(abs(SUM(x * z * y for x, z, y in zip(a0, a1, P[4]))) + SUM(S2(x) * y for x, y in zip(a1, P[4])) / 2 + SUM(((abs(x) + abs(z)) * r + r * r / 2) * y for x, z, r, y in zip(a0, a1, ar, P[4])))
        N = 2 * H_; s.H = H_; s.N = N
        def ss(v, p):                                # SS M v p (pi i/H), i = 0..H : Im( i^p e^{i n x} )
            Z = [acb(0)] * N; u = [acb(0, -1), acb(1), acb(0, 1), acb(-1)][p % 4]     # y = sum v n^p u e^{-inx} , real part: sin -> Re(i e^{-iy}) ; conj below
            u = [acb(0, 1), acb(1), acb(0, -1), acb(-1)][p % 4]
            for n in range(1, M + 1): Z[n % N] += u * (v[n - 1] * P[p][n - 1])
            y = acb.dft(Z); out = [ok(y[i].real) for i in range(H_ + 1)]
            if s.first:
                for i in (random.randrange(H_ + 1), random.randrange(H_ + 1)):
                    x = arb.pi() * i / H_; d = SUM(v[n - 1] * P[p][n - 1] * (x * n + arb.pi() * p / 2).sin() for n in range(1, M + 1)); assert (d - out[i]).contains(0), 'dft'
            return out
        s.u = [None] + [ss(a0, p) for p in range(1, 9)]; s.d = [None] + [ss(a1, p) for p in range(1, 5)]; s.first = False
        f = lambda v: np.array([float(x) for x in v]); s.fk = 1 + f(s.u[1]); s.fw = f(s.u[2]); s.fd = [f(s.u[p]) for p in range(2, 7)]; s.fq = s.fd[1]; s.fm = float(s.me); s.Kx = float(abs(s.fk).max())
def herm(a, b, u, v, e, f):
    c4 = (e + f - v + u) / 16; c2 = (v - u) / 4 - 2 * c4; c0 = (a + b) / 2 - c2 - c4; z = (u + v - b + a) / 2; c5 = ((f - e) / 2 - 3 * z) / 8; c3 = z / 2 - 2 * c5; c1 = (b - a) / 2 - c3 - c5
    return arb_poly([c0, c1, c2, c3, c4, c5])
def n1(p): return up(SUM(abs(x) for x in p.coeffs()))
def tl(p): return up(SUM(abs(x) for x in p.coeffs()[1:]))
def c0(p): c = p.coeffs(); return c[0] if c else arb(0)
def endok(V, s):
    a, b, c = (Q(float(V[i][j])) for i, j in ((1, 1), (1, 2), (2, 2))); return (0 < s * a and b * b <= a * c) or (a == 0 and b == 0 and c == 0)
R4 = range(4)
def RDok(S, mu, xi, V, V1, V2, q, stat):
    H_ = S.H; n = len(xi) - 1
    if not (H_ > 0 and xi[0] == 0 and xi[n] == H_ and all(xi[c] < xi[c + 1] and (xi[c] + xi[c + 1]) % 2 == 0 for c in range(n))): return 'grid'
    if not all(np.isfinite(x).all() for x in (V, V1, V2)) or not (V.shape == V1.shape == V2.shape == (n + 1, 4, 4)): return 'V'
    if not endok(V[0], -1): return 'left'
    if not endok(V[n], 1): return 'right'
    if not all(type(x) is float and math.isfinite(x) and x > 0 for x in q): return 'q'
    ctx.prec = 80; pi = arb.pi(); EE = R(Q(1024, 1023)); hf = R(Q(1, 2)); mu = R(mu); rat = [[R(q[l]) / R(q[i]) for l in R4] for i in R4]
    for c in range(n):
        r = (xi[c] + xi[c + 1]) // 2; hw = pi * (xi[c + 1] - xi[c]) / (2 * H_); h2 = hw * hw; ih = 1 / hw; pw = [arb(1)]
        for _ in range(6): pw.append(pw[-1] * hw)
        fp = lambda p: arb_poly([S.u[p + e][r] * pw[e] / FAC[e] for e in range(6)])
        fe = lambda p: up(S.l0[p] * pw[6] / 720 + (abs(S.d[p][r]) + abs(S.d[p + 1][r]) * hw + S.l1[p] * h2 / 2) + S.lr[p])
        pk, pw_, pq = 1 + fp(1), fp(2), fp(3); d0, d1, d2 = fe(1), fe(2), fe(3); P = [[None] * 4 for _ in R4]
        for i in R4:
            for j in range(i, 4): g = lambda Y, z: arb(float(Y[z][i][j])); P[i][j] = P[j][i] = herm(g(V, c), g(V, c + 1), hw * g(V1, c), hw * g(V1, c + 1), h2 * g(V2, c), h2 * g(V2, c + 1))
        pb = [P[1][0] - hf * (pk * pk), P[1][1], P[1][2] - pw_, P[1][3]]; nk, nw, nq = n1(pk), n1(pw_), n1(pq); nb = [n1(x) for x in pb]; eb = [d0 * (2 * nk + d0) / 2, arb(0), d1, arb(0)]; Z = arb_poly([]); pa = [[pk * P[i][2], P[i][0], P[i][3], Z] for i in R4]; nP2 = [n1(P[i][2]) for i in R4]
        pS = [[None] * 4 for _ in R4]; er = [[None] * 4 for _ in R4]
        for i in R4:
            for j in R4:
                x = ih * P[i][j].derivative() + EE * (pb[i] * pb[j]) + (pa[i][j] + pa[j][i]); e = EE * (eb[i] * nb[j] + nb[i] * eb[j] + eb[i] * eb[j]) + ((d0 * nP2[i] if j == 0 else 0) + (d0 * nP2[j] if i == 0 else 0))
                if i == j == 0: x = x + hf * (pw_ * pw_) + pk * pq + (S.me / 2 - mu); e = e + d1 * (nw + d1 / 2) + nk * d2 + nq * d0 + d0 * d2 + S.mv / 2
                pS[i][j] = x; er[i][j] = e
        mc = [[-((c0(pS[i][j]) + c0(pS[j][i])) / 2) for j in R4] for i in R4]; t = [[tl(pS[i][j]) for j in R4] for i in R4]; rd = [[(t[i][j] + t[j][i]) / 2 + (er[i][j] + er[j][i]) / 2 for j in R4] for i in R4]
        M = [[mc[i][j] - (SUM((rd[i][l] + rd[l][i]) * rat[i][l] for l in R4) / 2 if i == j else 0) for j in R4] for i in R4]
        diag = [abs(float(mc[i][i])) for i in R4]
        for e, nxt in ((1, 0), (0, 2), (2, 3), (3, None)):
            p = M[e][e]
            if not (p.is_finite() and p.lower() > 0): return ('pivot', e, c, p.str(5))
            z = (float(p) / stat['dg'][e], float(p.rad()) / float(p), float(p) / diag[e], e, round(float(r) / H_ * math.pi, 5)); 
            if z[0] < stat['w'][0]: stat['w'] = z
            stat['rel'] = max(stat['rel'], z[1]); stat['pd'] = min(stat['pd'], z[2])
            if nxt is not None: M = [[M[i][j] - M[i][e] * M[e][j] / p for j in R4] for i in R4]
    stat['cells'] += n; return None
def grid(K): return max(4096, 1 << math.ceil(math.log2(110 * K)))
def propose(S, mu, step, sl):
    g, V, D, bl = riccati(S, mu, step, sl)
    return None if g is None else (list(map(int, g)), V, D[0], D[1])
def piece(S, q, Qn, mu, st, lad=LAD):
    why = []; have = None
    for lv in range(st['lv'], len(lad)):
        sp, step, sl = lad[lv]; stat = dict(w=(9e9,), rel=0., pd=9e9, cells=0, dg=None); good = True; dl = Q(2, Qn) / (2 * sp)
        for r in range(sp):                          # DataF.dl, DataF.sm
            sm = (Q(2 * q, Qn) - 1) + (2 * r + 1) * dl; H_ = max(st['H'], grid(st['K']) * (1 if step >= .1 else 2) // 2)
            if have != (sm, dl, H_): S.time(sm, dl, H_); have = (sm, dl, H_)
            st['K'] = S.Kx; k = S.Kx; stat['dg'] = [sl[0] * k ** 4, sl[1] * k ** 2, sl[2] * k ** 3, sl[3] * k ** 3]; pr_ = propose(S, mu, step, sl)
            w = 'blowup' if pr_ is None else RDok(S, mu, *pr_, [1 / math.sqrt(x) for x in stat['dg']], stat)
            if w: why.append((lv, r, str(w)[:80])); good = False; break
        if good: return True, dict(lv=lv, sp=sp, w=stat['w'], rel=stat['rel'], pd=stat['pd'], cells=stat['cells']), why
    return False, None, why
def slab(k, only=None):
    t0 = time.time(); j, hj = rec(k); pr, C = cen(k, j); Qn = j['Q']; assert len(j['N']) == Qn; S = Fl(C, pr); del C; st = dict(lv=0, H=0, K=60.); S.time(Q(1, Qn) - 1, Q(1, Qn), 2048); st['K'] = S.Kx; rows = []; bad = []
    for q in (only if only else range(Qn)):
        mu = j['N'][q]['mu']; assert type(mu) is float; o, i, why = piece(S, q, Qn, mu, st)
        if not o and st['lv']: st['lv'] = 0; o, i, why = piece(S, q, Qn, mu, st)
        if not o: bad.append((q, why)); continue
        rows.append((i['w'][0], q, i)); st['lv'] = max(0, i['lv'] - 1) if q % 16 else 0
    rows.sort(key=lambda x: x[0]); lv = {}
    for x in rows: lv[x[2]['lv']] = lv.get(x[2]['lv'], 0) + 1
    return dict(k=k, only=only, ok=not bad and len(rows) == (len(only) if only else Qn), bad=bad, Q=Qn, cells=sum(x[2]['cells'] for x in rows), levels=lv, worst=rows[:3], maxrel=max([x[2]['rel'] for x in rows], default=None), minpd=min([x[2]['pd'] for x in rows], default=None), sha=hj, t=round(time.time() - t0, 1), rss=rss())
if __name__ == '__main__':
    out = T + f'R_P1FIN/out/rate_{sys.argv[1]}.jsonl'; have = {(r['k'], str(r['only'])) for r in map(json.loads, open(out)) if r['ok']} if os.path.exists(out) else set()
    for a in sys.argv[2:]:
        k, _, o = a.partition(':'); only = [int(x) for x in o.split(',')] if o else None
        if (int(k), str(only)) in have: continue
        r = slab(int(k), only); print(json.dumps(r), flush=True); open(out, 'a').write(json.dumps(r) + '\n')
