"""fields.py OUT : all clauses of DataF.OK (L/P1F/Cert.lean) except rate, close, slope, evaluated from the Lean formulas on run1.  One line per slab, resumable.
Map: piece i = (slab k, q); t i = s0_k + q h_k/Q_k; S i = slab k; N i = record q with T = record T (0 for j >= 5), s (0 for j >= 5); w, lo, hi from the record; Nd i = 4 K_k."""
import time, resource
from fcore import *
CODE = sha(rd(os.path.abspath(__file__)) + rd(T + 'P1FIN/scripts/fcore.py'))
MULT = 4

# ---- Resid.lean
def rho_lean(a, b):
    """rho M a b m, m = 1..3M: kh, kw, kq, kd, kf by Laurent products"""
    M = len(a); kh = [a[n - 1] * n / 2 for n in range(1, M + 1)]; kw = [-(a[n - 1] * (n * n) / 2) for n in range(1, M + 1)]
    H = arb_poly(kh[::-1] + [arb(1)] + kh); W = arb_poly([-x for x in kw[::-1]] + [arb(0)] + kw)               # index m + M
    def co(p, n):
        v = p.coeffs(); return v + [arb(0)] * (n - len(v))
    ww = co(W * W, 4 * M + 1); hw = co(H * W, 4 * M + 1); o = 2 * M                                              # conv M M kw kw, conv M M kh kw
    kd = [(((-ww[o + m]) + (-ww[o - m])) / (2 * m) if m else arb(0)) - hw[o + m] for m in range(-2 * M, 2 * M + 1)]
    kf = co(H * arb_poly(kd), 6 * M + 1); o = 3 * M
    return [(b[m - 1] + a[m - 1] * m ** 4 if m <= M else arb(0)) - (kf[o + m] - kf[o - m]) for m in range(1, 3 * M + 1)]
def cheb(K, s):
    t = [arb(1), s]
    for k in range(2, K + 1): t.append(2 * s * t[-1] - t[-2])
    return t[:K + 1]
def Tnode(K, N, j):
    """T_k, T_k' at cos(j pi/N)"""
    c = lambda m: arb.cos_pi_fmpq(fmpq(m % (2 * N), N)); sn = lambda m: arb.sin_pi_fmpq(fmpq(m % (2 * N), N))
    if j == 0: d = [arb(k * k) for k in range(K + 1)]
    elif j == N: d = [arb((-1) ** (k + 1) * k * k) for k in range(K + 1)]
    else: d = [k * sn(k * j) / sn(j) for k in range(K + 1)]
    return [c(k * j) for k in range(K + 1)], d

def PT(Tv, m):
    """PT m s with Tv(n) = T_n(s)"""
    x = Tv(m + 1) / (m + 1) if m != -1 else arb(0); y = Tv(m - 1) / (m - 1) if m != 1 else arb(0)
    return (x - y) / 2
def arith(N, T5, h):
    """Step.lean, structure Arith, eps = 1/1024, a = t i, b = t (i+1), b - a = h exact"""
    e = arb(1) / 1024; pi = arb.pi(); g = lambda n: arb(N[n])
    for x in [N[k] for k in ('mu', 'r0', 'r3', 'L', 'Lam', 'A0', 'A1', 'Q0', 'Q1')] + T5 + N['s']:
        if not (type(x) in (int, float) and math.isfinite(x)): return ['number']
    if len(T5) != 5 or len(N['s']) != 5: return ['len']
    t = lambda j: arb(T5[j]) if j < 5 else arb(0); s = lambda j: arb(N['s'][j]) if j < 5 else arb(0); V = lambda j: t(j) + s(j + 1); dh = A(h); bad = []
    def ck(n, c):
        if not c: bad.append(n)
    mu, r0, r3, L, La, A0, A1, Q0, Q1 = map(g, ('mu', 'r0', 'r3', 'L', 'Lam', 'A0', 'A1', 'Q0', 'Q1'))
    ck('ab', h >= 0); ck('mu0', N['mu'] >= 0); ck('r00', N['r0'] >= 0); ck('r30', N['r3'] >= 0); ck('L0', N['L'] > 0); ck('Lam0', N['Lam'] > 0); ck('A00', N['A0'] >= 0); ck('Q00', N['Q1'] > 0)
    ck('s0', all(x >= 0 for x in N['s']))
    ck('small', le(pi * (t(0) * s(0)) + s(0) * s(0) / 2, e / 2))
    z = (t(0) + s(1)) * s(1) + 2 * t(1) * s(0)
    ck('growth', lt(((mu + z * z / (2 * e)) * dh).exp() * (A0 + r0 * dh), A1))
    ck('box', all(le(2 * La ** (2 * j + 1) * A1 * A1, s(j) * s(j)) for j in range(5)))
    ck('QLam', le(Q1, La ** 5 * A1)); ck('Q01', N['Q0'] < N['Q1']); ck('QL', lt(L ** 5 * A1, Q1)); ck('Qr', lt(2 * r3, L * L * Q1))
    cc = {1: (V(0) + t(0)) * t(4) + 6 * (t(1) * t(3)) + 4 * (t(2) * t(2)), 2: 6 * (V(0) * t(3)) + 6 * ((V(1) + t(1)) * t(2)) + 2 * pi * ((V(1) + t(1)) * t(3)),
          3: 4 * (V(0) * (V(2) + t(2))) + 6 * V(1) * V(1), 4: 6 * (V(0) * V(1)) + pi * V(1) * V(1), 5: V(0) * V(0)}
    ck('int', le(sum((cc[j] * L ** j for j in range(1, 6)), arb(0)), L ** 7 / 4)); return bad

def slab(k, prev, LD, beta, e, nmax):
    t0 = time.time(); bad = []; j, js = load(k); pr, CI = centre(k, j); K, M = j['K'], j['M']; s0, h, Q = fr(j['s0']), fr(j['h']), int(j['Q']); N = j['N']
    def ck(n, c):
        if not c: bad.append(n)
    ck('h', h > 0); ck('Q', Q == len(N) == len(j['Lsub']) and Q > 0)
    ctx.prec = max(pr + 150, 300); C = arb_mat(K + 1, M, [arb((int(v), -pr)) for r in CI for v in r]); T5 = [float(x) for x in j['T']]
    ab = [sum((abs(C[k_, n]) for k_ in range(K + 1)), arb(0)) for n in range(M)]
    for p in range(5): ck(f'T{p}', le((1 if p == 0 else 0) + sum((x * n ** (p + 1) for n, x in enumerate(ab, 1)), arb(0)), arb(T5[p])))
    B = arb_mat(K + 1, M, [C[k_, n] * (n + 1) ** 2 for k_ in range(K + 1) for n in range(M)]); G = B * B.transpose()
    ck('w2', le((arb.pi() / 2 * sum((abs(G[a, b]) for a in range(K + 1) for b in range(K + 1)), arb(0))).sqrt(), arb(j['w'])))
    # mean: h/4 sum G_kl (PP k l (tau b) - PP k l (tau a)), tau(t i) = 2 q/Q - 1
    def prim(q):
        s = A(Fr(2 * q, Q) - 1); tv = cheb(2 * K + 2, s); f = lambda n: tv[abs(n)]; pt = {m: PT(f, m) for m in range(-K, 2 * K + 1)}
        return sum((G[a, b] * (pt[a + b] + pt[a - b]) / 2 for a in range(K + 1) for b in range(K + 1)), arb(0))
    P = [prim(q) for q in range(Q + 1)]
    for q in range(Q):
        lo, hi = ballends(j['Lsub'][q]); v = F(A(h) / 4 * (P[q + 1] - P[q])); ck(f'mean{q}', le(A(lo), v) and le(v, A(hi)))
        b = arith(N[q], T5, h / Q)
        if b: bad.append([q, b])
        if q + 1 < Q: ck(f'jump{q}', N[q]['A1'] <= N[q + 1]['A0'] and N[q]['Q1'] <= N[q + 1]['Q0'])      # same slab: dl2 = 0
    # residual at the nodes
    Nd = MULT * K; r0 = min(x['r0'] for x in N); r3 = min(x['r3'] for x in N); ck('Nd', 3 * K < Nd); mx = [0., 0.]; lam = A(2 / h); f = arb.pi() / 2 * (arb(Nd) / (Nd - 3 * K))
    for a in range(0, Nd + 1, 8):
        idx = list(range(a, min(a + 8, Nd + 1))); TD = [Tnode(K, Nd, i) for i in idx]
        U = arb_mat([x[0] for x in TD]) * C; V = arb_mat([x[1] for x in TD]) * C
        for i in range(len(idx)):
            r = rho_lean([F(U[i, n]) for n in range(M)], [V[i, n] * lam for n in range(M)]); y = [sq(x) for x in r]
            v0 = F(f * sum(y, arb(0))); v3 = F(f * sum((z * m ** 6 for m, z in enumerate(y, 1)), arb(0)))
            if not le(v0, arb(r0) * arb(r0)): bad.append(f'r0 node {idx[i]}')
            if not le(v3, arb(r3) * arb(r3)): bad.append(f'r3 node {idx[i]}')
            mx = [max(mx[0], float(v0.sqrt()) / r0), max(mx[1], float(v3.sqrt()) / r3)]
    ctx.prec = 520; C = arb_mat(K + 1, M, [arb((int(v), -pr)) for r in CI for v in r]); o = arb_mat(2, K + 1, [arb((-1) ** x) for x in range(K + 1)] + [arb(1)] * (K + 1)) * C
    cA, cB = [o[0, n] for n in range(M)], [o[1, n] for n in range(M)]
    if k == 0:
        ck('t0', s0 == 0); g = gc(LD, beta); d0, d5 = dl2(g, cA, 0), dl2(g, cA, 5); ck('start0', le(d0 + 2 * A(e), arb(N[0]['A0']))); ck('start5', le(d5 + 64 * A(e), arb(N[0]['Q0'])))
    else:
        p, pcB = prev; ck('time', s0 == fr(p['s0']) + fr(p['h'])); d0, d5 = dl2(pcB, cA, 0), dl2(pcB, cA, 5)
        ck('jump0', le(arb(p['N'][-1]['A1']) + d0, arb(N[0]['A0']))); ck('jump5', le(arb(p['N'][-1]['Q1']) + d5, arb(N[0]['Q0'])))
    if k == nmax - 1:
        ck('tn', s0 + h == LD['sigma96_q']); l = lc96(LD); ck('last', all(le(dl1(cB, l, i) + arb(N[-1]['s'][i]), A(LD['e96'][i])) for i in range(5)))
    return dict(k=k, ok=not bad, bad=bad, json_sha=js, code=CODE, Q=Q, K=K, M=M, Nd=Nd, r_over=mx, start_or_jump=[float(d0), float(d5)], t=round(time.time() - t0, 1),
                rss=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss // 1024), (j, cB)

def lens(LD, n):
    ctx.prec = 300; hi = lo = arb(0); np_ = 0
    for k in range(n):
        j, _ = load(k); Q = int(j['Q']); w = arb(j['w']); dt = A(fr(j['h']) / Q)
        for q in range(Q):
            x = arb(j['N'][q]['Lam']) ** 2 * arb(j['N'][q]['A1']); dm = x * (2 * w + x) / arb.pi(); a, b = ballends(j['Lsub'][q]); hi += A(b) + dm * dt; lo += A(a) - dm * dt; np_ += 1
    return np_, dict(len_lo=le(A(LD['L96_lo_q']), A(LD['L0_q']) * (-F(hi)).exp()), len_hi=le(A(LD['L0_q']) * (-F(lo)).exp(), A(LD['L96_hi_q'])))

if __name__ == '__main__':
    out = sys.argv[1]; LD = lean(); beta, e = init(); n = 0
    while os.path.exists(f'{RUN}/s_{n:05d}.json'): n += 1
    have = {}
    if os.path.exists(out):
        for l in open(out):
            r = json.loads(l)
            if r.get('ok') and r['code'] == CODE: have[r['k']] = r
    prev = None
    for k in range(n):
        j, js = load(k)
        if k in have and have[k]['json_sha'] == js: prev = None; continue
        if k and prev is None:
            p, _ = load(k - 1); pr, CI = centre(k - 1, p); ctx.prec = 520
            prev = (p, [sum((arb((int(CI[a][m]), -pr)) for a in range(p['K'] + 1)), arb(0)) for m in range(p['M'])])
        r, prev = slab(k, prev, LD, beta, e, n); open(out, 'a').write(json.dumps(r) + '\n'); print(json.dumps(r), flush=True)
        if r['ok']: have[k] = r
    np_, L = lens(LD, n); s = dict(all_ok=len(have) == n and all(L.values()), slabs=n, passed=len(have), pieces=np_, code=CODE, **L); json.dump(s, open(out.replace('.jsonl', '_summary.json'), 'w'), indent=1); print(json.dumps(s))
