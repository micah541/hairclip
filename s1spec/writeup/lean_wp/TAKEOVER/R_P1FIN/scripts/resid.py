"""clauses Nd, r0, r3 (DataF.rs) from Resid.lean / Laur.lean.  usage: resid k k ... (Nd = MULT*K own choice 5K)"""
from base import *
import random
def lau(f, D): return [f(m) for m in range(-D, D + 1)]
class LP:                                            # coefficient family on [-D, D]
    def __init__(s, c, D): assert len(c) == 2 * D + 1; s.c, s.D = c, D
    def __getitem__(s, m): return s.c[m + s.D] if abs(m) <= s.D else arb(0)
def conv(a, b):                                      # Laur.conv A B a b on [-(A+B), A+B]
    p = (arb_poly(a.c) * arb_poly(b.c)).coeffs(); D = a.D + b.D; return LP(p + [arb(0)] * (2 * D + 1 - len(p)), D)
def rho(M, a, b):                                    # a, b indexed 1..M (a[0] unused)
    aa = lambda m: a[abs(m)] if abs(m) <= M else arb(0)
    kh = LP(lau(lambda m: arb(1) if m == 0 else aa(m) * abs(m) / 2, M), M); kw = LP(lau(lambda m: -(aa(m) * (m * abs(m)) / 2) if m else arb(0), M), M)
    c1 = conv(kw, kw); kq = lambda m: -c1[m]; c2 = conv(kh, kw)
    kd = LP(lau(lambda m: ((kq(m) + kq(-m)) / (2 * m) if m else arb(0)) - c2[m], 2 * M), 2 * M); kf = conv(kh, kd)
    return [(b[m] + a[m] * m ** 4 if m <= M else arb(0)) - (kf[m] - kf[-m]) for m in range(1, 3 * M + 1)]
def selftest():
    """(1) rho against the literal double sums in exact rationals; (2) against res 0 = u_s + u'''' + k0^2 k1 - k0 (int k1^2 - x mean) by exact term-by-term calculus at a point"""
    random.seed(11); M = 6; a = [Q(0)] + [Q(random.randint(-20, 20), 13) for _ in range(M)]; b = [Q(0)] + [Q(random.randint(-20, 20), 7) for _ in range(M)]; at = lambda n: a[n] if n <= M else Q(0)
    kh = lambda m: Q(1) if m == 0 else at(abs(m)) * abs(m) / 2; kw = lambda m: -(at(abs(m)) * m * abs(m) / 2); cv = lambda A, B, u, v, m: sum((u(j) * v(m - j) for j in range(-A, A + 1) if abs(m - j) <= B), Q(0))
    kq = lambda m: -cv(M, M, kw, kw, m); kd = lambda m: ((kq(m) + kq(-m)) / (2 * m) if m else 0) - cv(M, M, kh, kw, m); kf = lambda m: cv(M, 2 * M, kh, kd, m)
    ex = [(b[m] + a[m] * m ** 4 if m <= M else 0) - (kf(m) - kf(-m)) for m in range(1, 3 * M + 1)]; ctx.prec = 200; v = rho(M, [R(x) for x in a], [R(x) for x in b])
    assert all((x - R(y)).contains(0) and x.rad() < 1e-45 for x, y in zip(v, ex))
    x = R(Q(7, 5)); A = [R(t) for t in a]; k0 = 1 + SUM(A[n] * n * (x * n).cos() for n in range(1, M + 1)); k1 = -SUM(A[n] * n * n * (x * n).sin() for n in range(1, M + 1)); I = mm = arb(0)
    for n in range(1, M + 1):
        for m in range(1, M + 1):
            c = A[n] * n * n * A[m] * m * m / 2; I += c * ((x if n == m else (x * (n - m)).sin() / (n - m)) - (x * (n + m)).sin() / (n + m)); mm += c if n == m else 0
    res = SUM(R(b[n]) * (x * n).sin() + A[n] * n ** 4 * (x * n).sin() for n in range(1, M + 1)) + k0 * k0 * k1 - k0 * (I - x * mm)
    d = res - SUM(v[m - 1] * (x * m).sin() for m in range(1, 3 * M + 1)); assert d.contains(0) and d.rad() < 1e-40; print('selftest ok', flush=True)
def slab(k, MULT):
    t0 = time.time(); j, hj = rec(k); pr, C = cen(k, j); K, M = j['K'], j['M']; h = dy(j['h']); Nd = MULT * K; assert 3 * K < Nd; r0, r3 = min(x['r0'] for x in j['N']), min(x['r3'] for x in j['N']); ctx.prec = max(pr + 180, 330)
    Cm = arb_mat(K + 1, M, [arb((v, -pr)) for r in C for v in r]); f = arb.pi() / 2 * R(Q(Nd, Nd - 3 * K)); w = [0, 0]; bad = []
    for lo in range(0, Nd + 1, 8):
        nn = list(range(lo, min(lo + 8, Nd + 1))); t = []; d = []
        for nu in nn:
            s = arb.cos_pi_fmpq(fmpq(nu, Nd)); u0, u1, T_, D_ = arb(1), 2 * s, [arb(1), s], [arb(0), arb(1)]         # T by recursion, T_k' = k U_{k-1}
            for a in range(2, K + 1): T_.append(2 * s * T_[-1] - T_[-2]); D_.append(a * u1); u0, u1 = u1, 2 * s * u1 - u0
            t.append(T_[:K + 1]); d.append(D_[:K + 1])
        U = arb_mat(t) * Cm; V = arb_mat(d) * Cm; l = R(2 / h)
        for i, nu in enumerate(nn):
            y = [S2(x) for x in rho(M, [arb(0)] + [ok(U[i, n]) for n in range(M)], [arb(0)] + [ok(V[i, n] * l) for n in range(M)])]
            v0 = f * SUM(y); v3 = f * SUM(z * m ** 6 for m, z in enumerate(y, 1)); q0, q3 = v0 / S2(R(r0)), v3 / S2(R(r3))
            if not LE(v0, S2(R(r0))): bad.append((nu, 0))
            if not LE(v3, S2(R(r3))): bad.append((nu, 3))
            w = [max(w[0], float(q0.upper())), max(w[1], float(q3.upper()))]
    return dict(k=k, ok=not bad, bad=bad[:5], Nd=Nd, K=K, M=M, over=[math.sqrt(x) for x in w], sha=hj, t=round(time.time() - t0, 1), rss=rss())
if __name__ == '__main__':
    selftest(); out = T + 'R_P1FIN/out/resid.jsonl'; have = {(r['k'], r['Nd'] // r['K']) for r in map(json.loads, open(out))} if os.path.exists(out) else set()
    mult = int(sys.argv[1])
    for k in map(int, sys.argv[2:]):
        if (k, mult) in have: continue
        r = slab(k, mult); print(json.dumps(r), flush=True); open(out, 'a').write(json.dumps(r) + '\n')
