"""all clauses except r0, r3, rate, close, slope for all slabs, in exact integers/rationals where possible"""
from base import *
def dyi(v, pr): return arb((v, -pr))
def ends(C):                                         # cn at s = -1, +1 : integers / 2^pr
    M = len(C[0]); return [sum((-1) ** k * r[n] for k, r in enumerate(C)) for n in range(M)], [sum(r[n] for r in C) for n in range(M)]
def q2i(q, p):                                       # exact q * 2^p
    x = q * 2 ** p; assert x.denominator == 1; return x.numerator
def diffs(a, pa, b, pb):                             # exact ints at common power
    p = max(pa, pb); a = [x << (p - pa) for x in a]; b = [x << (p - pb) for x in b]; n = len(a) + len(b); a += [0] * (n - len(a)); b += [0] * (n - len(b)); return [x - y for x, y in zip(a, b)], p
def dl2(a, pa, b, pb, j): d, p = diffs(a, pa, b, pb); s = sum(x * x * n ** (2 * j) for n, x in enumerate(d, 1)); return ok((arb.pi() / 2 * arb((s, -2 * p))).sqrt()) if s else arb(0)
def dl1(a, pa, b, pb, j): d, p = diffs(a, pa, b, pb); return arb((sum(abs(x) * n ** j for n, x in enumerate(d, 1)), -p))
def nums(N, T5):
    for v in [N[k] for k in ('mu', 'r0', 'r3', 'L', 'Lam', 'A0', 'A1', 'Q0', 'Q1')] + list(N['s']) + list(T5): assert type(v) in (int, float) and math.isfinite(v)
    assert len(N['s']) == 5 and len(T5) == 5
def arith(N, T5, h):
    """Step.lean Arith (1/1024) with a, b replaced by b - a = h"""
    nums(N, T5); mu, r0, r3, L, La, A0, A1, Q0, Q1 = (R(N[k]) for k in ('mu', 'r0', 'r3', 'L', 'Lam', 'A0', 'A1', 'Q0', 'Q1'))
    s = lambda j: R(N['s'][j]) if j < 5 else arb(0)
    t = lambda j: R(T5[j]) if j < 5 else arb(0)
    V = lambda j: t(j) + s(j + 1); pi = arb.pi(); h = R(h); half = R(Q(1, 2)); eps = R(Q(1, 1024)); f = {}
    f['ab'] = LE(0, h); f['mu0'] = LE(0, mu); f['r00'] = LE(0, r0); f['L0'] = LT(0, L); f['Lam0'] = LT(0, La); f['A00'] = LE(0, A0); f['Q00'] = LT(0, Q1); f['s0'] = all(LE(0, s(j)) for j in range(6)); f['r30'] = LE(0, r3)
    f['small'] = LE(pi * (t(0) * s(0)) + s(0) * s(0) * half, eps * half)
    w = (t(0) + s(1)) * s(1) + 2 * t(1) * s(0); G = (mu + w * w / (2 * eps)) * h; lhs = G.exp() * (A0 + r0 * h); f['growth'] = LT(lhs, A1)
    p = lambda x, n: math.prod([x] * n, start=arb(1))
    f['box'] = all(LE(2 * p(La, 2 * j + 1) * A1 * A1, s(j) * s(j)) for j in range(5)); f['QLam'] = LE(Q1, p(La, 5) * A1); f['Q01'] = LT(Q0, Q1); f['QL'] = LT(p(L, 5) * A1, Q1); f['Qr'] = LT(2 * r3, L * L * Q1)
    c = [None, (V(0) + t(0)) * t(4) + 6 * (t(1) * t(3)) + 4 * (t(2) * t(2)), 6 * (V(0) * t(3)) + 6 * ((V(1) + t(1)) * t(2)) + 2 * pi * ((V(1) + t(1)) * t(3)), 4 * (V(0) * (V(2) + t(2))) + 6 * (V(1) * V(1)), 6 * (V(0) * V(1)) + pi * (V(1) * V(1)), V(0) * V(0)]
    I = SUM(c[j] * p(L, j) for j in range(1, 6)); f['int'] = LE(I, p(L, 7) / 4)
    rooms = dict(growth=float(A1 / lhs - 1), int=float(p(L, 7) / 4 / I), Qr=float(L * L * Q1 / (2 * r3)), small=float(eps * half / (pi * (t(0) * s(0)) + s(0) * s(0) * half)), QLam=float(p(La, 5) * A1 / Q1 - 1), box=min(float(s(j) * s(j) / (2 * p(La, 2 * j + 1) * A1 * A1)) for j in range(5)))
    return [k for k, v in f.items() if not v], rooms
def main():
    Ld = lean(); be, e = ini(); ctx.prec = 700; out = []; prev = None; lo = hi = arb(0); n = 0; W = {}
    assert Ld.lo <= be <= Ld.hi
    for k in range(NS):
        t0 = time.time(); j, hj = rec(k); pr, C = cen(k, j); K, M = j['K'], j['M']; s0, h, q_ = dy(j['s0']), dy(j['h']), j['Q']; N = j['N']; bad = []; ctx.prec = 400
        def ck(nm, c):
            if not c: bad.append(nm)
        ck('shape', type(q_) is int and q_ > 0 and len(N) == q_ == len(j['Lsub'])); ck('h_pos', h > 0)
        ab = [sum(abs(C[a][m]) for a in range(K + 1)) for m in range(M)]
        for p in range(5): ck(f'T{p}', LE(arb((sum(x * m ** (p + 1) for m, x in enumerate(ab, 1)), -pr)) + (1 if p == 0 else 0), R(j['T'][p])))
        B = arb_mat(K + 1, M, [arb((C[a][m] * (m + 1) ** 2, -pr)) for a in range(K + 1) for m in range(M)]); G = B * B.transpose()
        ck('w2', LE((arb.pi() / 2 * SUM(up(G[a, b]) for a in range(K + 1) for b in range(K + 1))).sqrt(), R(j['w']))); g = {}
        for a in range(K + 1):
            for b in range(K + 1):
                for m in (a + b, a - b): g[m] = g.get(m, arb(0)) + G[a, b] / 2
        def prim(s):                                 # sum G_kl PP k l s, T_n by FLINT
            s = R(s); tv = [s.chebyshev_t(i) for i in range(2 * K + 2)]; D = lambda i: tv[abs(i)] / i if i else arb(0)
            return SUM(c * (D(m + 1) - D(m - 1)) / 2 for m, c in g.items())
        P = [prim(Q(2 * q, q_) - 1) for q in range(q_ + 1)]; w = R(j['w'])
        for q in range(q_):
            m, me, r, re_ = map(int, j['Lsub'][q]); assert r >= 0; a, b = Q(m) * Q(2) ** me - Q(r) * Q(2) ** re_, Q(m) * Q(2) ** me + Q(r) * Q(2) ** re_
            I = ok(R(h) / 4 * (P[q + 1] - P[q])); ck(f'mean{q}', LE(a, I) and LE(I, b)); f, ro = arith(N[q], j['T'], h / q_)
            if f: bad.append((q, f))
            for x, y in ro.items(): W[x] = min(W.get(x, (9e99,)), (y, k, q))
            x = R(N[q]['Lam']) * R(N[q]['Lam']) * R(N[q]['A1']); dm = x * (2 * w + x) / arb.pi(); dt = R(h / q_); hi += R(b) + dm * dt; lo += R(a) - dm * dt; n += 1
            if q + 1 < q_: ck(f'j{q}', Q(N[q]['A1']) <= Q(N[q + 1]['A0']) and Q(N[q]['Q1']) <= Q(N[q + 1]['Q0']))
        cA, cB = ends(C); d = None
        if k == 0:
            ck('t0', s0 == 0); gc = lc(Ld.g, 7800); gc[2] += be; p = max(x.denominator for x in gc).bit_length() - 1; gi = [q2i(x, p) for x in gc[1:]]; d = [dl2(gi, p, cA, pr, i) for i in (0, 5)]
            ck('start0', LE(d[0] + 2 * R(e), R(N[0]['A0']))); ck('start5', LE(d[1] + 64 * R(e), R(N[0]['Q0'])))
        else:
            pj, pc, ppr, pe = prev; ck('time', pe == s0); d = [dl2(pc, ppr, cA, pr, i) for i in (0, 5)]
            ck('jump0', LE(R(pj['N'][-1]['A1']) + d[0], R(N[0]['A0']))); ck('jump5', LE(R(pj['N'][-1]['Q1']) + d[1], R(N[0]['Q0'])))
        la = None
        if k == NS - 1:
            ck('tn', s0 + h == Ld.s96); l = lc(Ld.m, 2800); p = max(x.denominator for x in l).bit_length() - 1; li = [q2i(x, p) for x in l[1:]]; la = []
            for i in range(5): v = dl1(cB, pr, li, p, i) + R(N[-1]['s'][i]); ck(f'last{i}', LE(v, Ld.e[i])); la.append(float(v / R(Ld.e[i])))
        prev = (j, cB, pr, s0 + h); r = dict(k=k, bad=bad, sha=hj, d=[float(x) for x in d], last=la, t=round(time.time() - t0, 1), rss=rss()); print(json.dumps(r), flush=True); out.append(r)
    a, b = R(Ld.L0) * (-hi).exp(), R(Ld.L0) * (-lo).exp(); s = dict(ok=not any(r['bad'] for r in out) and LE(Ld.Llo, a) and LE(b, Ld.Lhi), pieces=n, len=[LE(Ld.Llo, a), LE(b, Ld.Lhi)], len_room=[float(a - R(Ld.Llo)), float(R(Ld.Lhi) - b), float(R(Ld.Lhi - Ld.Llo))], tightest=W)
    print(json.dumps(s)); json.dump(dict(rows=out, **s), open(T + 'R_P1FIN/out/light.json', 'w'), indent=0)
main()
