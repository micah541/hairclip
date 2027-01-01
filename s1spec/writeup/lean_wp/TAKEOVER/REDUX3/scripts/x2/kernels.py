"""Fast forms of five definitions.  Each is used only if the exported definition has, up to names of bound variables, exactly the text written here (else the plain evaluation is used and reported).
Meaning of every text and of its fast form are the same finite sum; difftest() compares them on random data with the plain evaluation of the export."""
from ev import *
from flint import arb_mat
F1 = NS + 'P1F.'
TEXT = {
 F1 + 'conv': '(fun x0 Nat (fun x1 Nat (fun x2 (pi x3 Int Real) (fun x4 (pi x5 Int Real) (fun x6 Int (Finset.sum Int Real (Finset.Icc Int (Neg.neg Int (Nat.cast Int x0)) (Nat.cast Int x0)) (fun x7 Int (ite Real (Membership.mem Int (Finset Int) (Finset.Icc Int (Neg.neg Int (Nat.cast Int x1)) (Nat.cast Int x1)) (HSub.hSub Int Int Int x6 x7)) (HMul.hMul Real Real Real (@ x2 x7) (@ x4 (HSub.hSub Int Int Int x6 x7))) (num Real 0)))))))))',
 F1 + 'lc': '(fun x0 (List (Prod Nat (Prod Int Int))) (fun x1 Nat (List.sum Real (List.map (Prod Nat (Prod Int Int)) Real (fun x2 (Prod Nat (Prod Int Int)) (ite Real (Eq Nat (Prod.fst Nat (Prod Int Int) x2) x1) (%sC1.modeCoeff (Prod.fst Int Int (Prod.snd Nat (Prod Int Int) x2)) (Prod.snd Int Int (Prod.snd Nat (Prod Int Int) x2))) (num Real 0))) x0))))' % NS,
 F1 + 'SS': '(fun x0 Nat (fun x1 (pi x2 Nat Real) (fun x3 Nat (fun x4 Real (Finset.sum Nat Real (Finset.Icc Nat (num Nat 1) x0) (fun x5 Nat (HMul.hMul Real Real Real (HMul.hMul Real Real Real (@ x1 x5) (HPow.hPow Real Nat Real (Nat.cast Real x5) x3)) (Real.sin (HAdd.hAdd Real Real Real (HMul.hMul Real Real Real (Nat.cast Real x5) x4) (HMul.hMul Real Real Real (Nat.cast Real x3) (HDiv.hDiv Real Real Real Real.pi (num Real 2))))))))))))'}
_H = 'P1F.Slab.'
_S = '(Finset.sum Nat Real (Finset.range (HAdd.hAdd Nat Nat Nat (%sP1F.Slab.K x0) (num Nat 1))) ' % NS
TEXT[NS + _H + 'cn'] = '(fun x0 @@P1F.Slab (fun x1 Nat (fun x2 Real ~(fun x3 Nat (HMul.hMul Real Real Real (@@P1F.Slab.cf x0 x3 x1) (@@P1F.Tk x3 x2)))))))'
TEXT[NS + _H + 'cd'] = '(fun x0 @@P1F.Slab (fun x1 Nat (fun x2 Real ~(fun x3 Nat (HMul.hMul Real Real Real (HMul.hMul Real Real Real (@@P1F.Slab.cf x0 x3 x1) (@@P1F.Dk x3 x2)) (HDiv.hDiv Real Real Real (num Real 2) (Rat.cast Real (@@P1F.Slab.h x0)))))))))'
for _i in '01': TEXT[NS + _H + 'a' + _i] = '(fun x0 @@P1F.Slab (fun x1 Real (fun x2 Real (fun x3 Nat ~(fun x4 Nat (HMul.hMul Real Real Real (@@P1F.Slab.cf x0 x4 x3) (Polynomial.coeff Real (@@P1F.Wk x1 x2 x4) (num Nat %s)))))))))' % _i
for _n in ('cn', 'cd', 'a0', 'a1'): TEXT[NS + _H + _n] = TEXT[NS + _H + _n].replace('~', _S).replace('@@', NS)
TEXT[F1 + 'Slab.rh'] = '(fun x0 @@P1F.Slab (fun x1 Nat (fun x2 Real (@@P1F.rho (@@P1F.Slab.M x0) (fun x3 Nat (@@P1F.Slab.cn x0 x3 x2)) (fun x4 Nat (@@P1F.Slab.cd x0 x4 x2)) x1))))'.replace('@@', NS)
TEXT[F1 + 'rho'] = '(fun x0 Nat (fun x1 (pi x2 Nat Real) (fun x3 (pi x4 Nat Real) (fun x5 Nat (HSub.hSub Real Real Real (ite Real (LE.le Nat x5 x0) (HAdd.hAdd Real Real Real (@ x3 x5) (HMul.hMul Real Real Real (@ x1 x5) (HPow.hPow Real Nat Real (Nat.cast Real x5) (num Nat 4)))) (num Real 0)) (HSub.hSub Real Real Real (@@P1F.kf x0 x1 (Nat.cast Int x5)) (@@P1F.kf x0 x1 (Neg.neg Int (Nat.cast Int x5)))))))))'.replace('@@', NS)
TEXT[F1 + 'kf'] = '(fun x0 Nat (fun x1 (pi x2 Nat Real) (fun x3 Int (@@P1F.conv x0 (HAdd.hAdd Nat Nat Nat x0 x0) (@@P1F.kh x1) (@@P1F.kd x0 x1) x3))))'.replace('@@', NS)
TEXT[F1 + 'kd'] = '(fun x0 Nat (fun x1 (pi x2 Nat Real) (fun x3 Int (HSub.hSub Real Real Real (HDiv.hDiv Real Real Real (HAdd.hAdd Real Real Real (@@P1F.kq x0 x1 x3) (@@P1F.kq x0 x1 (Neg.neg Int x3))) (HMul.hMul Real Real Real (num Real 2) (Int.cast Real x3))) (@@P1F.conv x0 x0 (@@P1F.kh x1) (@@P1F.kw x1) x3)))))'.replace('@@', NS)
TEXT[F1 + 'kq'] = '(fun x0 Nat (fun x1 (pi x2 Nat Real) (fun x3 Int (Neg.neg Real (@@P1F.conv x0 x0 (@@P1F.kw x1) (@@P1F.kw x1) x3)))))'.replace('@@', NS)
TEXT[F1 + 'kw'] = '(fun x0 (pi x1 Nat Real) (fun x2 Int (Neg.neg Real (HDiv.hDiv Real Real Real (HMul.hMul Real Real Real (HMul.hMul Real Real Real (@ x0 (Int.natAbs x2)) (Int.cast Real x2)) (abs Real (Int.cast Real x2))) (num Real 2)))))'.replace('@@', NS)
TEXT[F1 + 'kh'] = '(fun x0 (pi x1 Nat Real) (fun x2 Int (ite Real (Eq Int x2 (num Int 0)) (num Real 1) (HDiv.hDiv Real Real Real (HMul.hMul Real Real Real (@ x0 (Int.natAbs x2)) (abs Real (Int.cast Real x2))) (num Real 2)))))'.replace('@@', NS)
TEXT[F1 + 'Slab.Gr'] = '(fun x0 @@P1F.Slab (fun x1 Nat (fun x2 Nat (Finset.sum Nat Real (Finset.Icc Nat (num Nat 1) (@@P1F.Slab.M x0)) (fun x3 Nat (HMul.hMul Real Real Real (HMul.hMul Real Real Real (@@P1F.Slab.cf x0 x1 x3) (@@P1F.Slab.cf x0 x2 x3)) (HPow.hPow Real Nat Real (Nat.cast Real x3) (num Nat 4))))))))'.replace('@@', NS)
DEPS = {F1 + 'Slab.rh': [F1 + z for z in ('rho', 'kf', 'kd', 'kq', 'kw', 'kh', 'conv', 'Slab.cn', 'Slab.cd')]}      # texts that must match too
E_ = [None]                                                                        # evaluator: cf, Tk, Dk, Wk are evaluated from the export
def ex(n): e = E_[0]; return e.g[e.need(F1 + n)][1]
def cfm(S): cf = ex('Slab.cf'); K, M = S.a[0], S.a[1]; return memo('cfm', lambda S: arb_mat(K + 1, M, [A(cf(S, k, n)) for k in range(K + 1) for n in range(1, M + 1)]), (S,))
def lin(S, w): R = arb_mat(1, S.a[0] + 1, [A(plain(z)) for z in w]) * cfm(S); return [0] + R.entries()
def at(S, r, n):
    return r[n] if 1 <= n <= S.a[1] else 0                                        # the witness table C is 0 there
def l_cn(S, s): T = ex('Tk'); return lin(S, [T(k, s) for k in range(S.a[0] + 1)])
def r_cn(S, s): return memo('cn', l_cn, (S, s))
def k_cn(S, n, s): return at(S, r_cn(S, s), n)
def l_cd(S, s): T = ex('Dk'); return lin(S, [T(k, s) * div(2, S.a[5]) for k in range(S.a[0] + 1)])
def r_cd(S, s): return memo('cd', l_cd, (S, s))
def k_cd(S, n, s): return at(S, r_cd(S, s), n)
def k_a(i):
    def f(S, sm, dl, n): W = ex('Wk'); return at(S, memo('a%d' % i, lambda S, sm, dl: lin(S, [(W(sm, dl, k).c + [0, 0])[i] for k in range(S.a[0] + 1)]), (S, sm, dl)), n)
    return f
def trig(c, p):
    """sum c_n sin(n x + p pi/2), c = dict n -> value: coefficient blocks of length 64"""
    N = max(c) + 1; m = -(-N // 64); v = [arb(0)] * (64 * m)
    for n, z in c.items(): v[n] += A(plain(z))
    return arb_mat(m, 64, v), m, p % 4
def trigval(P, x):
    """n = 64 a + b: sin(n x), cos(n x) by the addition theorem"""
    B, m, k = P; x = plain(x)
    if isinstance(x, (TM, Jet)): raise NotCovered('kernel at a cell')
    x = A(x); q = [(b * x).sin_cos() for b in range(64)]; R = B * arb_mat(64, 2, [y for z in q for y in z]); s = c = arb(0)
    for a in range(m):
        sa, ca = (64 * a * x).sin_cos(); u, w = R[a, 0], R[a, 1]; s += sa * w + ca * u; c += ca * w - sa * u
    return (s, c, -s, -c)[k]
def modes(L):
    """list of (n, (m, e)): coefficient m 2^e"""
    c = {}
    for n, (m, e) in L.it(): c[n] = c.get(n, 0) + (fmpq(m) * (fmpq(2) ** e if e >= 0 else fmpq(1, 2 ** -e)))
    return c
def k_conv(M, N, a, b):
    def table():
        p = arb_poly([A(plain(a(i))) for i in range(-M, M + 1)]) * arb_poly([A(plain(b(i))) for i in range(-N, N + 1)]); c = p.coeffs(); return c + [arb(0)] * (2 * (M + N) + 1 - len(c))
    c = memo('conv', lambda *z: table(), (M, N, a, b)); return Fn(lambda k: c[k + M + N] if -M - N <= k <= M + N else 0, ('conv', id(c)))
def k_lc(L, n): return memo('lc', lambda L: modes(L), (L,)).get(n, 0)
def k_SS(M, a, p, x):
    c = memo('SS', lambda M, a, p: trig({n: a(n) * npow(n, p) for n in range(1, M + 1)}, p), (M, a, p)); return trigval(c, x)
def k_sinSum(L): c = memo('sinSum', lambda L: trig(modes(L), 0), (L,)); return Fn(lambda x: trigval(c, x), ('sinSum', id(c)))
def k_sinJ(j, L):
    def g(j, L):
        m = modes(L); return trig({n: z * npow(n, j) for n, z in m.items()}, j)
    def at(x):
        x = plain(x)
        return trigcell(L, j, x) if isinstance(x, TM) and x.o[0] is not None else trigval(memo('sinJ', g, (j, L)), x)
    return Fn(at, ('sinJ', j, id(L)))
CK = 36
def trigcell(L, j, x):
    """sinJ j L on a cell: d/dx sinJ j = sinJ (j + 1); Taylor polynomial of degree CK - 1 at a rational centre, Lagrange remainder with sum |c_n| n^(j + CK)"""
    def tb(L):
        m = modes(L); n = sorted(m); return n, arb_mat([[A(m[k]) * arb(k) ** q for k in n] for q in range(CK + 9)])
    def sc(L, y):
        n, M = memo('trigcell', tb, (L,)); ya = arb(y); b = [(q * ya).sin_cos() for q in range(64)]; a = {q: (64 * q * ya).sin_cos() for q in {k // 64 for k in n}}; r = []
        for k in n: (s1, c1), (s0, c0) = a[k // 64], b[k % 64]; r.append([s1 * c0 + c1 * s0, c1 * c0 - s1 * s0])
        V = M * arb_mat(r); return [(V[q, 0], V[q, 1], -V[q, 0], -V[q, 1])[q % 4] for q in range(CK + 9)]
    def rem(L, j): m = modes(L); return sum((abs(A(z)) * arb(k) ** (j + CK) for k, z in m.items()), arb(0)).upper()
    assert j <= 8; c0 = x.c0(); y = c0.mid(); V = memo('trigcent', sc, (L, y)); e = arb_poly([x.p.coeffs()[0] - y] + x.p.coeffs()[1:]); f = arb(1); t = []
    for q in range(CK): t.append(V[j + q] / f); f = f * (q + 1)
    p = arb_poly([t[-1]])
    for z in reversed(t[:-1]): p = trunc(p * e) + z
    rho = (abs(c0 - y) + absrest(x.p)).upper(); return TM(p + arb(0, 1) * finite((memo('trigrem', rem, (L, j)) * rho ** CK / f).upper()), x.o)
RH = {}
def k_rh(S, x, n):
    """rh as a table over n for one x: kw odd, kh even, q = -(w*w), d(n) = (q(n)+q(-n))/(2n) - (h*w)(n), f = h*d, rho(n) = [n<=M](cd + n^4 cn) - (f(n) - f(-n))"""
    def tb(S, x):
        M = S.a[1]; a = [A(z) for z in l_cn(S, x)]; b = [A(z) for z in l_cd(S, x)]
        h = [a[n] * n / 2 for n in range(M + 1)]; w = [-(h[n] * n) for n in range(M + 1)]; H = arb_poly(h[:0:-1] + [arb(1)] + h[1:]); W = arb_poly([-z for z in w[:0:-1]] + [arb(0)] + w[1:])
        pad = lambda p, m: (lambda c: c + [arb(0)] * (m - len(c)))(p.coeffs()); q = [-z for z in pad(W * W, 4 * M + 1)]; hw = pad(H * W, 4 * M + 1); o = 2 * M
        d = [(q[o + n] + q[o - n]) / (2 * n) - hw[o + n] if n else -hw[o] for n in range(-o, o + 1)]; f = pad(H * arb_poly(d), 6 * M + 1); o = 3 * M
        return [(b[n] + a[n] * n ** 4 if n <= M else arb(0)) - (f[o + n] - f[o - n]) for n in range(3 * M + 1)]
    k = (id(S), kid(x), ctx.prec)
    if k not in RH:
        if RH and next(iter(RH))[0] != id(S): RH.clear()
        t = tb(S, x); p = ctx.prec; ctx.prec = 100; RH[k] = (arb_mat(1, len(t), [z * 1 for z in t]), S, x); ctx.prec = p      # rounded outward to 100 bits (memory)
    c = RH[k][0]; return c[0, n] if n < c.ncols() else raise_('index of rh')
def k_Gr(S, k, l):
    def tb(S): B = cfm(S); M = S.a[1]; return arb_mat(B.nrows(), M, [B[i, j] * (j + 1) ** 4 for i in range(B.nrows()) for j in range(M)]) * B.transpose()
    return memo('Gr', tb, (S,))[k, l]
KN = {}; import os; DB = os.environ.get('HDB')
def k_sp(left):
    """sp X V p q N j y (left = False): el e j y with e = the largest e <= N with X e <= y (0 if y < X 1); spL (left = True): the same with X e < y.  Both follow from the recursion when X 1 < .. < X N (proved here, once per X, N)"""
    el = [None]
    def f(X, V, p, q, N, j, y):
        if el[0] is None: E = E_[0]; el[0] = E.g[E.need(NS + 'P2K.el')][1]
        k = (X.key, N, ctx.prec)
        if k not in KN:
            if len(KN) > 60: KN.clear()
            xs = [None] + [X(i) for i in range(1, N + 1)]
            if not all(le(xs[i], xs[i + 1], True) for i in range(1, N)): raise NotCovered('knots not increasing')
            KN[k] = (xs, [-1e999] + [float(lo_up(plain(val0(z))).mid()) for z in xs[1:]], X)
        xs, fl, _ = KN[k]; e = max(0, bisect.bisect_right(fl, float(lo_up(plain(val0(y))).mid())) - 1); dn = up = False
        def hull(i, j):                                                            # y (width < 1e-8) meets a knot whose order with y is not decidable: hull of the values of the two pieces
            r = plain(y); r = lo_up(r) if isinstance(r, TM) else A(r)
            if isinstance(plain(y), Jet): raise
            if len(C.d) > 1:                                                       # several variables: y passes the knot X j (a function of the other variables) by at most 1e-30
                if min(len(C.d), ctx.prec) < 2 or ctx.prec < 110: raise
                for m, n, s_ in ((i, j, 1), (j, i, -1)):
                    z = plain(y - xs[j]) * s_
                    if bool((z.c0() + absrest(z.p) if isinstance(z, TM) else A(z)) < arb('1e-30')):
                        if (m >= 1 and m == i and not le(xs[i], y, True)) or (m == j and j + 1 <= N and not le(y, xs[j + 1], True)): raise NotCovered('two knots')
                        w = plain(xs[j]) + arb(0, 1) * arb('1e-30'); D = plain(el[0](X, V, p, q, i, j_, w) - el[0](X, V, p, q, j, j_, w)); return plain(el[0](X, V, p, q, m, j_, y)) + arb(0, 1) * abs(lo_up(D)).upper()
                raise
            c = plain(y).p.coeffs() if isinstance(plain(y), TM) and len(C.d) == 1 else [r]; ru, rl = (c[0] + abs(c[1]), c[0] - abs(c[1])) if len(c) == 2 else (r.upper(), r.lower())      # ends to full precision (an arb radius has 30 bits only)
            for m, n, d in ((i, j, ru - A(plain(xs[j]))), (j, i, A(plain(xs[j])) - rl)):      # y passes the knot by at most 1e-30: value of piece m + [-1, 1] sup |piece i - piece j| near the knot
                if bool(d < arb('1e-30')):
                    if (m >= 1 and m == i and not le(xs[i], y, True)) or (m == j and j + 1 <= N and not le(y, xs[j + 1], True)): raise NotCovered('two knots')
                    z = A(plain(xs[j])) + arb(0, 1) * arb('1e-30'); D = [A(plain(el[0](X, V, p, q, k, j_, z))) for k in (i, j)]; return plain(el[0](X, V, p, q, m, j_, y)) + arb(0, 1) * abs(D[0] - D[1]).upper()
            if DB: print('HULL', type(y).__name__, r.str(30), A(plain(xs[j])).str(50), [d.str(5) for d in (r.upper() - A(plain(xs[j])), A(plain(xs[j])) - r.lower())])
            if float(r.rad()) > 1e-8: raise
            if i >= 1 and not le(xs[i], y, True) or j + 1 <= N and not le(y, xs[j + 1], True): raise NotCovered('two knots')
            u, v = (A(plain(el[0](X, V, p, q, m, j_, r))) for m in (i, j)); return u.union(v)
        j_ = j
        while True:
            try: le(xs[e], y, left) if e > 0 else 0
            except Undecided: return hull(e - 1, e)
            try: le(y, xs[e + 1], not left) if e < N else 0
            except Undecided: return hull(e, e + 1)
            if e > 0 and not (le(xs[e], y, left)): e -= 1; dn = True; assert not up; continue
            if e < N and not (le(y, xs[e + 1], not left)): e += 1; up = True; assert not dn; continue
            return el[0](X, V, p, q, e, j, y)
    return f
def k_glue(leftopen):
    """glue L f g j y = f j y if y < L (glueL: y <= L), else g j y; if y (a cell) passes L by at most 1e-30: value of the main side + [-1, 1] sup |f - g| near L"""
    def f(L, F, G, j, y):
        try: return F(j)(y) if le(y, L, leftopen) else G(j)(y)
        except Undecided:
            v = plain(y)
            if not isinstance(v, TM): raise
            if len(C.d) > 1:
                d = plain(y - L); DB and print('GLUE', lo_up(d).str(5), d.c0().str(5), absrest(d.p).str(5)); u, w = (d.c0() + absrest(d.p), d.c0() - absrest(d.p)) if isinstance(d, TM) else (A(d), A(d))
                for m, z in ((F, u), (G, -w)):
                    if ctx.prec >= 110 and bool(z < arb('1e-30')): q = plain(L) + arb(0, 1) * arb('1e-30'); return plain(m(j)(y)) + arb(0, 1) * abs(lo_up(plain(F(j)(q) - G(j)(q)))).upper()
                raise
            c = v.p.coeffs(); X = A(plain(L)); assert len(c) == 2; up, lo = c[0] + abs(c[1]), c[0] - abs(c[1])
            for m, d in ((F, up - X), (G, X - lo)):
                if bool(d < arb('1e-30')): z = X + arb(0, 1) * arb('1e-30'); return plain(m(j)(y)) + arb(0, 1) * abs(A(plain(F(j)(z))) - A(plain(G(j)(z)))).upper()
            raise
    return f
import bisect, math, spl_text
# ej c j y = sum_(i < 12) (c i * descFactorial i j) * y^(i - j) (natural subtraction; the terms i < j are 0 because the factor is 0): Horner
EJ = '(fun x0 (pi x1 Nat Real) (fun x2 Nat (fun x3 Real (Finset.sum Nat Real (Finset.range (num Nat 12)) (fun x4 Nat (HMul.hMul Real Real Real (HMul.hMul Real Real Real (@ x0 x4) (Nat.cast Real (Nat.descFactorial x4 x2))) (HPow.hPow Real Nat Real x3 (HSub.hSub Nat Nat Nat x4 x2))))))))'
def k_ej(c, j, y):
    if isinstance(j, Tail): raise NotCovered('ej: order')
    r = 0
    for i in range(11, j - 1, -1): r = r * y + c(i) * math.perm(i, j)
    return r
# el X V p q e j y = ej (ec (i -> h^i V e i) (i -> h^i V (e+1) i) (p e) (q e)) j ((y - X e)/h) / h^j, h = X (e+1) - X e.  The coefficients (they do not contain y) are stored per element; ec is the exported function
EL = '(fun x0 (pi x1 Nat Real) (fun x2 (pi x3 Nat (pi x4 Nat Real)) (fun x5 (pi x6 Nat Real) (fun x7 (pi x8 Nat Real) (fun x9 Nat (fun x10 Nat (fun x11 Real (HDiv.hDiv Real Real Real (CWFlow.Hairclip.P2K.ej (CWFlow.Hairclip.P2K.ec (fun x12 Nat (HMul.hMul Real Real Real (HPow.hPow Real Nat Real (HSub.hSub Real Real Real (@ x0 (HAdd.hAdd Nat Nat Nat x9 (num Nat 1))) (@ x0 x9)) x12) (@ x2 x9 x12))) (fun x13 Nat (HMul.hMul Real Real Real (HPow.hPow Real Nat Real (HSub.hSub Real Real Real (@ x0 (HAdd.hAdd Nat Nat Nat x9 (num Nat 1))) (@ x0 x9)) x13) (@ x2 (HAdd.hAdd Nat Nat Nat x9 (num Nat 1)) x13))) (@ x5 x9) (@ x7 x9)) x10 (HDiv.hDiv Real Real Real (HSub.hSub Real Real Real x11 (@ x0 x9)) (HSub.hSub Real Real Real (@ x0 (HAdd.hAdd Nat Nat Nat x9 (num Nat 1))) (@ x0 x9)))) (HPow.hPow Real Nat Real (HSub.hSub Real Real Real (@ x0 (HAdd.hAdd Nat Nat Nat x9 (num Nat 1))) (@ x0 x9)) x10)))))))))'
EC = {}
def k_el(X, V, p, q, e, j, y):
    if isinstance(j, Tail) or isinstance(e, Tail): raise NotCovered('el: index')
    k = (X.key, V.key, p.key, q.key, e, ctx.prec, tuple(C.d)); z = EC.get(k) if None not in k else None
    if z is None:
        E = E_[0]; ec = E.g[E.need(NS + 'P2K.ec')][1]; h = X(e + 1) - X(e); g0, g1 = (Fn(lambda i, n=n: npow(h, i) * V(n)(i)) for n in (e, e + 1)); z = ([ec(g0, g1, p(e), q(e), i) for i in range(12)], div(1, h), {}, (X, V, p, q))
        if len(EC) > 400: EC.clear()
        EC[k] = z
    c, ih, T, _ = z
    if j not in T: w = npow(ih, j); T[j] = [c[i] * math.perm(i, j) * w for i in range(j, 12)]
    u = (y - X(e)) * ih; r = 0
    for a in reversed(T[j]): r = r * u + a
    return r
RAW = {NS + 'P2K.el': (7, k_el), NS + 'P2K.ej': (3, k_ej), NS + 'P2K.sp': (7, k_sp(False)), NS + 'P2K.spL': (7, k_sp(True)), NS + 'P2K.glue': (5, k_glue(True)), F1 + 'Slab.rh': (3, lambda S, n, x: k_rh(S, x, n)), F1 + 'Slab.Gr': (3, k_Gr), F1 + 'Slab.cn': (3, k_cn), F1 + 'Slab.cd': (3, k_cd), F1 + 'Slab.a0': (4, k_a(0)), F1 + 'Slab.a1': (4, k_a(1)), F1 + 'conv': (4, k_conv), F1 + 'lc': (2, k_lc), F1 + 'SS': (4, k_SS), NS + 'C1.sinSum': (1, k_sinSum)}
EQN = {NS + 'C1.sinSum': ['(Eq (pi x0 Real Real) (%sC1.sinSum (List.nil (Prod Nat (Prod Int Int)))) (fun x1 Real (num Real 0)))' % NS,
  '(all x0 Nat (all x1 Int (all x2 Int (all x3 (List (Prod Nat (Prod Int Int))) (Eq (pi x4 Real Real) (%sC1.sinSum (listapp (Prod Nat (Prod Int Int)) x3 (Prod.mk Nat (Prod Int Int) x0 (Prod.mk Int Int x1 x2)))) (fun x5 Real (HAdd.hAdd Real Real Real (HMul.hMul Real Real Real (%sC1.modeCoeff x1 x2) (Real.sin (HMul.hMul Real Real Real (Nat.cast Real x0) x5))) (%sC1.sinSum x3 x5))))))))' % (NS, NS, NS)]}
MC = '(fun x0 Int (fun x1 Int (HMul.hMul Real Real Real (Int.cast Real x0) (HPow.hPow Real Int Real (num Real 2) x1))))'
def fast(x):
    ok = {}; mc = alpha(x.df[NS + 'C1.modeCoeff']) == MC
    for n, k in RAW.items():
        if n.endswith('P2K.glue'): good = alpha(x.df[n]) == spl_text.TEXT[n]
        elif n.endswith('P2K.ej'): good = alpha(x.df[n]) == EJ
        elif n.endswith('P2K.el'): good = alpha(x.df[n]) == EL
        elif '.P2K.' in n: good = [alpha(q) for q in x.eqn[n]] == spl_text.TEXT[n] and all(alpha(x.df[z]) == spl_text.TEXT[z] for z in (NS + 'P2K.glue', NS + 'P2K.glueL'))
        else: good = all(alpha(x.df[z]) == TEXT[z] for z in DEPS.get(n, [])) and alpha(x.df[n]) == TEXT[n] if n in TEXT else [alpha(q) for q in x.eqn[n]] == EQN[n]
        if good and (mc or '.lc' not in n and 'sinSum' not in n): ok[n] = k
        else: print('kernel not used (text differs):', n)
    return ok
