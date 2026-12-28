"""beta_mem, close, slope; SignsF.  Own nodes/strip: Nq = 40000, tau = 1/100; theta_0 at the nodes by acb.dft, checked at random nodes by direct sums"""
from base import *
import random
def rect(c, N, tau):
    M = 7800; z = arb.pi() / N; X = [acb(0)] * N
    for n in range(1, M + 1):
        if c[n]: X[n % N] += R(c[n]) * acb(0, z * n).exp().conjugate()        # conj(sum c e^{i n (z + 2 pi j/N)}) -> im = -sin sum
    y = acb.dft(X); random.seed(3)
    for j in random.sample(range(N), 4):
        x = z * (2 * j + 1); d = SUM(R(c[n]) * (x * n).sin() for n in range(1, M + 1) if c[n]) + y[j].imag; assert ok(d).contains(0) and d.rad() < 1e-150
    C = SL = arb(0)
    for j in range(N): x = z * (2 * j + 1); ph = x - y[j].imag; C += ph.cos(); SL += ph.sin() * (2 * x).sin()
    B = SUM(abs(R(c[n])) * (R(tau) * n).exp() for n in range(1, M + 1) if c[n]); return ok(C * z), ok(SL * z), ok(arb.pi() * (3 * R(tau) + B - R(tau) * N).exp())
ctx.prec = 700; L = lean(); be, e = ini(); g = lc(L.g, 7800); N, tau = 40000, Q(1, 100); o = {}
def f(b): v = list(g); v[2] += b; return rect(v, N, tau)
C, S_, r = f(be); o['beta'] = dict(beta_mem=L.lo <= be <= L.hi, close=LE(abs(C) + r, R(e)), slope=LE(R(Q(3, 2)) + r, S_), C=C.str(5), slope_v=S_.str(12), rerr=r.str(5), e=R(e).str(5)); print(o, flush=True)
C, _, r = f(L.lo); o['lo'] = dict(ok=LE(r, C), C=C.str(8), rerr=r.str(5)); C, _, r = f(L.hi); o['hi'] = dict(ok=LE(C, -r), C=C.str(8), rerr=r.str(5)); print(o); json.dump(o, open(T + 'R_P1FIN/out/close.json', 'w'), indent=1)
