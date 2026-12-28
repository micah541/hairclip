"""rho_lean against conv/kh/kw/kq/kd/kf/rho of Resid.lean read literally, exact rationals, small M"""
from fields import *
import random
random.seed(5); M = 5; a = [Fr(random.randint(-9, 9), 7) for _ in range(M)]; b = [Fr(random.randint(-9, 9), 5) for _ in range(M)]
at = lambda n: a[n - 1] if 1 <= n <= M else Fr(0)
kh = lambda m: Fr(1) if m == 0 else at(abs(m)) * abs(m) / 2
kw = lambda m: -(at(abs(m)) * m * abs(m) / 2)
conv = lambda A_, B_, u, v, m: sum(u(j) * v(m - j) for j in range(-A_, A_ + 1) if -B_ <= m - j <= B_)
kq = lambda m: -conv(M, M, kw, kw, m)
kd = lambda m: ((kq(m) + kq(-m)) / (2 * m) if m else 0) - conv(M, M, kh, kw, m)
kf = lambda m: conv(M, 2 * M, kh, kd, m)
r = [(b[m - 1] + a[m - 1] * m ** 4 if m <= M else 0) - (kf(m) - kf(-m)) for m in range(1, 3 * M + 1)]
ctx.prec = 200; v = rho_lean([A(x) for x in a], [A(x) for x in b]); assert all((A(x) - y).contains(0) and float(y.rad()) < 1e-40 for x, y in zip(r, v)); print('selftest ok', [str(x) for x in r[:4]])
