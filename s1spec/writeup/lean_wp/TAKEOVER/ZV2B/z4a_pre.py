"""Z4a exact pre-check (Fractions, big ints): axis-angle end-point numbers on the Lean route.
Route per range [lo, top]: |f| <= U(alpha1, top) + sob((W/28) thr0, (W/28) thr1), sob(E0,E1) = sqrt(E0/l + 2 sqrt(E0 E1)),
l = 0.40546 <= ln 1.5. (H3) thr (2e-7, 1e-5); (H2f) thr (1e-6, 5e-6). [300,380] case b: increment from 379.6875 by AM-GM.
"""
import json, sys
from fractions import Fraction as F
from math import isqrt
L = F(40546, 100000)
cU = F(816, 625); a1 = F(3, 20000)
H3 = (F(2, 10**7), F(1, 10**5)); H2F = (F(1, 10**6), F(5, 10**6))
AX = {'300': F('0.07357'), 'cone': F('0.09308'), '490': F('0.1228'), '640': F('0.1596'), '700': F('0.1743')}
out = {}
def qcert(T, k):
    # smallest n with T^123 * 10^(5000k) <= n^5000  (bisection on ints)
    lo, hi = 10**k, 2 * 10**k
    lhs = T**123 * 10**(5000 * k)
    while lo < hi:
        m = (lo + hi) // 2
        if m**5000 >= lhs: hi = m
        else: lo = m + 1
    assert lo**5000 >= lhs
    return lo
def sqrt_wit(x, den=10**9):
    # rational r = n/den with r^2 >= x
    n = isqrt(int(x * den * den)) + 1
    r = F(n, den); assert r * r >= x; return r
res = {}
for T in (300, 380, 490, 640, 700):
    n = qcert(T, 7); q = F(n, 10**7)
    res[T] = dict(n=n, k=7, U=cU * a1 * T * q)
def sob(W, thr):
    E0 = W / 28 * thr[0]; E1 = W / 28 * thr[1]
    s = sqrt_wit(thr[0] * thr[1], 10**12)       # sqrt(thr0 thr1) <= s
    inner = E0 / L + 2 * (W / 28) * s
    r = sqrt_wit(inner, 10**8)
    return dict(s=s, inner=inner, r=r)
checks = []
def chk(name, lhs, rhs):
    ok = lhs <= rhs; checks.append((name, ok, float(lhs), float(rhs), float((rhs - lhs) / rhs)))
    assert ok, name
# ranges
c300 = sob(F(300), H3); chk('AX300', res[300]['U'] + c300['r'], AX['300'])
c3H = sob(F('379.6875'), H3); chk('AXcone_H3', res[380]['U'] + c3H['r'], AX['cone'])
# increment: |v(y)| <= r3H + lam/2 * B1 + len/(2 lam), B1 = (380/28) 5e-6, len <= 0.3125/379.6875
B1 = F(380, 28) * H2F[1]; ln_ = F('0.3125') / F('379.6875')
import math
lam = F(round(math.sqrt(float(ln_ / B1)) * 1000), 1000)
inc = lam / 2 * B1 + ln_ / (2 * lam)
chk('AXcone_inc', res[380]['U'] + c3H['r'] + inc, AX['cone'])
c490 = sob(F(490), H2F); chk('AX490', res[490]['U'] + c490['r'], AX['490'])
c640 = sob(F(640), H2F); chk('AX640', res[640]['U'] + c640['r'], AX['640'])
c700 = sob(F(700), H2F); chk('AX700', res[700]['U'] + c700['r'], AX['700'])
for c in checks: print(c)
print({T: (res[T]['n'], float(res[T]['U'])) for T in res})
print('sqrt wits', {k: (str(v['s']), str(v['r'])) for k, v in dict(c300=c300, c3H=c3H, c490=c490, c640=c640, c700=c700).items()})
print('lam', lam, 'inc', float(inc))
json.dump(dict(checks=[list(map(str, c)) for c in checks], q={T: res[T]['n'] for T in res}, lam=str(lam),
               wit={k: dict(s=str(v['s']), r=str(v['r'])) for k, v in dict(c300=c300, c3H=c3H, c490=c490, c640=c640, c700=c700).items()}),
          open('z4a_pre.json', 'w'), indent=1)
