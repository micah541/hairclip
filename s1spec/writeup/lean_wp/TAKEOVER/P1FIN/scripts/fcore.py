"""P1FIN: literal evaluation of the clauses of L/P1F/Cert.lean (DataF.OK) in ball arithmetic.  Data: P1X/run1 (read only).
Only readers of files are imported from R_RUN1/own_lib (strict parsers of the Lean data, dyadics); formulas are written from L/P1F."""
import sys, os, json, zlib, pickle, hashlib, math
sys.dont_write_bytecode = True
T = '/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/'
RUN = T + 'P1X/run1'
sys.path.insert(0, T + 'R_RUN1/scripts')
from own_lib import lean, fr, F, up, A, le, lt, dyv, rd, sha
from fractions import Fraction as Fr
from flint import arb, acb, arb_mat, arb_poly, ctx, fmpq

def load(k):
    jb = rd(f'{RUN}/s_{k:05d}.json'); j = json.loads(jb); return j, sha(jb)
def centre(k, j):
    zb = rd(f'{RUN}/s_{k:05d}.pkl.z')
    if sha(zb) != j['sha256']: raise ValueError('sha256')
    pr, CI = pickle.loads(zlib.decompress(zb))
    if not (isinstance(pr, int) and all(type(v) is int for r in CI for v in r) and all(len(r) == len(CI[0]) for r in CI)): raise ValueError('centre')
    if len(CI) != j['K'] + 1 or len(CI[0]) != j['M']: raise ValueError('shape')
    return pr, CI
def sq(x): F(x); return F(x * x)
def init():
    j = json.loads(rd(RUN + '/init.json')); return fr(j['beta_dyadic']), Fr(int(j['e_rational'][0]), int(j['e_rational'][1]))
def gc(LD, beta):
    """gc beta n, n = 1..7800 (Trap.lean): mode list plus beta at n = 2"""
    v = [arb(0)] * 7800
    for n, m, e in LD['g']:
        if not 1 <= n <= 7800: raise ValueError('mode')
        v[n - 1] += dyv(m, e)
    v[1] += A(beta); return v
def lc96(LD):
    v = [arb(0)] * 2800
    for n, m, e in LD['m96']:
        if not 1 <= n <= 2800: raise ValueError('mode')
        v[n - 1] += dyv(m, e)
    return v
def ext(v, n): return v + [arb(0)] * (n - len(v))
def dl2(a, b, j):
    n = len(a) + len(b); a, b = ext(a, n), ext(b, n)
    return F((arb.pi() / 2 * sum((sq(x - y) * i ** (2 * j) for i, (x, y) in enumerate(zip(a, b), 1)), arb(0))).sqrt())
def dl1(a, b, j):
    n = len(a) + len(b); a, b = ext(a, n), ext(b, n)
    return F(sum((abs(F(x - y)) * i ** j for i, (x, y) in enumerate(zip(a, b), 1)), arb(0)))
def ballends(b):
    m = Fr(int(b[0])) * Fr(2) ** int(b[1]); r = Fr(int(b[2])) * Fr(2) ** int(b[3])
    if r < 0: raise ValueError('radius')
    return m - r, m + r
def rect(LD, beta, tau, N):
    """(pi/N) sum cos phi0(nq j), (pi/N) sum sin phi0 sin 2 nq j, rerr;  nq j = pi/N + 2 pi j/N"""
    ctx.prec = 640; v = gc(LD, beta); X = [acb(0)] * N; z = arb.pi() / N; assert N > 7800
    for n, c in enumerate(v, 1): X[n] = acb(0, 1) * c * acb(0, -z * n).exp()          # Re(i c e^{-i n x}) = c sin n x
    y = acb.dft(X); C = Z = arb(0)
    for i in range(N):
        al = (2 * i + 1) * z; s, c = (al + F(y[i].real)).sin_cos(); C += c; Z += s * (2 * al).sin()
    B = F(sum((abs(c) * (A(tau) * n).exp() for n, c in enumerate(v, 1)), arb(0)))
    return F(C * z), F(Z * z), F(arb.pi() * (3 * A(tau) + B - A(tau) * N).exp()), B
