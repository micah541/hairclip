"""Own certified evaluation for P1X.P1Data, written from the Lean text (Jets, Level0, Level5, Time, Chain, Step, Main).
Nothing imported from P1X, R_P1X, R_RATE or step4.

Centre on a slab of length h:  u(sigma,x) = sum_{n=1}^M c_n(s) sin(n x),  c_n(s) = sum_{k<=K} C_kn T_k(s),  s = 2(sigma-s0)/h - 1, C exact dyadics.
Time.lean:  k_0 = 1+u', k_1 = u'';  Rj c 0 = -u'''' + F,  F = -k_0^2 k_1 + k_0 S (Level0 Ff),  S = int_0^x k_1^2 - x mm,  mm = (1/pi) int_0^pi k_1^2;
  res 0 = u_sigma - Rj c 0 = u_sigma + u'''' - F.   res j is the j-th x-derivative of res 0 (Rj_der/Fj_der for F, SJ for c, cs).
Series: k_0 even, k_1 odd, S odd; F = k_0 (S - k_0 k_1) odd => res 0 = sum_{m=1}^{3M} rho_m sin(m x): finite, nothing is cut off.
  nm(res 0)^2 = (pi/2) sum rho_m^2,   nm(res 3)^2 = (pi/2) sum m^6 rho_m^2.
Laurent form: even f = sum_j f_j z^j (f_-j = f_j), odd f = (1/2i) sum_j f_j z^j (f_-j = -f_j), z = e^{ix};
  even*odd: Laurent product with the same 1/2i;  odd*odd = -(1/4) Laurent product.  Products by arb_poly (FLINT), balls.
All times: rho_m is a polynomial of degree d <= 3K in s.  M. Riesz: a real trigonometric polynomial g of degree d with |g| <= g(p0) = max satisfies
  g(p0+t) >= g(p0) cos(d t), |t| <= pi/d.  With g(phi) = <rho(cos phi), e>, e = the direction of rho at the maximum, and the nodes phi_j = j pi/N
  (by evenness a full grid of spacing pi/N, distance to the nearest node <= pi/(2N)):  sup_s |rho| <= max_j |rho(cos(j pi/N))| / cos(d pi/(2N)), d < N.
"""
import math, json, zlib, pickle, hashlib, re
from fractions import Fraction as Fr
from flint import arb, acb, arb_mat, arb_poly, ctx, fmpq

LEAN = '/mnt/c/Users/micahw/hairclip/lean/CWFlow/Hairclip/'
rd = lambda p: open(p, 'rb').read()
sha = lambda b: hashlib.sha256(b).hexdigest()

def F(x):
    if not x.is_finite(): raise ArithmeticError('non-finite ball')
    return x
def sq(x): F(x); return F(x * x)                             # python-flint: (0 +- r) ** 2 is nan, so no ** on balls
def up(x): return arb(F(x).abs_upper())                      # exact upper bound of |x|
def fr(d): return Fr(int(d[0])) * Fr(2) ** int(d[1])
def A(q): return arb(fmpq(q.numerator, q.denominator)) if isinstance(q, Fr) else arb(q)
def le(x, y):
    """certified x <= y; a non-finite ball raises"""
    return bool(F(arb(x)) <= F(arb(y)))
def lt(x, y): return bool(F(arb(x)) < F(arb(y)))

def cheb_nodes(K, N, idx):
    """rows (T_k(s_j)), (T_k'(s_j)), k <= K, s_j = cos(j pi/N)"""
    c = lambda m: arb.cos_pi_fmpq(fmpq(m % (2 * N), N)); sn = lambda m: arb.sin_pi_fmpq(fmpq(m % (2 * N), N))
    T, D = [], []
    for j in idx:
        T.append([c(k * j) for k in range(K + 1)])
        if j == 0: D.append([arb(k * k) for k in range(K + 1)])
        elif j == N: D.append([arb(-k * k if k % 2 == 0 else k * k) for k in range(K + 1)])
        else: D.append([k * sn(k * j) / sn(j) for k in range(K + 1)])
    return T, D

def rho(c, cdot):
    """sine coefficients rho_1..rho_3M of res 0 from c_n and d c_n/d sigma"""
    M = len(c)
    w = [-(c[n - 1] * (n * n)) for n in range(1, M + 1)]                        # k_1 = sum w_n sin nx
    kh = [c[n - 1] * n / 2 for n in range(1, M + 1)]                             # k_0 = 1 + sum kh_n (z^n + z^-n)
    Wp = arb_poly([-x for x in reversed(w)] + [arb(0)] + w); Kp = arb_poly(kh[::-1] + [arb(1)] + kh)
    def co(p, n):
        v = p.coeffs(); return v + [arb(0)] * (n - len(v))
    w2 = co(Wp * Wp, 4 * M + 1); kw = co(Kp * Wp, 4 * M + 1); o = 2 * M
    # k_1^2 = -(1/4) sum w2 z^j = a_0 + sum a_m cos mx, a_m = -w2_m/2, a_0 = mm;  S = sum a_m/m sin mx
    d = [-w2[o + m] / (2 * m) - kw[o + m] for m in range(1, 2 * M + 1)]         # S - k_0 k_1
    Fs = co(Kp * arb_poly([-x for x in reversed(d)] + [arb(0)] + d), 6 * M + 1); o = 3 * M
    return [cdot[m - 1] + c[m - 1] * (m ** 4) - Fs[o + m] if m <= M else -Fs[o + m] for m in range(1, 3 * M + 1)], -w2[2 * M] / 4

class Slab:
    def __init__(self, CI, pr, h, extra=150):
        self.K, self.M, self.h = len(CI) - 1, len(CI[0]), h
        if not all(len(r) == self.M for r in CI): raise ValueError('ragged centre')
        ctx.prec = max(pr + extra, 300); self.prec = ctx.prec
        self.Cm = arb_mat(self.K + 1, self.M, [F(arb((int(v), -pr))) for r in CI for v in r])
    def sup_res(self, mult=6, block=8, log=None):
        """[cert] dict: sup over the closed slab of nm(res 0), nm(res 3), nm(k_1); node maxima (lower bounds of the sups)"""
        ctx.prec = self.prec; K, M = self.K, self.M; N = mult * K; m0 = m3 = mw = arb(0); lam = A(2 / self.h)
        lo = [0., 0., 0.]; pt = [arb(0)] * 5
        for a in range(0, N + 1, block):
            idx = list(range(a, min(a + block, N + 1))); T, D = cheb_nodes(K, N, idx)
            U = arb_mat(T) * self.Cm; V = arb_mat(D) * self.Cm
            for i in range(len(idx)):
                c = [F(U[i, n]) for n in range(M)]; cd = [V[i, n] * lam for n in range(M)]
                r, _ = rho(c, cd); s0 = s3 = arb(0)
                for m, x in enumerate(r, 1):
                    y = sq(x); s0 += y; s3 += y * m ** 6
                sw = sum((sq(c[n - 1]) * n ** 4 for n in range(1, M + 1)), arb(0))
                ps = [sum((abs(c[n - 1]) * n ** p for n in range(1, M + 1)), arb(0)) for p in range(1, 6)]
                pt = [mx(x, up(y)) for x, y in zip(pt, ps)]
                lo = [max(x, float(F(y).lower())) for x, y in zip(lo, (s0, s3, sw))]
                m0, m3, mw = mx(m0, up(s0)), mx(m3, up(s3)), mx(mw, up(sw))
        g = arb.pi() / 2; f = lambda s, d: up((g * s).sqrt() / arb.cos_pi_fmpq(fmpq(d, 2 * N)))
        return dict(r0=f(m0, 3 * K), r3=f(m3, 3 * K), w=f(mw, K), T=[up((1 if p == 0 else 0) + x / arb.cos_pi_fmpq(fmpq(K, 2 * N))) for p, x in enumerate(pt)],
                    low=[math.sqrt(math.pi / 2 * x) for x in lo], nodes=N + 1)
    def l1(self):
        """[cert] T_j >= sup |k_j| (j=0..4) and w, by |T_k| <= 1, |T_j T_k| <= 1, |sin|,|cos| <= 1"""
        K, M = self.K, self.M; ctx.prec = self.prec
        a = [sum((abs(self.Cm[k, n]) for k in range(K + 1)), arb(0)) for n in range(M)]
        T = [up((1 if p == 1 else 0) + sum((x * n ** p for n, x in enumerate(a, 1)), arb(0))) for p in range(1, 6)]
        B = arb_mat(K + 1, M, [self.Cm[k, n] * (n + 1) ** 2 for k in range(K + 1) for n in range(M)]); G = B * B.transpose(); self.G = G
        s = sum((abs(G[i, j]) for i in range(K + 1) for j in range(K + 1)), arb(0)); return T, up((arb.pi() / 2 * s).sqrt())
    def means(self, Q):
        """[cert] int over sub-piece q of mm(k(sigma)) dsigma;  mm = (1/2) sum n^4 c_n^2 = T^t G T/2, degree 2K in s: Gauss rule with K+1 points is exact"""
        K = self.K; g = [arb.legendre_p_root(K + 1, i, True) for i in range(K + 1)]; hq = A(self.h / Q); out = []; G = self.G
        for q in range(Q):
            m = A(Fr(2 * q + 1, Q) - 1); I = arb(0); rows = []
            for x, wt in g:
                s = m + x / Q; t = [arb(1), s]
                for k in range(2, K + 1): t.append(2 * s * t[-1] - t[-2])
                rows.append(t[:K + 1])
            R = arb_mat(rows); H = R * G
            for i, (x, wt) in enumerate(g): I += wt * sum((H[i, k] * rows[i][k] for k in range(K + 1)), arb(0))
            out.append(F(I * hq / 4))                          # dsigma = hq/2 dx, mm = (..)/2
        return out
    def ends(self):
        K, M = self.K, self.M; o = arb_mat(2, K + 1, [arb((-1) ** k) for k in range(K + 1)] + [arb(1)] * (K + 1)) * self.Cm
        return [F(o[0, n]) for n in range(M)], [F(o[1, n]) for n in range(M)]
def mx(a, b):
    """max of two exact finite numbers"""
    if not (a.is_finite() and b.is_finite() and a.is_exact() and b.is_exact()): raise ArithmeticError('max of non-exact')
    return a if a >= b else b
def nmS(v, p):
    """nm of the p-th derivative of sum v_n sin nx on (0,pi)"""
    return F((arb.pi() / 2 * sum((sq(x) * n ** (2 * p) for n, x in enumerate(v, 1)), arb(0))).sqrt())
def sub(a, b):
    n = max(len(a), len(b)); z = arb(0); return [(a[i] if i < len(a) else z) - (b[i] if i < len(b) else z) for i in range(n)]

# ---------- Step.lean, structure Arith; Level5.lean, cc
FN = ('mu', 'r0', 'r3', 'L', 'Lam', 'A0', 'A1', 'Q0', 'Q1')
def arith(N, T, hq):
    """N: record of doubles, T: 5 doubles, hq = b-a exact Fraction.  List of failed clauses."""
    for v in [N[k] for k in FN] + list(T) + list(N['s']):
        if not (isinstance(v, (int, float)) and math.isfinite(v)): return ['non-finite number']
    if len(N['s']) != 5 or len(T) != 5: return ['length']
    m, r0, r3, L, Y, A0, A1, Q0, Q1 = (arb(N[k]) for k in FN); s = [arb(x) for x in N['s']]; T = [arb(x) for x in T]; e = arb(1) / 1024; p = arb.pi(); h = A(hq); b = []
    def t(n, c):
        if not c: b.append(n)
    t('ab', hq >= 0); t('mu0', le(0, m)); t('r00', le(0, r0)); t('L0', lt(0, L)); t('Lam0', lt(0, Y)); t('A00', le(0, A0)); t('Q00', lt(0, Q1)); t('s0', all(le(0, x) for x in s))
    t('T>=0', all(le(0, x) for x in T))
    t('small', le(p * (T[0] * s[0]) + s[0] ** 2 / 2, e / 2))
    t('growth', lt(((m + ((T[0] + s[1]) * s[1] + 2 * T[1] * s[0]) ** 2 / (2 * e)) * h).exp() * (A0 + r0 * h), A1))
    t('box', all(le(2 * Y ** (2 * j + 1) * A1 ** 2, s[j] ** 2) for j in range(5)))
    t('QLam', le(Q1, Y ** 5 * A1)); t('Q01', lt(Q0, Q1)); t('QL', lt(L ** 5 * A1, Q1)); t('Qr', lt(2 * r3, L ** 2 * Q1))
    V = [T[j] + s[j + 1] for j in range(4)]
    cc = {1: (V[0] + T[0]) * T[4] + 6 * (T[1] * T[3]) + 4 * T[2] ** 2, 2: 6 * (V[0] * T[3]) + 6 * ((V[1] + T[1]) * T[2]) + 2 * p * ((V[1] + T[1]) * T[3]),
          3: 4 * (V[0] * (V[2] + T[2])) + 6 * V[1] ** 2, 4: 6 * (V[0] * V[1]) + p * V[1] ** 2, 5: V[0] ** 2}
    t('int', le(sum((cc[j] * L ** j for j in cc), arb(0)), L ** 7 / 4)); return b

# ---------- Lean data
def lean_list(txt, name):
    """the list `name` = [chunk_0, ...].flatten, chunks parsed strictly; every tuple of the file must be used exactly once"""
    txt = re.sub(r'/-.*?-/', '', txt, flags=re.S); txt = re.sub(r'--[^\n]*', '', txt)
    ch = {}
    for m in re.finditer(r'def (\w+) : List \(ℕ × ℤ × ℤ\) := \[(.*?)\]', txt, flags=re.S):
        body = re.sub(r'\s+', '', m[2]); tup = re.findall(r'\((\d+),(-?\d+),(-?\d+)\)', body)
        if ','.join('(%s,%s,%s)' % x for x in tup) != body: raise ValueError('chunk syntax ' + m[1])
        ch[m[1]] = [tuple(map(int, x)) for x in tup]
    m = re.search(rf'def {name} : List \(ℕ × ℤ × ℤ\) :=\s*(.*?)(?:\n\n|\nend|\Z)', txt, flags=re.S); e = re.sub(r'\s+', ' ', m[1]).strip()
    if e.startswith('['): names = re.fullmatch(r'\[(.*)\]\.flatten', e)[1].split(', ')
    else: names = [x.strip(' ()') for x in e.split('++')]
    if sorted(names) != sorted(ch) or len(set(names)) != len(names): raise ValueError('chunks not used exactly once')
    out = [x for n in names for x in ch[n]]
    if len({x[0] for x in out}) != len(out): raise ValueError('mode twice')
    return out
def lean_q(txt, name):
    m = re.search(rf'def {name} : ℚ := (-?[\d.]+)(?: / (\d+))?\s*\n', txt); return Fr(m[1]) / Fr(m[2] or 1)
def lean():
    r = lambda f: open(LEAN + f, encoding='utf8').read(); g, e, s = r('C1/Gamma0Data.lean'), r('Cert4Split/End96Data.lean'), r('Cert4Split/Statements.lean')
    d = {k: lean_q(g, k) for k in ('L0_q', 'b2_lo_q', 'b2_hi_q')}; d.update({k: lean_q(e, k) for k in ('sigma96_q', 'L96_lo_q', 'L96_hi_q')})
    d['e96'] = [Fr(x.strip()) for x in re.search(r'def e96 : Fin 5 → ℚ := !\[([^\]]+)\]', s)[1].split(',')]
    d['g'] = lean_list(g, 'gamma0Modes'); d['m96'] = lean_list(e, 'modes96'); return d
def dyv(m, e): return arb((m, e))
