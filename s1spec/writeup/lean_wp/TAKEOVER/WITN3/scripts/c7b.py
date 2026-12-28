"""[cert] C7 in the form of the Lean structure `P2W3.StartCert` (L/P2W3/Start.lean).
One length L = L96_lo (the shift to every L in [L96_lo, L96_hi] is a Lean lemma).  a0 = 2 pi lam/L96_lo.  Cells x_0 = 0 < ... < x_n = 1.9 l; on each open cell
  S0 >= |CE a0 0 y - rf th 0 y|, S4 >= |CE a0 4 y - rf th 4 y|   (Taylor polynomial of the sine sum with explicit tail minus the exact base polynomial, reflected base for y > l)
  V0 >= w(x_j) cz(x_j)^2,  V4 >= w(x_j) sg(x_{j+1})^4 cz(x_j)^8
all printed as decimals rounded up; the sums are then checked with exact rationals (interval widths dx rounded up).      usage: c7b.py OUT [--mode n q]"""
import sys, os, json; HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE + '/../../P2CERT/scripts')
from quad import *
import slabc as SC
from fractions import Fraction as Fr
CK = S4 + '/t3/p1/ckpt/slab_00096.json'
K, DX = 36, F(1, 16)
E0, E4 = Fr('4.5754046918e-15'), Fr('2.9634409772e-6')
j2 = lambda v: arb(int(v[0])) * arb(2) ** int(v[1])
def q_up(v, d=12):
    """decimal string >= v"""
    u = v.upper(); assert u.is_finite()
    if not u > 0: return '1e-60'
    s = up(u, d); assert bool(arb(s) >= v), (s, v); return s
def main(out, mode=None):
    r = json.load(open(CK)); U = [arb(0)] + [j2(v) for v in r['xbar']]
    if mode: U[mode[0]] += mode[1]
    L = arb(32096425903865908224917557402882526779) / arb(664613997892457936451903530140172288)
    B = base(2); st = st0(); ELS = []
    for e in range(B.N):
        A = SC.std_element(B, e, st); st = nxt(A)
        ELS.append((B.x[e](TCA), B.h[e](TCA), [sum((q * TCA ** m for m, q in enumerate(A[n].P)), arb_poly([0])) for n in ('th', 'kxxx')]))
    lam = B.lnlam(TCA).exp(); ell = B.ell(TCA); the = st['the'](TCA); ctx.prec = 192
    s0 = 2 * arb.pi() * lam / L; sm = arb(s0.mid()); ds = abs(s0 - sm).upper(); XE = ell * 19 / 10
    NZ = [n for n, c in enumerate(U) if n and not c.is_zero()]
    MS = [arb_mat([[U[n] * (arb(n) * sm) ** m if m % 2 == q else arb(0) for n in NZ] for m in range(K + 1)]) for q in (0, 1)]
    def centre(xs):
        al = [arb.pi() - sm * x for x in xs]; Sn, Cs = arb_mat([[(a * n).sin() for a in al] for n in NZ]), arb_mat([[(a * n).cos() for a in al] for n in NZ])
        Ev, Od = MS[0] * Sn, MS[1] * Cs; o = []
        for i, a in enumerate(al):
            C = [(Ev[m, i] if m % 2 == 0 else Od[m, i]) * (1, -1, -1, 1)[m % 4] for m in range(K + 1)]
            C[0] += a - 3 * arb.pi() / 2; C[1] -= sm; o.append(C)
        return o
    T0 = sum((abs(c) * (arb(n) * s0.upper()) ** (K + 1) for n, c in enumerate(U)), arb(0)).upper()
    def z(X):
        t = (X / ell - F(51, 50)) / F(22, 25)
        if t.upper() < 0: return arb(1)
        t = t.max(arb(0)).min(arb(1)); return (1 - t ** 3 * (10 - 15 * t + 6 * t * t)).max(arb(0))
    def w(X):
        b = arb(0); lo, hi = float(X.lower()), float(X.upper())
        for q in range(8):
            a_ = float(ND[q].p); b_ = float(ND[q + 1].p) if q < 7 else 1e99
            if hi >= a_ - 1e-9 and lo <= b_ + 1e-9: b = b.max((-phi(X.max(arb(1)) if q == 7 else X, q)).exp().upper())
        return b
    todo = []; cells = []
    for zone in (False, True):
        for (xl, h, P) in (ELS if not zone else ELS[::-1]):
            nc = max(1, int(float((h / 2 / DX).upper())) + 1)
            for m in (range(nc) if not zone else range(nc - 1, -1, -1)):
                sc, sr = arb(-1) + F(2 * m + 1, nc), F(1, nc); xc = xl + h * (1 + sc) / 2; d = h * sr / 2; a, b = xl + h * F(m, nc), xl + h * F(m + 1, nc)
                if not zone: bp = [p(arb_poly([sc, sr])) for p in P]
                else:
                    if (2 * ell - b - XE) > 0: continue
                    q = [p(arb_poly([sc, -sr])) for p in P]; xc = 2 * ell - xc; bp = [2 * the - q[0], -q[1]]; a, b = 2 * ell - b, 2 * ell - a
                    if not (b - XE) < 0: b = XE
                todo.append((xc, d, bp, a, b))
    def cell(xc, d, bp, a, b, C):
        S = []
        for j, q0 in ((0, bp[0]), (4, bp[1])):
            c = [C[j + m] / arb(m + 1).gamma() * d ** m for m in range(K + 1 - j)]; p = arb_poly(c); rem = (T0 * d ** (K + 1 - j) / arb(K + 2 - j).gamma()).upper()
            s1 = T.tsup(p.derivative()) / d + rem * (K + 1) / d; s2 = T.tsup(p) + rem
            chg = (ds / sm * F(101, 100) * ((xc + d) * s1 + j * s2)).upper()
            S.append((T.tsup_sub(p - q0, -1, 1, 16) + rem + chg).upper())
        wa, za = w(a), z(a)
        return dict(dx=q_up(b - a, 15), S0=q_up(S[0]), S4=q_up(S[1]), V0=q_up(wa * za ** 2), V4=q_up(wa * sig(b) ** 4 * za ** 8))
    for i in range(0, len(todo), 64):
        for t, C in zip(todo[i:i + 64], centre([t[0] for t in todo[i:i + 64]])): cells.append(cell(*t, C))
    # chaining of the ends: every cell starts at the end of the one before
    chain = all((abs(t[3] - s[4])).upper() < arb('1e-25') for s, t in zip(todo, todo[1:])) and bool(abs(todo[-1][4] - XE) < arb('1e-25')) and bool(abs(todo[0][3]) < arb('1e-25'))
    Q = [{k: Fr(v) for k, v in c.items()} for c in cells]; e0, e4 = Fr('1e-16'), Fr('1e-13')
    c0, t0, c4, t4 = Fr('2e-16'), Fr('8.2e-15') / E0, Fr('1e-9'), Fr('4e-10')
    ra4 = Fr(q_up((s0 ** 4), 15))
    s = dict(C0=sum(c['V0'] * (c['S0'] + e0) ** 2 * c['dx'] for c in Q), T0=sum(c['V0'] * c['dx'] for c in Q), C4=sum(c['V4'] * (c['S4'] + e4) ** 2 * c['dx'] for c in Q), T4=sum(c['V4'] * c['dx'] for c in Q))
    f = lambda x: float(x) ** .5
    lt = [arb(Fr_) / 2 / lam for Fr_ in ()]
    N = dict(c0=f(s['C0']), b0=f(s['T0']) * float(E0), c4=f(s['C4']), b4=f(s['T4']) * float(E4) * float(ra4))
    Lh = arb(32096425903865910166179164049169174075) / arb(664613997892457936451903530140172288)
    res = dict(cert='C7b', cells=len(cells), chain=chain, norms=N, N0=N['c0'] + N['b0'], N4=N['c4'] + N['b4'], sqrtT0=f(s['T0']), sqrtT4=f(s['T4']), a0=up(s0, 15), rel_l=up(max(abs(L / 2 / lam - ell), abs(Lh / 2 / lam - ell)) / ell, 5), lam=up(lam, 12), ell=up(ell, 12),
               supS0=max(float(c['S0']) for c in Q), supS4=max(float(c['S4']) for c in Q), sha_ckpt=sha(CK), sha_slab2=sha(polfile(2)), data=cells)
    json.dump(res, open(out, 'w'), indent=0); res.pop('data'); print(json.dumps(res, indent=0))
if __name__ == '__main__':
    a = sys.argv[1:]; main(a[0], (int(a[2]), arb(a[3])) if len(a) > 2 else None)
