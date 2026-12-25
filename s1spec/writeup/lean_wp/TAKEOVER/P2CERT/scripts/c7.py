"""[cert] C7 switch at tau_a: u = theta_true(t_96, lam~ x) - theta~(tau_a, x) on [0, 1.9 l~], lam = lam~(tau_a).
theta_true(x) = a + th(a) - 3 pi/2, a = pi - s0 x, s0 = 2 pi lam~/L, |th^(j) - thbar96^(j)| <= e96_j (j = 0..4), L in [L96_lo, L96_hi].
The centre is a sine polynomial, so it is defined for all x; beyond l~ the base is extended by reflection.  Every x-cell: Taylor polynomial of the
centre with tail sum |u_n| (n s0)^(K+1) d^(K+1-j)/(K+1-j)!, minus the exact base polynomial; sups by coefficient sums, L2 norms by exact integrals
times the sup of the weight on the cell.     usage: c7.py OUTFILE [--mode n q]  (negative test: mode n of the centre changed by q)"""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from quad import *
import slabc as SC, re
CK = S4 + '/t3/p1/ckpt/slab_00096.json'
NEED = dict(N0=arb('1e-14'), N4=arb('1e-8'), l=arb('1e-16'), the=arb('1e-15'))
E96 = [arb(v) for v in ('4.5754046918e-15', '4.6775304378e-13', '6.8620782601e-11', '1.2812898986e-8', '2.9634409772e-6')]
K, DX = 36, F(1, 4)                                                         # Taylor degree, cell half width at most DX
j2 = lambda v: arb(int(v[0])) * arb(2) ** int(v[1])
def main(out, mode=None):
    r = json.load(open(CK)); U = [arb(0)] + [j2(v) for v in r['xbar']]; cnt = len(U)
    if mode: U[mode[0]] += mode[1]
    Lm, Lr = j2(r['L'][:2]), j2(r['L'][2:]); L = Lm + arb(0, 1) * Lr
    B = base(2); st = st0(); ELS = []
    for e in range(B.N):
        A = SC.std_element(B, e, st); st = nxt(A)
        ELS.append((B.x[e](TCA), B.h[e](TCA), [sum((q * TCA ** m for m, q in enumerate(A[n].P)), arb_poly([0])) for n in ('th', 'kap', 'kx', 'kxx', 'kxxx')]))
    lam = B.lnlam(TCA).exp(); ell = B.ell(TCA); the = st['the'](TCA); ctx.prec = 192
    s0 = 2 * arb.pi() * lam / L; lt = L / 2 / lam
    sm = arb(s0.mid()); ds = abs(s0 - sm).upper()
    NZ = [n for n, c in enumerate(U) if n and not c.is_zero()]
    MS = [arb_mat([[U[n] * (arb(n) * sm) ** m if m % 2 == q else arb(0) for n in NZ] for m in range(K + 1)]) for q in (0, 1)]
    def centre(xs):
        """x-derivatives 0..K of the centre at the points xs (list of lists): matrix product, no Horner recursion in e^{ia}"""
        al = [arb.pi() - sm * x for x in xs]; Sn, Cs = arb_mat([[(a * n).sin() for a in al] for n in NZ]), arb_mat([[(a * n).cos() for a in al] for n in NZ])
        Ev, Od = MS[0] * Sn, MS[1] * Cs; o = []
        for i, a in enumerate(al):
            C = [(Ev[m, i] if m % 2 == 0 else Od[m, i]) * (1, -1, -1, 1)[m % 4] for m in range(K + 1)]   # d^m sin -> sin, cos, -sin, -cos; times (-1)^m for x
            C[0] += a - 3 * arb.pi() / 2; C[1] -= sm; o.append(C)
        return o
    T0 = sum((abs(c) * (arb(n) * s0.upper()) ** (K + 1) for n, c in enumerate(U)), arb(0)).upper()
    Mx = 1.9 * float(ell.mid()) ; XE = ell * 19 / 10
    # sup over all a of |(d/dx)^{j+1} centre| (coefficient sums), for the change s0 mid -> true s0: |d/ds [..]| <= x sup|f^(j+1)|/s + j sup|f^(j)|/s handled by local Taylor data below
    N = [arb(0)] * 5; NB = [arb(0)] * 5; NBin = [arb(0)] * 5; Nin = [arb(0)] * 5; sup = [arb(0)] * 5; zsup = [arb(0)] * 5; ncell = 0; TM = arb(0)
    def zt(X): z = (X / ell - F(102, 100)) / F(88, 100); return arb(1) if z.upper() < 0 else (None if z.lower() > 1 else 1 - (lambda t: t ** 3 * (10 - 15 * t + 6 * t * t))(z.lower().max(arb(0))))
    def wsup(Xl, Xh, j, zone):
        """sup over [Xl,Xh] of w sigma^j zeta^(2 for j = 0, 8 for j = 4, 2+3j/2 between)"""
        best = arb(0); X = (Xl + Xh) / 2 + arb(0, 1) * (Xh - Xl) / 2; lo, hi = float(Xl.lower()), float(Xh.upper())
        for q in range(8):
            a_ = float(ND[q].p); b_ = float(ND[q + 1].p) if q < 7 else 1e99
            if hi >= a_ and lo <= b_: best = best.max((-phi(X.max(arb(1)) if q == 7 else X, q)).exp().upper())
        z = zt(Xl)
        if z is None: return arb(0)
        return best * sig(X).upper() ** j * z.upper() ** (2 + (3 * j) // 2)
    def cell(xc, d, bp, zone, C):
        """centre xc, half width d (arb), bp[j](v) = base j-th derivative in v = (x-xc)/d"""
        nonlocal ncell, TM
        ncell += 1
        for j in range(5):
            c = [C[j + m] / arb(m + 1).gamma() * d ** m for m in range(K + 1 - j)]
            p = arb_poly(c); rem = (T0 * d ** (K + 1 - j) / arb(K + 2 - j).gamma()).upper()
            # true s0 instead of sm: f(x) = g(s0 x) => |change| <= (ds/s)(|x| sup|f^(j+1)| + j sup|f^(j)|), sup over a slightly larger cell (same Taylor data, + rem)
            nx = p.derivative(); s1 = T.tsup(nx) / d + rem * (K + 1) / d; s2 = T.tsup(p) + rem
            chg = (ds / sm * F(101, 100) * ((xc + d) * s1 + j * s2)).upper(); TM = TM.max(rem)
            q = p - bp[j]; er = (rem + chg).upper(); S = (T.tsup_sub(q, -1, 1, 16) + er).upper()
            sup[j] = sup[j].max(S) if not zone else sup[j]; zsup[j] = zsup[j].max(S) if zone else zsup[j]
            g = (q * q).integral(); I = ((g(arb(1)) - g(arb(-1))) * d).upper(); I = (I.sqrt() + er * (2 * d).sqrt()) ** 2
            W = wsup(xc - d, xc + d, j, zone); N[j] += (W * I).upper(); NB[j] += (W * 2 * d).upper() if 0 else arb(0)
            if not zone: Nin[j] += (W * I).upper()
            k4 = 8; b = arb(0)
            for m in range(k4): a0 = xc - d + 2 * d * m / k4; b += wsup(a0, a0 + 2 * d / k4, j, zone) * 2 * d / k4
            NB[j] += b.upper(); NBin[j] += b.upper() if not zone else 0
    todo = []
    for zone in (False, True):
        for (xl, h, P) in (ELS if not zone else ELS[::-1]):
            if zone and (2 * ell - xl - h - XE) > 0: continue
            nc = max(1, int(float((h / 2 / DX).upper())) + 1)
            for m in range(nc):
                sc, sr = arb(-1) + F(2 * m + 1, nc), F(1, nc); xc = xl + h * (1 + sc) / 2; d = (h * sr / 2)
                if not zone: bp = [p(arb_poly([sc, sr])) for p in P]
                else:
                    if (2 * ell - xc - d - XE) > 0: continue
                    q = [p(arb_poly([sc, -sr])) for p in P]; xc = 2 * ell - xc; bp = [2 * the - q[0], q[1], -q[2], q[3], -q[4]]
                todo.append((xc, d, bp, zone))
    for b in range(0, len(todo), 64):
        for t, C in zip(todo[b:b + 64], centre([t[0] for t in todo[b:b + 64]])): cell(*t, C)
    s4 = [e * s0 ** j for j, e in enumerate(E96)]
    cen = [v.sqrt() for v in N]; bal = [s4[j] * NB[j].sqrt() for j in range(5)]
    dl = abs(lt - ell) / ell
    # theta_e of the true curve = theta(l) = a(0) + th(0) - 3pi/2 with th odd: th(0) = 0
    dth = abs(-3 * arb.pi() / 2 - the)
    N0, N4 = cen[0] + bal[0], cen[4] + bal[4]
    res = dict(cert='C7', mode=str(mode), N0=up(N0), N4=up(N4), room_N0=dn(NEED['N0'] / N0, 5), room_N4=dn(NEED['N4'] / N4, 5), centre_norms=[up(v, 5) for v in cen], centre_norms_on_0_l=[up(v.sqrt(), 5) for v in Nin],
               ball_norms=[up(v, 5) for v in bal], ball_norms_on_0_l=[up(s4[j] * NBin[j].sqrt(), 5) for j in range(5)], sup_centre_minus_base_0_l=[up(v, 5) for v in sup], sup_zone=[up(v, 5) for v in zsup], ball_x_units=[up(v, 6) for v in s4],
               rel_l=up(dl, 5), theta_e=up(dth, 5), ell=[dn(ell, 20), up(ell, 20)], lam=[dn(lam, 25), up(lam, 25)], s0=[dn(s0, 15), up(s0, 15)], taylor_tail_max=up(TM, 4), cells=ncell, modes=cnt - 1,
               ok=dict(N0=bool(N0 <= NEED['N0']), N4=bool(N4 <= NEED['N4']), l=bool(dl <= NEED['l']), theta_e=bool(dth <= NEED['the'])), sha_ckpt=sha(CK), sha_slab2=sha(polfile(2)))
    json.dump(res, open(out, 'w'), indent=0); print(json.dumps(res, indent=0))
if __name__ == '__main__':
    a = sys.argv[1:]; main(a[0], (int(a[2]), arb(a[3])) if len(a) > 2 else None)
