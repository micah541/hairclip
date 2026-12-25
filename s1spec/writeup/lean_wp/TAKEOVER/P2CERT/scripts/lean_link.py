"""[cert] Mechanical link: the definitions of the base in Lean (text of P2K/Base.lean, P2K/Spline.lean, read by leaneval.py) against the reader used by C0-C7
(step4/t6/base.py + p2/t6c/slabc.std_element through common.py).  For every slab, every element, every time of the slab.
Lean side: SlabData built from the stored numbers; every quantity is a Taylor model on s in [-1,1] with its derivative (own arithmetic, leaneval.TM: products, reciprocal,
square and cube roots with proved remainders).  Program side: Taylor models of the reader.  The comparison holds for all s.
Element quantities are compared at the moving points x_e + u h_e, u = i/11 (i = 0..11): both sides are polynomials of degree <= 11 in u, so this decides the element
(factor <= LEB = the Lebesgue constant of these nodes, computed).
Compared: knots, l, ln lam, c, theta(l), theta at the points (integral of kB by the exact 12-point rule), kappa and 4 derivatives through `el`; through kB, with its case
distinctions, at u = 1/2 of every element, and beyond l; time derivative of kappa at fixed x.
usage: lean_link.py OUTFILE first last [--neg K]   (--neg: negative tests, the Lean text is changed in one place)"""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import *
import slabc as SC, time, types, leaneval as LE
from math import comb
TM = LE.TM
def ser(z): return TM.of(LE.real(z))
def dist(co, tp):
    """sup over s in [-1,1] of |Lean - program|"""
    return fin(LE.sab((co.v if isinstance(co, TM) else co) - tp))
def size(tp): return fin(sum((abs(v).upper() for v in tp.coeffs()), arb(0)).upper())
NODES = [F(i, 11) for i in range(12)]
def lagr():
    """rows: integral over [0, u_i] of the Lagrange basis, exact rationals; and the Lebesgue constant (sum of the sup of the basis functions by coefficients on 11 cells)"""
    from flint import fmpq_poly
    B = []
    for j in range(12):
        p = fmpq_poly([1])
        for k in range(12):
            if k != j: p = p * fmpq_poly([fmpq(-k, 11), 1]) * (1 / fmpq(j - k, 11))
        B.append(p)
    W = [[arb(p.integral()(fmpq(i, 11))) for p in B] for i in range(12)]; leb = arb(0)
    for m in range(176):
        t = arb_poly([F(2 * m + 1, 352), F(1, 352)]); leb = leb.max(sum((sum((abs(v).upper() for v in arb_poly([arb(c) for c in p.coeffs()])(t).coeffs()), arb(0)) for p in B), arb(0)).upper())
    return W, leb
W12, LEB = lagr()
def lean_data(B):
    """SlabData from the stored numbers (balls)"""
    R = B.R; n, N = B.n, B.N; nrm = [arb(fmpq(v.numerator, v.denominator)) for v in B.nrm]; pad = lambda p, q=1: [c * q for c in p.coeffs()] + [arb(0)] * (9 - len(p.coeffs()))
    zero = [arb(0)] * 9; nd = {}; bb = {}
    for j in range(N + 1):
        for m in range(5):
            g = R.L[j, m] if j < N else R.L[N - 1, 5 + m]; nd[j, m] = pad(B.Y[g], 1 / nrm[m]) if g >= 0 else zero
    for e in range(N):
        y0, y1 = (pad(B.Y[R.L[e, 10 + i]], 1 / nrm[10 + i]) for i in (0, 1)); bb[e, 0] = [a - b for a, b in zip(y0, y1)]; bb[e, 1] = [2 * b for b in y1]      # Legendre 1, 2u-1
    D = types.SimpleNamespace(nC=len(B.mesh.C), tk=lambda j: arb(float(B.mesh.xtip[j])), C=lambda j: arb(float(B.mesh.C[j])), K0=arb(rep.K0), lc=lambda r: pad(B.ell)[r], gc=lambda r: pad(B.lnlam)[r],
                              nd=lambda j: lambda m: lambda r: nd[j, m][r], bb=lambda e: lambda i: lambda r: bb[e, i][r])
    assert N == 41 + D.nC and len(B.mesh.xtip) == 41 and B.P == 11; return D
def slab(i, E, els=None):
    B = base(i); E.D = lean_data(B); E.fresh(); st = st0(); N = B.N; w = {}; s = TM(arb_poly([0, 1]), arb_poly([1])); fs = lambda nm: E.name(nm, {})(s)
    def cmp_(nm, co, tp, sc=None):
        r = (dist(co, tp) / (sc if sc is not None else size(tp))).upper(); w[nm] = amax(w.get(nm), r)
    for j in range(N + 1): cmp_('knots', ser(fs('D.x')(j)), B.x[j], arb(1))
    cmp_('l', fs('D.l'), B.ell); cmp_('lnlam', fs('D.lam').log_, B.lnlam); cmp_('c', ser(fs('D.c')), B.c, arb(1))
    X, V, l = fs('D.x'), fs('D.v'), fs('D.l'); p, q = (lambda e: E.fn('SlabData.pol', {})(E.D.bb(e)(0))(s)), (lambda e: E.fn('SlabData.pol', {})(E.D.bb(e)(1))(s)); th0 = ser(0)
    kB = fs('D.k')
    for e in range(N):
        A = SC.std_element(B, e, st); st = nxt(A)
        if els is not None and e not in els: th0 = None
        else:
            Kn = ('kap', 'kx', 'kxx', 'kxxx', 'k4'); el = E.fn('el', {})(X)(V)(p)(q)(e); h = ser(fs('D.h')(e)); ys = [ser(X(e) + u * h) for u in NODES]
            sc = [size(arb_poly([A[n].coef_sum_t(j) for j in range(len(A[n].P))])).max(arb('1e-6')) for n in Kn]; ks = [[ser(el(j)(y)) for y in ys] for j in range(5)]
            for a, u in enumerate(NODES):
                sg = arb(2 * u - 1)
                for j in range(5): cmp_(f'k{j}', ks[j][a], A[Kn[j]].at(sg), sc[j])
                cmp_('kt', (ks[0][a].d - LE.tr_(ks[1][a].v * ys[a].d)) * (2 / B.dt), A['kt'].at(sg), arb(1))          # d/dtau at fixed x
                if th0 is not None: t1 = th0 + h * sum((ks[0][m] * W12[a][m] for m in range(12)), ser(0)); cmp_('th', t1, A['th'].at(sg) + arb.pi() / 2, arb(1))
            if th0 is not None: th0 = t1
            ym = ser(X(e) + F(1, 2) * h)
            for j in range(5):
                cmp_(f'kB{j}', ser(kB(j)(ym)), A[Kn[j]].at(arb(0)), sc[j])
                if e >= N - 25: cmp_(f'refl{j}', ser(kB(j)(2 * l - ym)), A[Kn[j]].at(arb(0)) * (-1) ** j, sc[j])
    if th0 is not None: cmp_('theta_l', th0, st['the'] + arb.pi() / 2, arb(1))
    return w
NEG = {'1': ('HL-bubble', 'Spline.lean', '5 * a 4 / 24 + 126 * b 0', '5 * a 4 / 24 + 125 * b 0'), '2': ('H', 'Base.lean', '√(D.h s (j - 1) * D.h s j)', '√(D.h s j * D.h s j)'), '3': ('v', 'Base.lean', '(m = 1 ∨ m = 3) then 0', '(m = 1 ∨ m = 3) then D.K0'),
       '4': ('rf', 'Spline.lean', '(-1) ^ j * f j (2 * l - x)', '1 ^ j * f j (2 * l - x)'), '5': ('c', 'Base.lean', 'D.K0 ^ 2 * D.k s 2 0', 'D.K0 ^ 3 * D.k s 2 0')}
if __name__ == '__main__':
    a = sys.argv[1:]; E = None; nm = None
    if '--neg' in a:
        k = a.index('--neg'); nm, fl, x, y = NEG[a[k + 1]]; a = a[:k]; o0 = LE.rd
        def rd(f, sh): t = o0(f, sh); assert f != fl or t.count(x) == 1, (fl, x, t.count(x)); return t.replace(x, y) if f == fl else t
        LE.rd = rd
    E = LE.load(None); f = a[0]; done = set(json.loads(l)['slab'] for l in open(f)) if os.path.exists(f) else set(); TOL = arb('1e-15')
    for i in range(int(a[1]), int(a[2]) + 1):
        if i in done: continue
        t0 = time.time(); w = slab(i, E); d = dict(slab=i, neg=nm, lebesgue=up(LEB, 4), rel={k: up(v, 3) if v > 0 else '0' for k, v in w.items()}, ok=all(bool(v * LEB <= TOL) for v in w.values()), lean=E.sha)
        open(f, 'a').write(json.dumps(d) + '\n'); print(json.dumps(d), round(time.time() - t0, 1), 's', flush=True)
