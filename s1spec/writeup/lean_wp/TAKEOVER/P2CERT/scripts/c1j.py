"""[cert] C1(6): jumps of the base at the 178 joints.  usage: c1j.py OUTFILE first last [--bump q] (negative test: k0 of the right slab multiplied by 1+q)
Slab i at s=1 against slab i+1 at s=-1.  Both kappa are piecewise polynomials of x; every overlap of two elements lies (up to a slack eps <= 1e-20) inside one element of each;
there both polynomials are rewritten in one variable and subtracted.  In the slack |k_j^a - k_j^b| changes by at most 2 eps sup|k_{j+1}| (C1(1): 10.4 for j=0, 2770 for j=3).
Zone x > l: k_j(x) = (-1)^j k_j(2l-x): change of 2l costs 2|dl| sup|k_{j+1}|;  th(x) = 2 the - th(2l-x)."""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from quad import *
import slabc as SC, base as BM, os
BM.PREC = 256; ctx.prec = 256
_ls = BM.load_slab
def _mid(p):                                     # THE base: midpoints of the stored balls (BASE.md), 256 bit arithmetic
    SP, d = _ls(p); SP.Yn = [[arb(v.mid()) for v in r] for r in SP.Yn]; d = dict(d); assert d['prec'] == 128; d['prec'] = 256; ctx.prec = 256; return SP, d
BM.load_slab = _mid
K1, K4 = arb('10.4'), arb(2770)
def side(i, t):
    B = base(i); st = st0(); r = []; ev = lambda P: sum((p * arb(t) ** n for n, p in enumerate(P.P)), arb_poly([0]))
    for e in range(B.N):
        A = SC.std_element(B, e, st); st = nxt(A); xl, h = B.x[e](arb(t)), B.h[e](arb(t)); r.append((xl, h, ev(A['kap']), ev(A['kxxx'])))
    return r, B.ell(arb(t)), B.lnlam(arb(t)) if hasattr(B, 'lnlam') else None, B
def cs(p): return sum((c.abs_upper() for c in p.coeffs()), arb(0))
if __name__ == '__main__':
    a = sys.argv[1:]; q = arb(0)
    if '--bump' in a: k = a.index('--bump'); q = arb(a[k + 1]); a = a[:k] + a[k + 2:]
    f = a[0]; done = set(json.loads(l)['joint'] for l in open(f)) if os.path.exists(f) else set()
    for i in range(int(a[1]), int(a[2]) + 1):
        if i in done: continue
        A, la, _, Ba = side(i, 1); C, lb, _, Bb = side(i + 1, -1); m = n = cnt = 0; eps = th = e3 = d0m = d3m = z3 = arb(0)
        dl = (la - lb).abs_upper(); L = la.upper().max(lb.upper())
        W4 = lambda x: (W0(x, 7) * sig(x) ** 4).upper()                                # w sg^4 increases for x >= 16; for x <= 16: w <= 1, sg <= 5
        while m < len(A) and n < len(C):
            (xa, ha, k0a, k3a), (xb, hb, k0b, k3b) = A[m], C[n]; ea, eb = xa + ha, xb + hb
            lo = xa if xa.mid() > xb.mid() else xb; hi = ea if ea.mid() < eb.mid() else eb; ln = hi - lo
            if fin(ln).mid() > 1e-18:
                g = lambda x, h: arb_poly([2 * (lo - x) / h - 1 + ln / h, ln / h]); da, dbb = g(xa, ha), g(xb, hb)
                c0, c3 = cs(k0a(da) - k0b(dbb) * (1 + q)), cs(k3a(da) - k3b(dbb)); cnt += 1; d0m, d3m = d0m.max(c0), d3m.max(c3)
                th += c0 * ln.upper(); hu = hi.upper(); e3 += c3 ** 2 * ln.upper() * (W4(hu) if hu > 17 else arb(625).max(W4(arb(17))))
                if not hu <= L * F(9, 100): z3 = z3.max(c3)
            de = (ea - eb).abs_upper()
            if de < arb('1e-20'): eps = eps.max(de); m += 1; n += 1
            elif ea < eb: m += 1
            else: n += 1
            if de < arb('1e-20') and ea < 39: assert de < arb('1e-40'), 'tip knots differ'
        full = m == len(A) and n == len(C)
        # slack intervals (x >= 39, at most cnt of length eps): |k0^a - k0^b| <= 2*5.61;  |k3^a - k3^b| <= d3 + 2 eps 2770/sg^(5/2), and w sg^4/sg^5 <= w <= 1
        th = (th + cnt * eps * F(1122, 100)).upper(); s = sig(L * F(9, 100)); dz = 2 * dl * 2770 / s ** 2 / s.sqrt()
        thz = 3 * th + 2 * dl * F(561, 100) + 2 * dl * F(561, 100); XX = F(19, 10) * L
        IW = sum(((W0(arb(ND[jj]) + (arb(ND[jj + 1]) - arb(ND[jj])) * (F(2 * u + 1, 80) + arb(0, 1) * F(1, 80)), jj) * (arb(ND[jj + 1]) - arb(ND[jj])) / 40 for jj in range(7) for u in range(40))), arb(0)) + W0(arb(16), 7) * 16 * F(2, 3)
        k3 = (2 * e3 + 2 * cnt * eps * (d3m ** 2 * W4(L) + (2 * eps * 2770) ** 2) + (z3 + dz) ** 2 * W4(XX) * XX).upper().sqrt()
        r = dict(joint=i, cells=cnt, full=full, th0_w=up(thz * IW.upper().sqrt(), 5), k3_om=up(k3, 5), l_rel=up(dl / lb.lower(), 5), sup_k0=up(d0m, 5), sup_k3=up(d3m, 5), eps=up(eps, 3))
        r['ok'] = bool(full) and bool(arb(r['th0_w']) <= arb('1e-30')) and bool(arb(r['k3_om']) <= arb('1e-15')) and bool(arb(r['l_rel']) <= arb('1e-30'))
        open(f, 'a').write(json.dumps(r) + '\n'); print(json.dumps(r), flush=True)
