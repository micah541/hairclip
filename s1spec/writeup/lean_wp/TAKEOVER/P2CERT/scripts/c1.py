"""[cert] C1 BaseNum, base-dependent part, whole slabs, x in [0, 1.9 l~] closed.  (weights-only part: c1w.py; joints: c1j.py)
(1) k_j^2 sg^(j+1) <= Kc_j^2, ((k^2)^(i))^2 sg^(i+2) <= KKc_i^2: exact polynomials in (s, tc) per element (Taylor models), adaptive boxes, range = centre + sum of the
    other coefficients.  Beyond l~: x = 2 l~ - y with |k_j(x)| = |k_j(y)|, |(k^2)^(i)(x)| = |(k^2)^(i)(y)|.
(3) damping d; (4) L2 norms by exact moments (zone: weight sup on subcells); (5) bracket, l|k| near l, ranges of l, c, D, theta_e'.
(Z) zone fields of P2/Fixed0.lean (C0, Zone0): A1, A3, A4 (with k-terms), kz, K3, K3z, e1, e2, H0..H2 (as hhOf of P2/Slab0.lean, window 2e-7 l, with d_e replaced by 1000 d_e in LamD and 2 by 2/1000).
usage: c1.py OUTFILE first last [--shrink q]  (negative test: the bounds of (1) multiplied by q)"""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from quad import *
import slabc as SC, time
KC = [arb(v) for v in ('5.61', '10.4', '31.6', '392', '2770')]; KKC = [arb(v) for v in ('31.5', '71.3', '262', '4340')]
TD = 14; MAXD = 13; TB = [arb(1)] + [arb(0, 1)] * 40; BP = T.BP   # TB: powers of a ball around 0 (python-flint gives nan for ball ** n)
_S = {}
def smat(J, l, m):
    """recentring matrix s = c + r v, c = -1 + (2m+1)/2^l, r = 2^-l:  row j -> coefficients of (c + r v)^j"""
    k = (J, l, m)
    if k not in _S:
        c, r = arb(2 * m + 1) / arb(2) ** l - 1, arb(1) / arb(2) ** l
        _S[k] = arb_mat([[c ** (j - n) * r ** n * comb(j, n) if n <= j else arb(0) for n in range(J)] for j in range(J)])
        if len(_S) > 6000: _S.clear(); return smat(J, l, m)
    return _S[k]
def rng(C):
    """(centre, sum of |other coefficients|) of a recentred coefficient matrix"""
    s = arb(0); L = C.entries()
    for v in L[1:]: s += v.abs_upper()
    return fin(L[0]), fin(s.upper())
class Box:
    """f (BP matrix in (tc, s)) on dyadic boxes of [-1,1]^2 (tc already mapped to the slab's own interval)"""
    def __init__(s, P): s.C = bpmat(P) if isinstance(P, BP) else P; s.M, s.J = s.C.nrows(), s.C.ncols()
    def on(s, l, a, b):
        if l == 0: return s.C
        return smat(s.M, l, a).transpose() * s.C * smat(s.J, l, b)
def upper(f, bound, cut=None, name=''):
    """prove f <= bound on all boxes; cut(l,a,b) True: the box is outside the domain.  returns (ok, largest centre value, boxes)"""
    st = [(0, 0, 0)]; top = None; n = 0
    while st:
        l, a, b = st.pop(); n += 1
        q = cut(l, a, b) if cut is not None else 0                                   # 1: outside, 0: inside, -1: meets the boundary
        if q == 1: continue
        c, r = rng(f.on(l, a, b))
        if c + r <= bound:
            v = float(c.mid()); top = v if top is None or (v > top and q == 0) else top; continue
        if l >= MAXD or (c.lower() > bound and q == 0): return False, float(c.mid()), n
        st += [(l + 1, 2 * a + i, 2 * b + j) for i in (0, 1) for j in (0, 1)]
    return True, (top if top is not None else -1e300), n
def rec_t(P, a0):
    """time variable mapped so that [a0, 1] becomes [-1, 1]"""
    if a0 is None: return P
    n = len(P.P); m, r = (a0 + 1) / 2, (1 - a0) / 2
    return BP([sum((P.P[j] * (m ** (j - k) * r ** k * comb(j, k)) for j in range(k, n)), arb_poly([0])) for k in range(n)], P.ex)
def rec_p(p, a0): return p if a0 is None else p(arb_poly([(a0 + 1) / 2, (1 - a0) / 2]))
def zt(z):
    """Z, Z', Z'' as functions of rho = X/l (derivatives in rho), z = (rho - 1.02)/.88 ball inside [0,1] after clipping"""
    lo, hi = z.lower().max(arb(0)), z.upper().min(arb(1)); z = (lo + hi) / 2 + arb(0, 1) * (hi - lo) / 2; d = F(88, 100); q = 1 - z
    return q ** 3 * (1 + 3 * z + 6 * z * z), -30 * z * z * q * q / d, -60 * z * q * (1 - 2 * z) / d ** 2
def slab(i, shrink=None):
    a0 = TCA if i == 2 else None; B = base(i); D = B.D; st = st0(); els = []; q = arb(1) if shrink is None else arb(shrink)
    tr = lambda P: rec_t(P, a0).ttrunc(TD)
    ell = rec_p(B.ell, a0); il = T.tpow(ell, -1, TD); lb = T.trange(ell); cT = rec_p(B.c, a0); cb = T.trange(cT)
    out = {}; bad = []; nb = 0; top = {}
    def rec(name, ok, v):
        if not ok: bad.append(name)
        top[name] = max(top.get(name, -1e300), v)
    # elements
    for e in range(B.N):
        A = SC.std_element(B, e, st); els.append((e, [tr(A[n]) for n in ('kap', 'kx', 'kxx', 'kxxx', 'k4')], tr(A['x']), tr(A['Q']), rec_p(B.h[e], a0), rec_p(B.x[e], a0))); st = nxt(A)
    Ql = T.ttrunc(rec_p(st['Qe'], a0), TD); Dd = rec_p(B.elld - T.tmul(B.c, B.ell, D) + st['Qe'], a0); tep = rec_p(st['the'].derivative() * (2 / B.dt), a0)
    QL = T.tmul(Ql, il, TD); Db = T.tsup_sub(Dd, -1, 1, 64)
    L2 = {k: arb(0) for k in ('dk', 'xk', 'kw', 'qR', 'qF', 'K3', 'K3z', 'kz', 'e1', 'e2', 'H0', 'H1', 'H2')}; ksup = []
    tb = arb(0, 1)
    for e, k, x, Qe, h, xe in els:
        xr = T.trange(xe + h * F(1, 2)) + arb(0, 1) * T.trange(h) / 2
        ksup.append([k[m].sup() for m in range(3)])
        zone = not bool(T.trange(xe + h) < lb * F(1, 10))
        k2 = [k[a].mul(k[b], TD) for a, b in ((0, 0), (0, 1), (1, 1), (0, 2), (1, 2), (0, 3))]; two = lambda P, c: P.scale(arb(c))
        kk = [k2[0], two(k2[1], 2), two(k2[2], 2) + two(k2[3], 2), two(k2[4], 6) + two(k2[5], 2)]
        dl = BP.from_tp(ell) - x; X = BP.from_tp(ell) + dl; one = BP.from_tp(T.tconst(arb(1)))
        rat = Box(x.tmul(il, TD)) if zone else None
        def cutz(l, a, b):
            c, r = rng(rat.on(l, a, b)); return 1 if c + r < F(1, 10) else (0 if c - r >= F(1, 10) else -1)
        for side in ((0, x), (1, X)) if zone else ((0, x),):
            zz, Y = side; sg = one + Y.mul(Y, TD).scale(F(1, 64)); sp = [None, sg]
            for m in range(4): sp.append(sp[-1].mul(sg, TD))
            cut = cutz if zz else None
            for j in range(5):
                ok, v, n = upper(Box(k[j].mul(k[j], TD).mul(sp[j + 1], TD)), (KC[j] * q) ** 2, cut); nb += n; rec(f'K{j}', ok, v)
            for m in range(4):
                ok, v, n = upper(Box(kk[m].mul(kk[m], TD).mul(sp[m + 2], TD)), (KKC[m] * q) ** 2, cut); nb += n; rec(f'KK{m}', ok, v)
            # damping: d + 9/50 <= .45/sg^2; for x >= 16 the Q-term is dropped (W'/W >= 0) and 1/2 c x W'/W = c(11/4 - 4/sg)
            if e >= 40 or float(XT[e]) >= 16:
                cc = BP.from_tp(cT.truncate(TD + 1) if hasattr(cT, 'truncate') else cT)
                P = (k2[2].scale(F(7, 2)) + one.scale(F(9, 50)) - cc.scale(F(3, 4))).mul(sp[2], TD) - cc.scale(arb(4)).mul(sg, TD)
                ok, v, n = upper(Box(P), F(45, 100), cut); nb += n; rec('damp_out', ok, v)
            else:
                todo = [(arb(-1) + F(2 * m, 16), arb(-1) + F(2 * m + 2, 16), 0) for m in range(16)]; okk = True; mx = -9.
                while todo:
                    a, b, lv = todo.pop(); s = (a + b) / 2 + arb(0, 1) * (b - a) / 2; g = arb_poly([(a + b) / 2, (b - a) / 2]); ev = lambda P: T.trange(sum((p(g) * TB[n] for n, p in enumerate(P.P)), arb_poly([0])))
                    xb = arb(XT[e]) + (arb(XT[e + 1]) - arb(XT[e])) * (1 + s) / 2; lo, hi = float(xb.lower()), float(xb.upper()); sgb = sig(xb); val = None
                    for w_ in range(8):
                        if hi >= float(ND[w_].p) and (w_ == 7 or lo <= float(ND[w_ + 1].p)):
                            dl_ = -dphi(xb, w_) + xb / 8 / sgb; val = amax(val, ((ev(k[1]) * ev(k[1]) - cb) * F(7, 2) + (cb * xb - ev(Qe)) * dl_ / 2 + F(9, 50) - F(45, 100) / sgb ** 2).upper())
                    if val <= 0: mx = max(mx, float(val)); continue
                    if lv > 10: okk = False; mx = float(val); break
                    todo += [(a, (a + b) / 2, lv + 1), ((a + b) / 2, b, lv + 1)]
                rec('damp_in', okk, mx)
        # bracket (y in [.1,.98] l): -(Q(y) - y Q(l)/l - X D/l) <= -1/100
        if zone:
            def cutb(l, a, b):
                c, r = rng(rat.on(l, a, b)); return 1 if c + r < F(1, 10) or c - r > F(98, 100) else (0 if c - r >= F(1, 10) and c + r <= F(98, 100) else -1)
            ok, v, n = upper(Box(x.tmul(QL, TD) - Qe), -F(1, 100) - F(19, 10) * Db, cutb); nb += n; rec('bracket', ok, v)
            def cutl(l, a, b): c, r = rng(rat.on(l, a, b)); return 1 if c + r < F(499, 500) else (0 if c - r >= F(499, 500) else -1)
            for sgn in ((1,) if els[-1][1][0].at(arb(1)).coeffs()[0] < 0 else (-1,)):
                ok, v, n = upper(Box(k[0].tmul(ell * sgn, TD)), arb(-19), cutl); nb += n
                fin(v)
                if v > -1e299 or not ok: rec('lk', ok, v)
    for KT, NS in ((1, 24),) if a0 is not None else ((4, 8), (4, 24), (16, 24)):              # time pieces, zone subcells; refined only if a norm fails
      L2 = {n: arb(0) for n in L2}; Ak = arb(0)
      # L2 norms
      for ip, (tbp, lo, hi) in enumerate(pieces(KT)):
          N = {k: Z0 for k in L2}; key = ('c1', KT, ip, str(a0)); tr_ = lambda v: v if a0 is None else (a0 + 1) / 2 + (1 - a0) / 2 * v
          tbr = tr_(tbp); lbp = T.trange(loc(ell, lo, hi)); kml = None
          kbs = {}
          for e, k, x, Qe, h, xe in els:
              zn = not bool(T.trange(loc(xe + h, lo, hi)) < lbp / 11)
              for m in range(NS):
                  a, b = arb(-1) + F(2 * m, NS), arb(-1) + F(2 * m + 2, NS)
                  kbs[e, m] = [T.tsup(sum((p(arb_poly([(a + b) / 2, (b - a) / 2])) * TB[n] for n, p in enumerate(k[r_].P)), arb_poly([0]))) for r_ in range(5)] if zn else ksup[e] + [None, None]
          for e, k, x, Qe, h, xe in els:
              hh = loc(h * F(1, 2), lo, hi); hb = T.trange(hh); xk = x.mul(k[0], TD); f4 = x.mul(k[4], TD) + k[3].scale(arb(4))
              GG = {n: bpmat(p.mul(p, 2 * TD)) for n, p in dict(dk=k[1], xk=xk, kw=k[0], qR=k[2], qF=f4, K3=k[3]).items()}; xb = T.trange(loc(xe, lo, hi))
              for n, W in (('dk', 'wi'), ('xk', 'w'), ('kw', 'w'), ('qR', 'w4'), ('qF', 'w4'), ('K3', 'wi')):
                  G = GG[n]; N[n] = N[n] + T.tmul(ldot(G, moments(W, B, e, tbr, G.ncols()), lo, hi, (G.nrows(),) + key), hh, 30)
              if bool(xb + 2 * hb < lbp / 10): continue
              # zone, X = 2 l - y; weight sups on NS subcells
              for m in range(NS):
                  a, b = arb(-1) + F(2 * m, NS), arb(-1) + F(2 * m + 2, NS); s = (a + b) / 2 + arb(0, 1) * F(1, NS); y = xb + hb * (1 + s); X = 2 * lbp - y; z = (X / lbp - F(102, 100)) / F(88, 100)
                  if z.lower() > 1: continue
                  w = (-phi(X, 7)).exp().upper(); Z = zt(z) if z.upper() > 0 else (arb(1), arb(0), arb(0)); Zu = zt(arb(z.lower().max(arb(0))))[0].upper(); sgx = sig(X).upper()
                  g = [(b ** (n + 1) - a ** (n + 1)) / (n + 1) for n in range(max(G_.ncols() for G_ in GG.values()))]
                  I = lambda n: T.tsup(T.tmul(ldot(GG[n], g, lo, hi, (GG[n].nrows(),) + key), hh, 30)); Iu = {n: I(n) for n in ('dk', 'kw', 'qR', 'K3')}
                  wi = phi(X, 7).exp().upper(); X2 = (X * X).upper(); ln = (hb * (b - a)).upper()
                  N['dk'] += arb_poly([Iu['dk'] * wi]); N['kw'] += arb_poly([Iu['kw'] * w]); N['xk'] += arb_poly([Iu['kw'] * w * X2]); N['qR'] += arb_poly([Iu['qR'] * w * sgx ** 4 * Zu ** 8])
                  kb = [kbs[e, m][r_] for r_ in (0, 3, 4)]
                  N['qF'] += arb_poly([(X.upper() * kb[2] + 4 * kb[1]) ** 2 * w * sgx ** 4 * Zu ** 8 * ln])
                  if not z.lower() >= 0: N['K3'] += arb_poly([Iu['K3'] * wi])                 # part of [l, 1.02 l]
                  if z.upper() < 0: continue
                  N['K3z'] += arb_poly([Iu['K3'] * wi]); N['kz'] += arb_poly([Iu['kw'] * w])
                  wy = phi(y, 7).exp().upper() if y > 16 else arb('inf'); zc = (z.upper().min(arb(1))); zz1 = (Zu * (zc ** 3 * (10 - 15 * zc + 6 * zc * zc))).upper()   # Z decreasing, 1 - Z increasing
                  za = zt(z); Z1u = (za[1].abs_upper() / lbp).upper(); Ak = Ak.max((kb[0] ** 2 * Z1u ** 2 + Zu * Z1u * (F(5, 2) / X * kb[0] ** 2 + 2 * kb[0] * kbs[e, m][1])).upper())   # k-terms of A4
                  fe = w * zz1 * X.upper() * kb[0]
                  N['e1'] += arb_poly([fe ** 2 * wy * ln])
                  nbh = [kbs[q_] for q_ in ((e, m), (e, m - 1) if m else (e - 1, NS - 1), (e, m + 1) if m < NS - 1 else (e + 1, 0)) if q_ in kbs]   # window |y' - y| <= 2e-7 l: this subcell and its neighbours
                  ks = [2 * fmax(v[m_] for v in nbh) + arb(('.04', '5', '14000')[m_]) / lbp.lower() ** (m_ + 1) for m_ in range(3)]
                  N['e2'] += arb_poly([fe * ks[0] * ln])
                  for m_ in range(3): N[f'H{m_}'] += arb_poly([ks[m_] ** 2 * w * ln])
          for n in N: L2[n] = L2[n].max(lsup(N[n]))
      nm = {n: (v.sqrt() if n != 'e2' else v) for n, v in L2.items()}
      # h_m = (2 ks_m/kapm + (2/1000 if m = 0)) / sqrt w(l), for Lambda = sqrt w(l) (mu + 1000 d_e), kapm = 18.9/l, ks_m >= |theta^(m+1)| on the window; 2 ks_m = 2|k_m| + slack/l^(m+1), slack = (.04, 5, 14000): .04 >= 37.8/1000 + C4 `kslack`
      lu = lb.upper(); wl = (-phi(lb, 7)).exp().lower(); f = lu * 10 / 189 / wl.sqrt()
      for n in ('H0', 'H1', 'H2', 'e2'): nm[n] = nm[n] * f
      LIM = dict(dk='62', xk='1.9', kw='1.75', qR='3.55', qF='2.5')
      nbad = [n for n, v in nm.items() if not v.is_finite()]
      for n, v in LIM.items():
          if not nm[n] <= arb(v): nbad.append(n)
      if not nbad: break
    bad += nbad
    # zone sups A1, A3, A4 in X = rho l, w'/w = -5/(2X), w''/w = 35/(4X^2)
    NR = 400; Am = [arb(0)] * 4
    for m in range(NR):
        r = F(102, 100) + F(88, 100) * (F(2 * m + 1, 2 * NR) + arb(0, 1) * F(1, 2 * NR)); Z, Z1, Z2 = zt((r - F(102, 100)) / F(88, 100)); p, pp = -F(5, 2) / r, F(35, 4) / r ** 2
        v = [4 * Z1 * (Z1 + p * Z), 4 * Z1 * Z2 + 2 * p * (Z * Z2 + 2 * Z1 * Z1) + 2 * pp * Z * Z1, Z2 * Z2 + pp * Z * Z2 + 2 * p * Z1 * Z2, abs(Z1)]
        for n in range(4): Am[n] = Am[n].max(v[n].abs_upper())
    il_ = 1 / lb.lower(); zf = dict(A1=Am[0] * il_ ** 2, A3=Am[1] * il_ ** 3, A4=Am[2] * il_ ** 4 + Ak, d1=Am[3] * il_)
    cm = T.trange(cT)
    # monotone scalar: lower bound of c by subdivision
    clo = fmin((T.trange(cT(arb_poly([F(2 * m + 1, 64) - 1, F(1, 64)]))).lower() for m in range(64)))
    chk = dict(c=bool(clo >= F(1, 4)), l=bool(lb.lower() >= 444 and lb.upper() <= 371000), Dd=bool(Db <= arb('2e-15')), tep=bool(T.tsup_sub(tep, -1, 1, 64) <= arb('1.2e-15')))
    bad += [n for n, v in chk.items() if not v]
    pr = dict(sq={n: '%.6g' % (v ** .5 if n[0] == 'K' and v > 0 else v) for n, v in top.items()})
    return dict(slab=i, ok=not bad, bad=sorted(set(bad)), centre_max=pr['sq'], norms={n: up(v, 7) for n, v in nm.items()}, zone={n: up(v, 6) for n, v in zf.items()}, sup_k0=up(fmax(v[0] for v in ksup), 8), c_min=dn(clo, 12), l=[dn(lb, 9), up(lb, 9)], Dd=up(Db, 5), boxes=nb, grid=[KT, NS])
if __name__ == '__main__':
    a = sys.argv[1:]; q = None
    if '--shrink' in a: m = a.index('--shrink'); q = a[m + 1]; a = a[:m] + a[m + 2:]
    f = a[0]; done = set(json.loads(l)['slab'] for l in open(f)) if os.path.exists(f) else set()
    for i in range(int(a[1]), int(a[2]) + 1):
        if i in done: continue
        t0 = time.time(); r = slab(i, q); open(f, 'a').write(json.dumps(r) + '\n'); print(json.dumps(r), round(time.time() - t0, 1), 's', flush=True)
