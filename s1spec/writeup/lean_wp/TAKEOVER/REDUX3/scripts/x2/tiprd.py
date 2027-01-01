"""Readers and rules for TipH.
Readers (trusted: meaning of files of S1FINE): the profile of S1 (k, m, p, q as polynomials on [i/16, (i+1)/16], angle), W(0) of the adjoint equation, F'(0), F'''(0) of F3Ex.Fadj.
Rule Tay: `Tay f a b m c k K eps` holds if a polynomial Q in x - m has the first eight coefficients c_j, |f - Q| <= eps on [a, b], |Q^(8)/8!| <= K there, 0 <= k_j (the derivatives of Q are the functions Q of the definition)."""
import os, late, c6base, pickle, math
from ev import *
from late import evs, ftab, NS
from p1f import dbl
TXT = {}
def poly(c, i, x):
    """piece i (polynomial in x - i/16, ball coefficients: encloses the value at every point of the piece)"""
    t = plain(x) - fmpq(i, 16)
    if isinstance(t, TM):
        y = arb_poly([c[-1]])
        for z in reversed(c[:-1]): y = trunc(y * t.p) + z
        return TM(y, t.o)
    t = A(t); m = arb(t.mid()); p = arb_poly(c)
    return p(t) if t.is_exact() else p(arb_poly([m, 1]))(t - m)
def piece(x, n):
    if isinstance(x, (Jet, CX)): raise NotCovered('reader at a jet')
    cs = [c for c in x.l if isinstance(c, Cell)] if isinstance(x, LN) else []
    if len(cs) == 1:                                                               # exact ends of the cell
        a, b = [A(plain(subst(x, cs[0], e))) for e in (cs[0].lo, cs[0].hi)]; a, b = (a, b) if a < b else (b, a); lo, hi = a.lower(), b.upper(); r = (a + b) / 2
    else: x = plain(x); r = x.range() if isinstance(x, TM) else A(x); lo, hi = r.lower(), r.upper()
    i = max(0, min(n - 1, int(float(r.mid()) * 16)))
    for j in (i, i - 1, i + 1):
        if 0 <= j < n and bool(lo >= arb(fmpq(j, 16)) - arb('1e-40')) and bool(hi <= arb(fmpq(j + 1, 16)) + arb('1e-40')): return j
    if len(cs) == 1:                                                               # the cell passes a piece end j/16: split it there
        k = cs[0]; z = x.l[k]; r0 = subst(x, k, 0)
        for j in range(max(0, i - 1), i + 3):
            if bool(lo < arb(fmpq(j, 16))) and bool(hi > arb(fmpq(j, 16))): raise Undecided('piece of S1', ((fmpq(j, 16) - r0) * (fmpq(1) / z), k))
    raise Undecided('piece of S1: %s %s' % (lo.str(10), hi.str(10)))
def rd(c, x, n, par=0):
    """value of a piecewise function given by c(i); a ball that meets several pieces: hull of the values on the parts; x < 0 only through the parity par of the function"""
    try: i = piece(x, n)
    except Undecided:
        r = plain(x)
        if not isinstance(r, arb): raise
        i0, i1 = max(0, int(math.floor(float(r.lower()) * 16 - 1e-6))), min(n - 1, int(math.floor(float(r.upper()) * 16 + 1e-6))); y = None; assert i1 - i0 < 40
        if bool(r.lower() < 0):
            if not par or bool(r.lower() < -1): raise
            m = -r.lower() / 2; y = par * poly(c(0), 0, m + arb(0, 1) * m)
            if bool(r.upper() < 0): return y
        for i in range(i0, i1 + 1):
            a, b = arb(fmpq(i, 16)), arb(fmpq(i + 1, 16)); lo, hi = r.lower().max(a), r.upper().min(b)
            if bool(lo > hi): continue
            m = (lo + hi) / 2; z = poly(c(i), i, m + arb(0, 1) * (hi - lo) / 2); y = z if y is None else y.union(z)
        return y
    return poly(c(i), i, x)
FULL = {}
def install(L, E, R, P, w, S1, sigq):
    pf = c6base.sb.S; n = len(pf.c); pi2 = lambda: arb.pi() / 2
    def comp(j): return lambda S, x: rd(lambda i: pf.c[i][j], x, n, (1, -1, 1, -1)[j])
    TH = {}
    def th(S, x):
        def c(i):
            if i not in TH: TH[i] = [pf.th[i]] + [z / (j + 1) for j, z in enumerate(pf.c[i][0])]
            return TH[i]
        return rd(c, x, n, -1)
    def T_(S, x): a = memo('S1.th', lambda x: th(S, x), (x,)) - pi2(); return CX(fcos(a), fsin(a))
    def G(S, x): return CX(comp(3)(S, x), comp(2)(S, x)) * T_(S, x)                # Gamma = (q + i p) T
    K = {'k': comp(0), 'm': comp(1), 'p': comp(2), 'q': comp(3), 'turning': th, 'T': T_}
    for s, f in K.items():
        nm = [z for z in L.x.df if z.endswith('Shrinker.' + s)]; assert len(nm) == 1, s; E.kern[nm[0]] = (2, lambda S, x, f=f, s=s: memo('S1.' + s, lambda x: f(S1, x), (x,)))
    fS = S1.a; gi = L.x.prj[[z for z in L.x.prj if z.endswith('Shrinker.Γ')][0]][1]; fS[gi] = Fn(lambda x: memo('S1.G', lambda x: G(S1, x), (x,)), ('S1.G',))
    d = pickle.load(open(c6base.sb.SCR + 'adj_A.pkl', 'rb')); op = ctx.prec; ctx.prec = 300; c = [[arb(m, r) for m, r in z] for z in d['pieces']]; t = [z[-1] for z in c]
    for i, z in enumerate(c):
        for o in t[max(i - 1, 0):i + 2]: z[-1] = z[-1].union(o)
    F1, F3 = arb(*d['F1']), arb(*d['F3']); ctx.prec = op; na = len(c)
    def Wadj(S, x):
        y = memo('W0', lambda x: rd(lambda i: c[i], x, na), (x,)); return Fn(lambda j: y if j == 0 else raise_('component of Wadj'))
    E.kern[[z for z in L.x.df if z.endswith('F3Ex.Wadj')][0]] = (2, Wadj)
    fa = [z for z in L.x.df if z.endswith('F3Ex.Fadj')][0]; fo = [z for z in L.x.df if z.endswith('F3Def.f3Of')][0]
    # derivatives of Fadj at 0: only the first and the third are read by the definition of aOf, bOf
    e0 = L.x.df[fa]; g0 = lambda S, x: div(Wadj(S, x)(0), E.g[E.need(e0[3][3][5][0])][1](x))
    def Fadj(S, x):
        if isinstance(x, Jet):
            z = x.c[0]; assert isinstance(z, Q) and z == 0 and len(x.c) <= 4 and x.c[1] == 1 and not any(x.c[2:]), 'Fadj at a jet'; r = [arb(0), F1, arb(0, float('inf')), F3 / 6]; return Jet(r[:len(x.c)], x.lv)
        return g0(S, x)
    assert e0[3][3][0] == 'HDiv.hDiv' and e0[3][3][5][0] .endswith('.Step3.rho'), e0; E.kern[fa] = (2, Fadj)
    # ---- rule Tay and the witnesses of TaySup, TayInt
    ty, ts, ti = [[z for z in L.x.df if z.endswith('.' + s)][0] for s in ('Tay', 'TaySup', 'TayInt')]
    def app(f, x): return f(x)
    def coefs(f, a, b, m):
        """Taylor polynomial (rational coefficients about m) of f on the cell and a bound of the difference"""
        c = Cell(a, b, 0); z = plain(f(cellvar(c))); h = A(plain(b - a)) / 2; mm = A(plain(a + b)) / 2; p = z.p.coeffs()[:C.st[1] if len(C.d) > 1 else None] if isinstance(z, TM) else [A(z)]
        q = arb_poly([v.mid() / h.mid() ** j for j, v in enumerate(p)])(arb_poly([A(plain(m)).mid() - mm.mid(), 1])).coeffs(); q = [rat(v) for v in q]; r = Fn(lambda j: q[j] if j < min(8, len(q)) else 0); FULL[r.key] = (q, r)
        return r, c, z
    def rat(v): m, e = v.mid().man_exp(); m, e = int(m), int(e); s = max(0, m.bit_length() - 160); m, e = m >> s, e + s; return fmpq(m) * fmpq(2) ** e if e >= 0 else fmpq(m, 2 ** -e)
    def dist(f, cf, a, b, m):
        c = Cell(a, b, 0); x = cellvar(c); t = x - m; y = 0
        q = FULL[cf.key][0]; assert all(cf(j) == (q[j] if j < len(q) else 0) for j in range(8))
        for z in reversed(q): y = y * t + z
        z = plain(f(x) - y); r = A(z.range() if isinstance(z, TM) else z).abs_upper(); g = lambda e: (lambda t, y: A(lo_up(plain(f(e) - y))).abs_upper())(e - m, sum((z * npow(e - m, j) for j, z in enumerate(q)), 0)); return finite(max(r, g(a), g(b)))
    def K8(cf, a, b, m):
        w = max(float(A(plain(b - m)).abs_upper()), float(A(plain(m - a)).abs_upper())) * (1 + 1e-12); return sum((math.comb(j, 8) * abs(A(z)) * arb(w) ** (j - 8) for j, z in enumerate(FULL[cf.key][0]) if j >= 8), arb(0)).upper()
    def Tay(f, a, b, m, c, k, K_, e):
        return all(le(0, k(j)) for j in range(9)) and le(K8(c, a, b, m), K_) and le(memo('taydist', dist, (f, c, a, b, m)), e)
    TXT['Tay'] = alpha(L.x.df[ty]); E.kern[ty] = (8, Tay)
    for nm in (ts, ti):
        e = L.x.df[nm]; b = []
        while e[0] == 'fun': b.append(e[1]); e = e[3]
        v = evs(e); f, a, b_, m = b[:4]; zero = Fn(lambda j: 0)
        late.Wit.w[v[0]] = lambda sc, f=f, a=a, b_=b_, m=m: coefs(sc[f], sc[a], sc[b_], sc[m])[0]; late.Wit.w[v[1]] = lambda sc: zero; late.Wit.w[v[2]] = lambda sc, a=a, b_=b_, m=m, c=v[0]: dbl(float(K8(sc[c], sc[a], sc[b_], sc[m])) * (1 + 1e-9))
        DB = os.environ.get('TAYDBG')
        def eps(sc, f=f, a=a, b_=b_, m=m, c=v[0]):
            d = float(A(memo('taydist', dist, (sc[f], sc[c], sc[a], sc[b_], sc[m])))); DB and print('TAY', float(A(plain(sc[a]))), d, float(K8(sc[c], sc[a], sc[b_], sc[m])), plain(sc[f](cellvar(Cell(sc[a], sc[b_], 0)))).p.coeffs()[:3], flush=True); return dbl(d * (1 + 1e-9) + 1e-60)
        late.Wit.w[v[3]] = eps
        if nm == ts: late.Wit.w[v[4]] = lambda sc, a=a, b_=b_, m=m: dbl(max(float(A(plain(sc[b_] - sc[m])).upper()), float(A(plain(sc[m] - sc[a])).upper())) * (1 + 1e-12))
    # ---- table numbers
    sci = E.g['sci_']; q = lambda z: (lambda a, k: fmpq(int(a)) / fmpq(2) ** int(k))(*z.split('/2^')) if '/2^' in z else sci(z); nT, kE, kI = map(int, P['sizes'].split())
    up1 = fmpq(101, 100); col = lambda k, u=1: Fn(lambda i: u * q(P['%d.%s' % (i, k)]) if '%d.%s' % (i, k) in P else 0); two = lambda k: Fn(lambda i: Fn(lambda j: q(P['%d.%s.%d' % (i, k, j)]))); F = ftab(L, [z for z in L.x.prop if z.endswith('.TipH')][0])
    TN = Rec('TipNum', [col('e0', up1), col('e1', up1), col('ta'), col('dt'), col('s1'), col('s2'), Fn(lambda i: fmpq(5, 4) * (q(P['%d.ew' % i]) if '%d.ew' % i in P else 0) + (fmpq(1, 10 ** 20) if i < 588 else 0)), None, col('tb'), None, two('P'), two('W0'), Fn(lambda i: Fn(lambda j: Fn(lambda l: q(P['%d.G.%d.%d' % (i, j, l)])))), two('W')])
    late.Wit.w[evs(F['row'])[0]] = TN; fv = evs(F['frame']); assert len(fv) == 10
    for u in range(8): late.Wit.w[fv[u]] = Fn(lambda i, u=u: Fn(lambda j: q(P['%d.I.%d.%d.%s' % (j, i, u // 2, 'cr'[u % 2])]) * (fmpq(11, 10) if u % 2 else 1) + (fmpq(3, 10 ** 15) if u % 2 and j < 588 else 0)))
    late.Wit.w[fv[8]] = Fn(lambda i: Fn(lambda j: q(P['%d.mF.%d' % (j, i)]))); late.Wit.w[fv[9]] = col('mh')
    ds = evs(ftab(L, [z for z in L.x.prop if z.endswith('.TipCellG')][0])['dist']); assert len(ds) == 2
    for v in ds: late.Wit.w[v] = ('num', 1e-9)
    CG = ftab(L, [z for z in L.x.prop if z.endswith('.TipCellG')][0]); late.Conf.quant = {evs(CG[f], 'all')[0]: ('ball', 1) for f in ('angp', 'angn', 'trig')}      # outer variable: one ball per cell
    for sn, fs in (('RowG', ('d0', 'd1')), ('TipCellG', ('res',)), ('LamH', ('box', 'val'))):
        for f in fs: Conf.balls.update({z: ('tm', 1) for z in pis(ftab(L, [z for z in L.x.prop if z.endswith('.' + sn)][0])[f])[:1]})
    Conf.box = set(evs(L.x.df[[z for z in L.x.df if z.endswith('.BoxG')][0]], 'all')[:4])
    if os.environ.get('TAYDBG') == '2':
        g = lambda n: E.g[E.need([z for z in L.x.df if z == NS + n or z.endswith('.' + n)][0])][1]; x = fmpq(22, 100); D3 = g('Main.DF3')()
        for nn in ('Step3.rho', 'zeta', 'chi32', 'phi'): print(nn, g(nn)(x))
        for nn in ('f1', 'f2', 'Shrinker.chi', 'Shrinker.p', 'psi2', 'Shrinker.k', 'F3Def.aOf' ): print(nn, plain(g(nn)(S1, x) if nn != 'F3Def.aOf' else g(nn)(S1, Fn(lambda x: Fadj(S1, x)))))
        FF = Fn(lambda x: Fadj(S1, x)); print('F1', F1, 'deriv', deriv(FF, 0), 'cF', plain(g('F3Def.cF')(S1)), 'cF*F1', plain(g('F3Def.cF')(S1)) * F1)
        print('Fadj', plain(Fadj(S1, x)), 'f3', plain(g('F3Ex.F3')(S1)(x)), 'sig', plain(S1.a[L.x.prj[[z for z in L.x.prj if z.endswith('Shrinker.sigmaTip')][0]][1]]))
def pis(e):
    r = []; st = [e]
    while st:
        z = st.pop()
        if isinstance(z, str) or not z: continue
        if z[0] == 'all' and isinstance(z[2], tuple) and z[2][0] == 'pi': r.append(z[1])
        st.extend(z[1:])
    return r
