"""BaseCertH evaluated from the export.  Witness D: the exact base of the late phase (WITN3/scripts/exbase.py, centres of polished_v2); X j = 39/20 l_j(0) rounded; other witnesses: tables of WITN2/WITN3 or upper ends of the evaluated quantities.
usage: late.py EXPORT OUT.jsonl clause[,clause] [slabs a-b]"""
import sys, os, json, time, bisect
HERE = os.path.dirname(os.path.abspath(__file__)); T = HERE + '/../../../'; sys.path.insert(0, HERE)
ARG = sys.argv[1:]; sys.argv = ['x']
from ev import *; from p1f import check, field, names, bvar, dbl, tab; import kernels
sys.path.insert(0, T + 'WITN3/scripts'); import exbase; from exbase import _c; sys.path.insert(0, _c.HERE)
import importlib.util
def load(p, n): s = importlib.util.spec_from_file_location(n, p); m = importlib.util.module_from_spec(s); s.loader.exec_module(m); return m
LL = load(T + 'P2CERT/scripts/lean_link.py', 'lean_link')
MARK = [NS + z for z in ('P2A.sOf', 'P2K.SlabData.x', 'P2K.SlabData.l')]
def exq(v): m, e = v.mid().man_exp(); m, e = int(m), int(e); return fmpq(m) * 2 ** e if e >= 0 else fmpq(m, 2 ** -e)
class Base:
    def __init__(s): s.c = {}
    def __call__(s, i):
        if i not in s.c:
            if len(s.c) > 2: s.c.pop(next(iter(s.c)))
            keep = ctx.prec; D = LL.lean_data(_c.base(i)); ctx.prec = keep; q = exq
            f = lambda g, n: Fn(lambda r, t=[g(r) for r in range(n)]: t[r] if r < n else 0); two = lambda g, n, k: Fn(lambda e, t=[f(g(e), k) for e in range(n)]: t[e] if e < n else Fn(lambda r: 0)); N = 41 + D.nC
            s.c[i] = Rec('SlabData', [D.nC, f(lambda j: q(D.tk(j)), 41), f(lambda j: q(D.C(j)), D.nC), q(D.K0), f(D.lc, 9), f(D.gc, 9), Fn(lambda j, t=[two(D.nd(j), 5, 9) for j in range(N + 1)]: t[j] if j <= N else raise_('nd')), Fn(lambda e, t=[two(D.bb(e), 2, 9) for e in range(N)]: t[e] if e < N else raise_('bb'))])
        return s.c[i]
class Late:
    def __init__(s, exp):
        s.x = Exp(exp); mk = [n for n in s.x.df if n.endswith(('.SlabData.x', '.SlabData.l', 'P2A.sOf'))]; assert len(mk) == 3, mk
        s.E = Ev(s.x, kernels=kernels.fast(s.x), mark=mk); kernels.E_[0] = s.E; s.B = Base(); s.D = Fn(s.B)
        s.P = [n for n in s.x.prop if n.endswith('.CertForH')][0]; s.X = {}
        def xw(j):
            if j not in s.X: l = A(plain(s.E.g[s.E.need(mk[[z.endswith('SlabData.l') for z in mk].index(True)])][1](s.B(j + 2), fmpq(0)))); s.X[j] = dbl(float((l * fmpq(39, 20)).mid()))
            return s.X[j]
        s.args = [s.D, Fn(xw)]
        F = ftab(s, s.P); s.iv = {n: evs(F[n], 'allN')[0] for n in ('the', 'time')}; s.tv = {n: evs(F[n], 'all')[0] for n in F if evs(F[n], 'all')}; s.tv['coer'] = evs(s.x.df[[z for z in s.x.df if z.endswith('.CoerCert')][0]], 'all')[0]      # names of the slab index and of the time variable
        so, xx, ll = [s.E.g[s.E.need([z for z in mk if z.endswith(e)][0])][1] for e in ('P2A.sOf', '.SlabData.x', '.SlabData.l')]
        def jknots(i):
            t = s.E.g[s.E.need(NS + 'P2A.tg')][1](i + 1); r = []
            for j in (i,): D = s.B(j + 2); u = so(j, t); k = [xx(D, u, m) for m in range(1, 41 + D.a[0])]; l = ll(D, u); r += k + [l] + [2 * l - z for z in k[::-1]]
            return r
        s.jknots = jknots
        def prime(v, t):
            """spline knots at this time, their mirror images: suggested cell ends (no trust: the order is proved)"""
            if v == s.tv['coer']:
                P = Conf.at[evs_all(s.x.df[[z for z in s.x.df if z.endswith('.CoerCert')][0]]) + '#']; D = s.B(P.a[s.x.prj[[z for z in s.x.prj if z.endswith('P2K.Piece.sl')][0]][1]]); k = [xx(D, t, j) for j in range(1, 41 + D.a[0])]; l = ll(D, t); return k + [l] + [2 * l - z for z in k[::-1]]
            for i, tv in ((Conf.at.get(s.iv[n]), s.tv[n]) for n in ('the', 'time')):
                if v == tv: D = s.B(i + 2); u = so(i, t); k = [xx(D, u, j) for j in range(1, 41 + D.a[0])]; l = ll(D, u); return k + [l] + [2 * l - z for z in k[::-1]]
            return []
        Conf.prime = prime
    def field(s, n): return field(s.E, s.P, s.args, n)
# ---------------- witnesses of `time`, `coer`
def up(z, q=1e-12):
    """exact number a little above the value"""
    r_ = lo_up(plain(z)); v = r_.upper(); w = float(r_.rad()) / max(abs(float(r_.mid())), 1e-300); q += 4 * min(w, .1) ** 2; f = float(v) * (1 + q) if v > 0 else 0.                    # 4 w^2: second-order loss of 1/(1/z)
    r = dbl(f); assert A(r) >= v; return r
TN = [i / 16 for i in range(961)]
while TN[-1] < 7.2e5: TN.append(TN[-1] * 1.01)
KWQ = 1e-3                                                                         # relative enlargement of the witness kw
def grid(L):
    """witness of `time`: grid through the knots; u, uR = the smallest numbers allowed by the fields uc, uz (rounded up); kw = sups found by evaluation"""
    E = L.E; g = lambda n: E.g[E.need([z for z in list(L.x.df) + list(L.x.eqn) if z == NS + n or z.endswith('.' + n)][0])][1]; rw = g('rW'); RW = Fn(lambda x: rw(x), ('rW',))
    wA, sg, CU, bl, row, hc = g('P2.wA'), g('P2.sg'), g('P2W.CUs'), g('P2A.bl'), g('rowAt'), g('Grid.hc'); RJ, RLb, Rl1 = g('Row.J'), g('rowAt'), None
    ix = {f[0]: i for i, f in enumerate(L.x.data[[z for z in L.x.data if z.endswith('.Row')][0]])}
    def W(sc):
        i, t = sc[L.iv['time']], sc[L.tv['time']]; l = bl(L.D, i, t); R = row(i); f = lambda n: R.a[ix[n]]; ref = Conf.prime(L.tv['time'], t); a, b = l * fmpq(51, 50), l * fmpq(19, 10); pt = [(0, 0., 0.)]; n1 = None
        for p in ref + [None]:                                                      # knots, reflected knots and 1.02 l, 1.9 l in order (an undecided order raises: shorter time piece)
            for c in ((a, b) if p is None else (a, b)):
                if (n1 is None if c is a else n1 is not None and pt[-1][0] is not b) and (p is None or sgn(c - p) == -1): pt.append((c,) + flo(c)); n1 = len(pt) - 1 if c is a else n1
            if p is None or pt[-1][0] is b: break
            if sgn(p - pt[-1][0]) == 1: pt.append((p,) + flo(p))
        x = [0]; k1 = None
        for q, (c, u, w) in enumerate(pt):
            if q == 0: continue
            p, u0, w0 = pt[q - 1]; m = max(1 if k1 is None else 16, int((w - u0) / max(1 / 16, .01 * u0)) + 1);                        # after 1.02 l: 16 parts of every reflected element, as in c1.py
            x += [p + (c - p) * fmpq(r, m) for r in range(1, m)] + [c]
            if q == n1: k1 = len(x) - 1
        n1 = k1; N = len(x) - 1; l1 = f('l1'); J = RJ(R); G = {}; LL_ = flo(l)
        th = lambda j, y: g('P2A.bth')(L.D, i, t, j, y); W2 = 2 * g('P2A.nW')() * l
        def bw(m, v):
            """upper end of |th_(m+1)| on the window of the field kw (cells between knots, each cut in two)"""
            q = presplit(2 * l - x[v + 1] - W2, 2 * l - x[v] + W2); q = [z for a, b in zip(q, q[1:]) for z in (a, mid(a, b))] + [q[-1]]; r = arb(0)
            for a, b in zip(q, q[1:]): z = plain(th(m + 1, cellvar(cellof(a, b, 0)))); r = r.max(A(z.range() if isinstance(z, TM) else z).abs_upper())
            return finite(r)
        X = Fn(lambda v: x[v]); kw = tab2(lambda m, v: up(bw(m, v), KWQ) if n1 <= v < N and m <= 2 else 0); rec = lambda u, r: Rec('Grid', [N, n1, X, u, r, kw]); g0 = rec(None, None)
        rt = lambda c, a, b, j: up(fsqrt(div(c, wA(RW, a) * npow(sg(b), j) * fsqrt(sg(b)))))
        def uR(j, v): return rt(CU(J, j), 2 * l - x[v], 2 * l - x[v + 1], j) if n1 <= v < N and 1 <= j <= 2 else 0
        UR = tab2(uR)
        def u(j, v):
            if not (0 <= v < N and 1 <= j <= 3): return 0
            a = rt(CU(J, j), x[v + 1], x[v], j)
            return a if v < n1 or j == 3 else max(a, up(UR(j)(v) + hc(g0, R, l, j, v) * f('Lb')))
        return rec(tab2(u), UR)
    return W
def tab2(f): c = {}; return Fn(lambda j: Fn(lambda v: f(j, v) if isinstance(j, Tail) or isinstance(v, Tail) else c[j, v] if (j, v) in c else c.setdefault((j, v), f(j, v))))
def evs(e, kind='Exists'):
    """variables of the quantifiers of one kind in textual order (names come from the export, not from here)"""
    r = []; st = [e]
    while st:
        z = st.pop()
        if isinstance(z, str) or not z: continue
        if kind == 'Exists' and z[0] == 'Exists' and z[2][0] == 'fun': r.append(z[2][1])
        elif kind in ('all', 'allN') and z[0] == 'all' and z[2] == ('Real' if kind == 'all' else 'Nat'): r.append(z[1])
        st.extend(reversed(z[1:]))
    return r
def ftab(L, prop):
    e = L.x.prop[prop]
    while e[0] == 'fun': e = e[3]
    return {z[0]: z[1] for z in e[1:]}
def wits(L):
    """witness by position: variable name of the export -> witness"""
    F = ftab(L, L.P); pn = lambda n: [z for z in L.x.prop if z.endswith('.' + n)][0]; g = lambda n: L.E.g[L.E.need([z for z in list(L.x.df) + list(L.x.eqn) if z == NS + n or z.endswith('.' + n)][0])][1]
    T_ = ftab(L, pn('TimeE')); W = {}; au = ('auto', 1e-12); one = lambda l: l[0] if len(l) == 1 else raise_('witness position %r' % (l,))
    W[one(evs(F['time']))] = grid(L)
    for k in ('e2', 'rm', 'f'): W[one(evs(T_[k]))] = ('auto', 1e-5) if k == 'e2' else au
    W[one(evs(L.x.df[[z for z in L.x.df if z.endswith('.CellInt')][0]]))] = ('auto', 1e-8)
    e = L.x.prop[pn('TimeE')]; b = []
    while e[0] == 'fun': b.append(e[1]); e = e[3]
    W[one(evs(T_['dOs']))] = lambda sc, c=b[6]: dbl(float(lo_up(plain(sc[c])).lower()) * (1 - 1e-13))
    j = evs(F['joint']); assert len(j) == 6; W.update({v: ('num', 1e-12) for v in j}); W[j[0]] = lambda sc: fmpq(1, 10 ** 60)
    s = evs(F['start']); assert len(s) == 6
    def st():
        if 'T' not in S7:
            d = json.load(open(T + 'WITN3/out/c7H_table.json')); n = sum(k.startswith('x.') for k in d) - 1
            q = lambda z: (lambda a, k: fmpq(int(a)) / fmpq(2) ** int(k))(*z.split('/2^')) if '/2^' in z else L.E.g['sci_'](z); assert d['x.%d' % n] == '19/10*l'
            S7['T'] = [n] + [Fn(lambda i, l=l: l[i] if i < len(l) else 0) for l in [[q(d['x.%d' % i]) for i in range(n)] + [fmpq(19, 10) * g('P2A.bl')(L.D, 0, 0)]] + [[q(d['%d.%s' % (i, k)]) for i in range(n)] for k in ('S0', 'S4', 'V0', 'V4')]]
        return S7['T']
    for i, v in enumerate(s): W[v] = lambda sc, i=i: st()[i]
    return W
S7 = {}
def evs_all(e):
    """first universally quantified variable"""
    while e[0] == 'fun': e = e[3]
    assert e[0] == 'all'; return e[1]
# policy of the quantifiers over time and over x, by clause
POL = dict(tk0=({}, 256), mesh=({'T': ('tm', 1, 0)}, 256), jointLam=({}, 320), lamLow=({'T': ('tm', 1, 0)}, 256), rate=({'T': ('tm', 6, 0)}, 256), the=({'T': ('tm', 1, 1)}, 256), finL=({}, 256), finLam=({}, 256), jointX=({}, 256), start=({}, 256), joint=({}, 256), clock=({}, 256), wt=({}, 200), time=({'T': ('tm', 2, 1)}, 200), coer=({'T': ('tm', 1, 1)}, 128))
import ev as ev_
def main():
    L = Late(ARG[0]); Wit.w = wits(L); out = ARG[1]; open(out, 'a').write(json.dumps(dict(code=codesha(), export=L.x.sha, args=ARG)) + '\n'); r = list(map(int, ARG[3].split('-'))) if len(ARG) > 3 else None
    for n in ARG[2].split(','):
        q, pr = POL[n]; q = {L.tv[n] if k == 'T' else k: z for k, z in q.items()}; Conf.quant = q; Conf.moving = n == 'the'; Conf.intern = n == 'time'; ev_.MCNT[1] = 680 if n == 'time' else 560; Conf.keepn = tuple(z for z in L.x.df if z.endswith(('P2A.bth', 'P2W2.Sr', 'P2W2.r2', 'P2K.rW'))) if n == 'time' else (); Conf.tmdepth = 4 if n == 'time' else 0; Conf.at['mode'] = n; Conf.trace = Conf.go = n == 'time'; C.cbits = 90 if n == 'time' else 10 ** 9; Conf.rep = []; Conf.skipf = set(os.environ.get('SKIP', '').split()); ctx.prec = int(os.environ.get('TPREC', pr)) if n == 'time' else pr; v = bvar(L.E, L.P, n); Conf.only = {v: list(range(r[0], r[1] + 1))} if r and v else {}; MEMO.clear(); CUM.clear(); L.E.marks.clear(); Conf.tol, Conf.atol, Conf.W = (1e-14, 1e-17, fmpq(10 ** 7)) if n == 'the' else (1e-9, 1e-24, fmpq(10 ** 7)) if n == 'time' else (1e-9, 1e-60, fmpq(1, 2)); degrees(*((12, int(os.environ.get('TD', 10))) if n == 'the' else tuple(map(int, os.environ.get('TDEG', '12,8').split(','))) if n == 'time' else (40,) if n == 'rate' else (16,)))
        if n == 'coer': degrees(10, 3); v = evs_all(L.x.df[[z for z in L.x.df if z.endswith('.CoerCert')][0]]); Conf.only = {v: list(range(r[0], r[1] + 1))} if r else {}
        if n == 'start' and r: SC = ftab(L, [z for z in L.x.prop if z.endswith('.StartCert')][0]); Conf.trace = True; Conf.only = {evs(SC[f], 'allN')[0]: list(range(r[0], r[1] + 1)) for f in ('d0', 'd4', 'w0', 'w4')}
        if n == 'joint': Conf.nprime = {v: L.jknots}; degrees(int(os.environ.get('DEGJ', 20))); Conf.atol = arb('1e-62')
        if n == 'clock' and r: Conf.only = {}
        if n == 'wt':
            W = [z for z in L.x.prop if z.endswith('.WtCert')]; W = W[0] if W else 0
            Conf.quant = {evs(ftab(L, W)[f], 'all')[0]: ('ball', int(os.environ.get('WTN', 64))) for f in names(L.E, W) if f[0] == 'o' and evs(ftab(L, W)[f], 'all')}
            Conf.ez = True
            for f in (names(L.E, W) if not os.environ.get('WF') else os.environ['WF'].split(',')): check('BaseCertH.wt.' + f, field(L.E, W, [], f), out)
            continue
        check('BaseCertH.' + n, L.field(n), out)
def dumper(n):
    """debugging: names of the functions on the stack every n s"""
    import threading, traceback
    def go():
        while True:
            time.sleep(n)
            for k, f in sys._current_frames().items():
                if k != threading.get_ident(): print('STACK', ' '.join((q.name if 'lambda' not in q.name else '') + ':' + str(q.lineno) for q in traceback.extract_stack(f) if q.name not in ('memo', '__call__'))[-1500:], flush=True)
    threading.Thread(target=go, daemon=True).start()
if __name__ == '__main__':
    if '--debug' in ARG: ARG.remove('--debug'); Conf.debug = True; Conf.dbg = bool(os.environ.get('DBG'))
    if os.environ.get('DUMP'): dumper(int(os.environ['DUMP']))
    run(main)
