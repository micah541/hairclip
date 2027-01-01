"""P1CertF and SignsF evaluated from the export.  Witness: P1X/run1 (read only) by the map of P1FIN (piece i = (slab k, q), t i = s0 + q h/Q, Nd = 4K, Nq = 32768, tau = 1/80).
usage: p1f.py EXPORT OUT.jsonl clause|all [slabs a-b]"""
import sys, os, json, time, resource
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from ev import *; import kernels
sys.path.insert(0, HERE + '/../../../P1FIN/scripts')
import fcore as FC
fq = lambda r: fmpq(r.numerator, r.denominator)
dbl = lambda v: fmpq(*float(v).as_integer_ratio())
def tab(l, d=0): return Fn(lambda i: l[i] if i < len(l) else d)
class Data:
    def __init__(s):
        s.J = []; k = 0
        while os.path.exists(f'{FC.RUN}/s_{k:05d}.json'): s.J.append(FC.load(k)[0]); k += 1
        s.P = [(k, q) for k, j in enumerate(s.J) for q in range(int(j['Q']))]; s.first = {}
        for i, (k, q) in enumerate(s.P): s.first.setdefault(k, i)
        b, e = FC.init(); s.t = []
        for k, q in s.P: j = s.J[k]; s.t.append(fq(FC.fr(j['s0']) + FC.fr(j['h']) * q / int(j['Q'])))
        j = s.J[-1]; s.t.append(fq(FC.fr(j['s0']) + FC.fr(j['h']))); s.cache = {}; s.nc = {}
        N = len(s.P); bl = [tuple(map(fq, FC.ballends(s.J[k]['Lsub'][q]))) for k, q in s.P]
        s.rec = Rec('DataF', [N, tab(s.t), Fn(lambda i: s.slab(s.P[i][0]) if i < N else None), Fn(s.nums), Fn(lambda i: 4 * s.J[s.P[i][0]]['K']), fq(b), fq(e), Fn(lambda i: dbl(s.J[s.P[i][0]]['w'])), Fn(lambda i: bl[i][0]), Fn(lambda i: bl[i][1]), 32768, fmpq(1, 80), Fn(lambda i: s.sp(i)), Fn(lambda i: Fn(lambda r: s.rd(i, r)))])
    def slab(s, k):
        if k not in s.cache:
            if len(s.cache) > 1: s.cache.pop(next(iter(s.cache)))
            pr, CI = FC.centre(k, s.J[k]); j = s.J[k]; s.cache[k] = Rec('Slab', [j['K'], j['M'], pr, Fn(lambda a, C=CI: Fn(lambda n: C[a][n - 1] if a < len(C) and 1 <= n <= len(C[0]) else 0)), fq(FC.fr(j['s0'])), fq(FC.fr(j['h']))])
        return s.cache[k]
    def nums(s, i):
        if i not in s.nc:
            k, q = s.P[i]; j = s.J[k]; N = j['N'][q]; g = lambda n: dbl(N[n]); s.nc[i] = Rec('Nums', [s.t[i], s.t[i + 1]] + [g(n) for n in ('mu', 'r0', 'r3', 'L', 'Lam', 'A0', 'A1', 'Q0', 'Q1')] + [tab([dbl(v) for v in j['T']]), tab([dbl(v) for v in N['s']])])
        return s.nc[i]
    def sp(s, i): return RD_.sp(s, i)
    def rd(s, i, r): return RD_.rd(s, i, r)
class RD_:
    """witness of the clause `rate`: nodal values from the float Riccati solver used by P1FIN/scripts/rate_f.py (no trust needed)"""
    M = {}
    @staticmethod
    def get(d, i):
        if i not in RD_.M:
            import rate_f as RF, numpy as np
            k, q = d.P[i]; pr, CI = FC.centre(k, d.J[k]); keep = ctx.prec; S = RF.Slab(CI, pr); Qn = int(d.J[k]['Q']); mu = d.J[k]['N'][q]['mu']; Fr = FC.Fr; st = dict(lv=0, N=0, K=60.); S.cell(Fr(1, Qn) - 1, Fr(1, Qn), 4096); st['K'] = S.Kx; got = None
            for sp, step, sl in RF.LAD:
                L = []
                for r in range(sp):
                    dl = Fr(1, Qn * sp); sm = Fr(2 * q, Qn) - 1 + (2 * r + 1) * dl; N = RF.grid_N(S.Kx) * (1 if step >= .1 else 2); S.cell(sm, dl, N); g, P, Ds, bl = RF.riccati(S, mu, step, sl)
                    if g is None or not RF.certify(S, mu, g, P, Ds, sl)[0]: break
                    L.append((g, N // 2, P, Ds[0], Ds[1], [1 / math.sqrt(x) for x in (sl[0] * S.Kx ** 4, sl[1] * S.Kx ** 2, sl[2] * S.Kx ** 3, sl[3] * S.Kx ** 3)]))
                else: got = L; break
            ctx.prec = keep; assert got, 'no witness'; RD_.M[i] = got
        return RD_.M[i]
    @staticmethod
    def sp(d, i): return len(RD_.get(d, i))
    @staticmethod
    def rd(d, i, r):
        g, H, P, D1, D2, q = RD_.get(d, i)[r]; m = lambda T: Fn(lambda c: Fn(lambda a: Fn(lambda b: dbl(T[c][min(a, b)][max(a, b)]))))
        return memo('rd', lambda i, r: Rec('RD', [len(g) - 1, H, Fn(lambda c: int(g[c])), m(P), m(D1), m(D2), Fn(lambda c: Fn(lambda a: dbl(q[a])))]), (i, r))
def field(E, prop, args, name):
    """one field of a structure proposition of the export, as python function"""
    e = E.x.prop[prop]; vs = []
    while e[0] == 'fun': vs.append(e[1]); e = e[3]
    d = {z[0]: z[1] for z in e[1:]}; src = f'def CL({",".join(vs)}): return {E.t(d[name], vs)}\n'; loc = {}; exec(compile(src, name, 'exec'), E.g, loc); return lambda: loc['CL'](*args)
def names(E, prop):
    e = E.x.prop[prop]
    while e[0] == 'fun': e = e[3]
    return [z[0] for z in e[1:]]
def bvar(E, prop, name):
    """name of the first quantifier variable of a field"""
    e = E.x.prop[prop]
    while e[0] == 'fun': e = e[3]
    q = {z[0]: z[1] for z in e[1:]}[name]; return q[1] if q[0] == 'all' else None
def check(tag, f, out=None, **info):
    Stat.room = None; Stat.n = 0; MEMO.clear(); CUM.clear(); Conf.partial.clear(); Conf.cells = 0; t0 = time.time()
    try: r = f(); st = 'PASS' if r is True else 'FALSE' if r is False else 'BAD %r' % (r,)
    except Undecided as e:
        st = 'UNDECIDED: ' + str(e)
        if Conf.debug:
            import traceback; traceback.print_exc(limit=-14)
    except NotCovered as e: st = 'NOT COVERED: ' + str(e)
    except (AssertionError, TypeError, AttributeError, KeyError, IndexError, ZeroDivisionError, SyntaxError, NameError, ValueError) as e:
        import traceback; tb = traceback.extract_tb(e.__traceback__)[-1]; st = f'ERROR {type(e).__name__}: {str(e)[:300]} @ {os.path.basename(tb.filename)}:{tb.lineno}'
        if Conf.debug: traceback.print_exc(limit=-6)
    if st == 'PASS' and Conf.partial: st = 'PASS ON PART'                          # restricted indices, sampled variables, fields left out: listed in `partial`
    r = dict(clause=tag, status=st, room=Stat.room, comparisons=Stat.n, cells=Conf.cells, only={v: [z[0], z[-1], len(z)] for v, z in Conf.only.items() if z}, partial=sorted(Conf.partial), t=round(time.time() - t0, 1), rss=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss // 1024, **info); print(json.dumps(r), flush=True)
    if r['rss'] > 780: print('RSS limit'); os._exit(3)
    if out: open(out, 'a').write(json.dumps(r) + '\n')
    return st.startswith('PASS')
Conf.debug = False;                                                               # Arith.s0: the witness s is 0 beyond its 5 entries
def main():
    x = Exp(sys.argv[1]); out = sys.argv[2]; what = sys.argv[3]; E = Ev(x, kernels=kernels.fast(x)); E.nomemo = {NS + 'P1F.Slab.cf'}; kernels.E_[0] = E; ctx.prec = 300; open(out, 'a').write(json.dumps(dict(code=codesha(), export=x.sha, args=sys.argv[1:])) + '\n')
    if what in ('SignsF', 'all'):
        ctx.prec = 640; e = x.df[NS + 'P1F.SignsF']; Wit.w = {e[2][1]: 32768, e[2][3][2][1]: fmpq(1, 80)}; check('SignsF', lambda: E.need(NS + 'P1F.SignsF') and E.g[E.pn(NS + 'P1F.SignsF')][1](), out); ctx.prec = 300
        if what == 'SignsF': return
    D = Data(); ks = list(range(len(D.J)))
    if len(sys.argv) > 4: a, b = map(int, sys.argv[4].split('-')); ks = list(range(a, b + 1))
    P = NS + 'P1F.DataF.OK'; todo = [n for n in names(E, P) if n not in ('rate', 'sp')] if what == 'all' else what.split(',')
    M = Ev(x, kernels=kernels.fast(x), mark=[NS + 'P1F.Slab.cn']); M.nomemo = E.nomemo; jobs = []
    for n in todo:
        v = bvar(E, P, n); sub = {v: [i for i, (k, q) in enumerate(D.P) if k in ks]} if len(sys.argv) > 4 and v and n != 'last' else {}
        if n in ('rate', 'sp') and len(sys.argv) <= 4 or n == 'rate': jobs += [(n, 160, {v: [i for i, (k, q) in enumerate(D.P) if k == k0]}) for k0 in ks] if os.environ.get('RATE') == 'all' else [(n, 160, {v: [D.first[k] for k in ks]})]                                                                   # one piece per slab
        elif n in ('jump0', 'jump5'): a = sub[v] if sub else list(range(len(D.P) - 1)); jobs += [(n, 520, {v: a[c:c + 128]}) for c in range(0, len(a), 128)]             # the atoms of a chunk are freed after it (memory)
        elif n in ('w2', 'mean', 'len_lo', 'len_hi'): a = sub[v] if sub else list(range(len(D.P))); jobs += [(n, 300, {v: a[c:c + 256]}) for c in range(0, len(a), 256)]
        elif n in ('r0', 'r3'): jobs += [(n, 300, {v: [i for i, (k, q) in enumerate(D.P) if k == k0]}) for k0 in ks]
        else: jobs.append((n, 640 if n in ('close', 'slope', 'start0', 'start5', 'last') else 520 if n in ('jump0', 'jump5') else 300, sub))
    jobs.sort(key=lambda z: (z[0] in ('r0', 'r3', 'rate'), z[0] == 'rate', next(iter(z[2].values()))[0] if z[0] in ('r0', 'r3') else 0))
    for n, pr, only in jobs:
        Conf.only = only; ctx.prec = pr; e = M if n in ('jump0', 'jump5') else E; kernels.E_[0] = e; e.kused.clear() if False else None
        e.marks.clear(); i0 = next(iter(only.values())) if only else None; f = field(e, P, [D.rec], n); check('P1CertF.' + n, f, out, pieces=[i0[0], i0[-1], len(i0)] if i0 else 'all', slab=D.P[i0[0]][0] if n in ('r0', 'r3') else None, kernels=sorted(z[len(NS):] for z in e.kused))
if __name__ == '__main__':
    if '--names' in sys.argv: x = Exp(sys.argv[1]); print(*[n for n in names(Ev(x), NS + 'P1F.DataF.OK')]); sys.exit()
    if '--debug' in sys.argv: sys.argv.remove('--debug'); Conf.debug = True
    run(main)
