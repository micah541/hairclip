"""The base D written once (R_WITN5 L-1).   usage: baseD.py DATADIR OUT.json [first last]
DATADIR/D_XXX.txt.gz (slab XXX): the exact numbers that determine D(XXX): the doubles C_j, and for every unknown k the 9 centres (m, e) = m 2^e of the stored balls (stage values), in the order of polished_v2.
OUT.json: the numbers common to all slabs (time nodes, knots tk, K0, dt, normalisations nrm, index maps are those of t1/rep.py), sha256 of every slab file and of its source.
D: Y_k(s) = sum_j L_j(s) (m_kj 2^e_kj), L_j = Lagrange polynomials of the 9 nodes (exact rationals);  nd j m = Y/nrm_m (left/right nodal unknowns), bb e 0 = Y_10/nrm_10 - Y_11/nrm_11, bb e 1 = 2 Y_11/nrm_11, lc = Y_l, gc = Y_{ln lam}  (P2CERT/scripts/lean_link.py, lean_data).
Check: for every slab every coefficient of SlabData that the 128-bit loader (balls; used by C0-C7 before exbase.py) returns CONTAINS the coefficient of D (enclosed with 320 bits, exbase.py)."""
import sys, os, gzip, io, json, hashlib, time; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
A_ = sys.argv[1:]; sys.argv = ['x']
import exbase as X
from exbase import BM, _c, arb, ctx
sys.path.insert(0, _c.HERE); import lean_link as LL, pickle
Dd, Of = os.path.abspath(A_[0]), os.path.abspath(A_[1]); a, b = (int(A_[2]), int(A_[3])) if len(A_) > 2 else (2, 180); os.makedirs(Dd, exist_ok=True)
hx = lambda v: float(v).hex(); O = {}; bad = []; mr = [arb(0), arb(0)]; n = 0; t0 = time.time()
def me(t): m, e = arb(X._c.BM.dec(t).mid()).man_exp(); return '%d %d' % (int(m), int(e))
def data(i, exact):
    BM.PREC, BM.load_slab = (X.BITS, X._mid) if exact else (128, X._ls); B = _c.base(i); D = LL.lean_data(B); r = {}
    for j in range(B.N + 1):
        for m in range(5):
            for q, v in enumerate([D.nd(j)(m)(q) for q in range(9)]): r['nd', j, m, q] = v
    for e in range(B.N):
        for k in (0, 1):
            for q in range(9): r['bb', e, k, q] = D.bb(e)(k)(q)
    for q in range(9): r['lc', q], r['gc', q] = D.lc(q), D.gc(q)
    return B, D, r
for i in range(a, b + 1):
    p = _c.polfile(i); d = pickle.load(open(p, 'rb')); y = d['Yn']; tx = 'slab %d\nC %s\n' % (i, ' '.join(hx(v) for v in d['C'])) + '\n'.join('%d: ' % k + '; '.join(me(row[k]) for row in y) for k in range(len(y[0]))) + '\n'
    f = io.BytesIO(); g = gzip.GzipFile(fileobj=f, mode='wb', mtime=0, filename=''); g.write(tx.encode()); g.close(); open('%s/D_%03d.txt.gz' % (Dd, i), 'wb').write(f.getvalue())
    B, D, ex = data(i, True); _, _, ba = data(i, False); assert ex.keys() == ba.keys() and len(y) == 9 and len(y[0]) == len(B.Y); n += len(ex)
    bd = [k for k in ex if not ba[k].contains(ex[k])]; bad += [(i, k) for k in bd[:5]]; mr[0], mr[1] = mr[0].max(max((v.rad() for v in ex.values()), key=float)), mr[1].max(max((v.rad() for v in ba.values()), key=float))
    O[i] = dict(nC=int(D.nC), unknowns=len(y[0]), text_sha256=hashlib.sha256(tx.encode()).hexdigest(), source_sha256=_c.sha(p), dt=hx(d['dt']))
    if i in (a, b) or i % 20 == 0: print(i, len(bad), round(time.time() - t0), flush=True)
nd = BM.radau_nodes(d['cfg']['s']); nrm = [float(v) for v in B.nrm]
o = dict(all=not bad, bad=[str(v) for v in bad], what='every coefficient of SlabData from the 128-bit loader contains the coefficient of D', coefficients=n, max_radius_D='%.3g' % float(mr[0]), max_radius_128='%.3g' % float(mr[1]), nodes_nu=[str(v) for v in nd], nodes_text='s = 2 nu - 1', nrm=[hx(v) for v in nrm], tk=[hx(v) for v in _c.XT], K0=hx(X._c.rep.K0), slabs=O)
json.dump(o, open(Of, 'w'), indent=0); print(o['all'], n, o['max_radius_D'], o['max_radius_128'], round(time.time() - t0), 's')
