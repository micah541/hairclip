"""[cert] sup |th_(m+1)(y)|, m = 0,1,2, on moving windows y in [(r_j - 2W) l, (r_(j+1) + 2W) l], all times of the slab (clause `kc` of P2W2/CertM.lean).
Boxes: K time pieces x NS subcells per element, Taylor models of slabc.py (c1.py's `kbs`).  Output: B[j][m] = decimal string >= sup |th_(m+1)| l1^(m+1), l1 = printed upper end of l (c1_run1).
usage: c1h.py OUTFILE first last"""
import sys, os
sys.path.insert(0, os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../P2CERT/scripts')))
from c1 import *
RC = [F(k, 100) for k in range(10, 99, 2)]; W2 = F(1, 10000)
C1 = {d['slab']: d for d in map(json.loads, open(os.path.join(OUT, 'c1_run1.jsonl')))}
def slab(i, K=8, NS=16):
    a0 = TCA if i == 2 else None; B = base(i); st = st0(); els = []; tr = lambda P: rec_t(P, a0).ttrunc(TD); ell = rec_p(B.ell, a0); l1 = arb(C1[i]['l'][1])
    assert bool(T.trange(ell).upper() <= l1 * (1 + F(1, 10 ** 8)))
    for e in range(B.N):
        A = SC.std_element(B, e, st); st = nxt(A); xe, h = rec_p(B.x[e], a0), rec_p(B.h[e], a0)
        if bool(T.trange(xe + h) < l1 * F(9, 100)): continue
        els.append(([tr(A[n]) for n in ('kap', 'kx', 'kxx')], xe, h))
    best = [[None] * 3 for _ in RC[1:]]
    for tbp, lo, hi in pieces(K):
        lb = T.trange(loc(ell, lo, hi)); g = arb_poly([(lo + hi) / 2, (hi - lo) / 2])
        for k, xe, h in els:
            kl = [[p for p in q.P] for q in k]
            for m in range(NS):
                a, b = arb(-1) + F(2 * m, NS), arb(-1) + F(2 * m + 2, NS); s = (a + b) / 2 + arb(0, 1) * F(1, NS); r = T.trange((loc(xe, lo, hi) + loc(h, lo, hi) * ((1 + s) / 2))) / lb
                js = [j for j in range(len(RC) - 1) if not (r.upper() < RC[j] - W2 or r.lower() > RC[j + 1] + W2)]
                if not js: continue
                sp = arb_poly([(a + b) / 2, (b - a) / 2])
                for q in range(3):
                    v = arb(0); tn = arb(1)
                    for p in k[q].P: v += T.trange(p(sp)) * tn; tn = arb(tbp) * tn if False else tn * tbp
                    v = fin(v.abs_upper()) * l1 ** (q + 1)
                    for j in js: best[j][q] = amax(best[j][q], v)
    return dict(slab=i, B=[[up(v, 4) for v in row] for row in best])
if __name__ == '__main__':
    f = sys.argv[1]; done = set(json.loads(l)['slab'] for l in open(f)) if os.path.exists(f) else set()
    for i in range(int(sys.argv[2]), int(sys.argv[3]) + 1):
        if i in done: continue
        t0 = time.time(); r = slab(i); open(f, 'a').write(json.dumps(r) + '\n'); print(json.dumps(r), round(time.time() - t0, 1), 's', flush=True)
