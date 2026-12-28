"""tampered data must be rejected: rate (mu lowered), fields (r3, A1, w, mean ball, last)"""
import fields, rate_f, copy
from fcore import *
j, js = load(44); pr, CI = centre(44, j); S = rate_f.Slab(CI, pr); Q = int(j['Q']); mu = j['N'][5]['mu']
st = lambda: dict(lv=0, N=0, K=60.)
rate_f.LAD = rate_f.LAD[:5]
print('rate true', rate_f.piece(S, 5, Q, mu, st())[0]); r = {d: rate_f.piece(S, 5, Q, mu - d, st())[0] for d in (abs(mu) * .5 + 1, abs(mu) + 50)}; print('rate lowered mu', mu, r); assert not any(r.values())
LD = lean(); beta, e = init(); L0 = fields.load
def run(f, k=20):
    def L(i):
        a, b = L0(i)
        if i == k: a = copy.deepcopy(a); f(a)
        return a, b
    fields.load = L; p, _ = L0(k - 1); pr, CI = centre(k - 1, p); ctx.prec = 520
    prev = (p, [sum((arb((int(CI[a][m]), -pr)) for a in range(p['K'] + 1)), arb(0)) for m in range(p['M'])]); r, _ = fields.slab(k, prev, LD, beta, e, 69); return r['ok'], [str(x) for x in r['bad'][:2]]
def s3(a): a['N'][0]['r3'] *= .4
def sA(a): a['N'][3]['A1'] = a['N'][3]['A0']
def sw(a): a['w'] *= .5
def sm(a): a['Lsub'][2][0] = str(int(a['Lsub'][2][0]) + 4 * int(a['Lsub'][2][2]) * 2 ** 40) if False else a['Lsub'][3][0]
def sT(a): a['T'][2] *= .9
for f in (lambda a: None, s3, sA, sw, sm, sT): print(f.__name__, run(f), flush=True)
