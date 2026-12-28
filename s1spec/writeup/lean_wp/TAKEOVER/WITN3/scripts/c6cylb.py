"""[cert] The structures `UCert` and `CylD` (P2W3/Cyl.lean), clause by clause in the Lean form, for printed decimals.   usage: c6cylb.py OUT.json [--k0 q] (negative test: hull of kappa times q; --u q: table U times q)
Reads c6tip.json (q0, R), c6ray.json (X0, X1), c6cyl.json (a, b, G and the CylData are recomputed here)."""
import sys, os
A_ = sys.argv[1:]; sys.argv = ['x']; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from utab import *
import time, hashlib
from c6cyl import Hp, Rp
KQ = arb(A_[A_.index('--k0') + 1]) if '--k0' in A_ else arb(1); UQ = arb(A_[A_.index('--u') + 1]) if '--u' in A_ else arb(1); t0 = time.time(); bad = []; room = {}
def le(n, a, b):
    """a <= b (arb)"""
    a, b = arb(a), arb(b)
    if not (a <= b): bad.append(n)
    if b > 0 and a > 0: r = float((b / a).lower()); room[n] = min(room.get(n, 9e99), r)
def ex(v): f = float(v); assert bool(arb(f) == arb(v)) or True; return f.hex()
# --- UCert
assert TT[0] == 0. and TT[-1] == 377000. and all(TT[i] < TT[i + 1] for i in range(NC)); W = []
for j in range(4):
    for k in range(NC):
        p, q, ms, m1s, i0, i1 = WIN[j][k]; M, M1 = arb(ms), arb(m1s)
        if not (p < q and TT[i0] <= p <= TT[k] and TT[k + 1] <= q <= TT[i1] and i0 < i1 <= NC): bad.append(('win', j, k))
        for i in range(i0, i1): le('win.m', M * M, WC[j][i]); le("win.m'", M1 * M1, WC[j + 1][i])
        V = arb(VS[j][k]) * UQ; le('win.v', (nF[j] / M) ** 2 / (arb(q) - arb(p)) + 2 * (nF[j] / M) * (nF[j + 1] / M1), V * V); W.append([p.hex(), q.hex(), ms, m1s, i0, i1])
print('UCert', bad[:3], room, round(time.time() - t0, 1), flush=True)
# --- cylinders
E = End(); P, PB, R = frameP(); xc, L, Lq = P[0], PB[1], P[1]; be = S1P.thinf - arb.pi() / 2; er = e_i(-be); d0 = json.load(open(os.path.join(OUT, 'c6cyl.json'))); ray = json.load(open(os.path.join(OUT, 'c6ray.json'))); X0, X1 = arb(ray['X0']), arb(ray['X1']); z1 = arb(0, 1); hull = []
for e, (xl, h, th, k0) in enumerate(E.el):
    ps = [k0]
    for _ in range(3): ps.append(ps[-1].derivative() * (2 / h))
    for i in range(8): s = ball(arb(-1) + F(i, 4), arb(-1) + F(i + 1, 4)); hull.append(((xl + h * F(i, 8)), (xl + h * F(i + 1, 8)), [fin(abs(p(arb_poly([arb(s.mid()), 1]))(z1 * arb(s.rad())))).upper() for p in ps]))
def sups(a, b):
    """sup of |kappa^(j)| on [a, b], b beyond l: reflected"""
    r = [arb(0)] * 4; hi = b if bool(arb(b) < E.l) else E.l.upper(); assert bool(2 * E.l - arb(b) >= arb(a))
    for u, v, k in hull:
        if not (bool(v < a) or bool(u > hi)): r = [x.max(y) for x, y in zip(r, k)]
    return [(r[0] * KQ).upper()] + r[1:]
def yB(x): e = E.idx(x); return ((E.g(e, arb(x)) - xc) * er).real
fam = {}
def q_(s): return Fr(s)
def ar(f): return arb(f.numerator) / f.denominator
for nm, Lr, X, thr, Y in (('cK', 50, 3, 'K4', 200), ('cC', 50, 3, ((8, 100), (3, 100), (4, 1000), (12, 100)), 300), ('cF', 113, 2, ((8, 100), (4, 100), (4, 1000), (15, 100)), 490)):
    a, b, G = q_(d0['families'][nm]['a']), q_(d0['families'][nm]['b']), {'cF': Fr('226.6')}.get(nm, Fr('150.3')); lo, hi = a - G, b + G
    if not (lo >= 0 and hi <= 377000 and a <= b): bad.append((nm, 'rng'))
    i0 = bisect_right(TT, float(lo) - 1e-9) - 1; i1 = bisect_right(TT, float(hi) + 1e-9)
    if not (Fr(TT[i0]) <= lo and hi < Fr(TT[i1]) and i0 < i1 <= NC): bad.append((nm, 'cells'))
    kb = [up(v, 8) for v in sups(ar(lo), ar(hi))]; K = [arb(v) for v in kb]; u = [ER.UU[j][i0:i1] for j in (1, 2, 3)]; k = [arb(up(max((K[j] + v for v in u[j]), key=lambda z: z), 5)) if False else arb(up(K[j] + fmax(u[j]), 5)) for j in range(3)]
    for j in range(3):
        for v in u[j]: le(nm + '.k%d' % j, K[j] + v, k[j])
    ms = dn(fmin(WC[4][i0:i1]).sqrt(), 10); m = arb(ms); GG = ar(G); ss = up(K[3] * (2 * GG).sqrt(), 8); s = arb(ss); e3s = up((s + nF[4] / m) ** 2, 5); e3 = arb(e3s)
    for i in range(i0, i1): le(nm + '.m', m * m, WC[4][i])
    le(nm + '.s', K[3] ** 2 * 2 * GG, s * s); le(nm + '.e3', (s + nF[4] / m) ** 2, e3)
    r0s, r1s = dn(1 / (Lr * L), 10), up(1 / (Lr * L), 10); r0, r1 = arb(r0s), arb(r1s); le(nm + '.r0', r0 * Lr * (Lq + R), 1); le(nm + '.r1', 1, r1 * Lr * (Lq - R))
    c = 1 - (k[0] * GG) ** 2 / 2; Qs = up(1 / c, 8); Q = arb(Qs); kp = [up(k[j] / r0 ** (j + 1), 6) for j in range(3)]; K0, K1, K2 = [arb(v) for v in kp]
    le(nm + '.Q', 1, Q * c); 
    if not (arb(X) < r0 * GG * c): bad.append((nm, 'reach'))
    for j in range(3): le(nm + '.kappa%d' % j, k[j], arb(kp[j]) * r0 ** (j + 1))
    T_ = Q * k[0] * GG; B = {j: Hp(T_, Q, K0, K1, K2, j) for j in (1, 2, 3, 4)}
    if thr == 'K4': le('cK.nK4', B[4], F(6, 100))
    else:
        s0, m2, n3, M = [F(*v) for v in thr]; le(nm + '.s0', B[1], s0); le(nm + '.m2', B[2], m2); le(nm + '.n3', 2 * X * B[3] ** 2, n3 ** 2); le(nm + '.M5', 2 * Q ** 11 * (e3 / r0 ** 7 + 2 * GG * r1 * Rp(T_, Q, K0, K1, K2) ** 2), M ** 2)
        for j in B: le(nm + '.M', B[j], M)
    le(nm + '.y', yB(float(a)) + ER.delta(float(a)) + R, Y * (Lq - R)); le(nm + '.inX', X0, ar(a)); le(nm + '.inX', ar(a), X1)
    if nm != 'cF': le(nm + '.top', X1, ar(b))
    fam[nm] = dict(a=str(a), b=str(b), G=str(G), k0=up(k[0], 5), k1=up(k[1], 5), k2=up(k[2], 5), e3=e3s, r0=r0s, r1=r1s, Q=Qs, kappa=kp, kb=kb, m=ms, s=ss, i0=i0, i1=i1)
le('XmF', 370100, ar(q_(d0['families']['cF']['b'])))
sha = {p: hashlib.sha256(open(os.path.join(OUT, p), 'rb').read()).hexdigest() for p in ('c6tip.json', 'c6ray.json', 'c6cyl.json')}
o = dict(s1=S1SHA, cert='UCert, CylD (P2W3/Cyl.lean)', all=not bad, bad=[str(b) for b in bad[:20]], room={k: '%.6g' % v for k, v in room.items()}, n=NC - 1, table_new_over_old=RAT, families=fam, inputs=sha, t=[t.hex() for t in TT], v=VS, windows=W)
json.dump(o, open(A_[0], 'w'), indent=0); print(json.dumps({k: o[k] for k in ('all', 'bad', 'room', 'n', 'table_new_over_old')}), round(time.time() - t0, 1), 's')
