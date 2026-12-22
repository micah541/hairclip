"""[cert given CAPD rows + step-1 tail theorem] NumE02T from the Lean text of GraphOpDefs.lean (c_ijk parsed, not retyped): far clause NF1..NF7 on [12, xChi1] and
tip clause ND7 (d110) on [0,12]; |alpha| <= 2.5e-4, |w0|,|w1| <= etaE2 (Lean); psi3C, h2C from own_int. Adaptive bisection in x, natural intervals; dU0, dU1 by dual numbers."""
import sys; sys.path.insert(0, '/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/R_C4PI')
from quad import *
src = open(LEAN + '/GraphOpDefs.lean', encoding='utf-8').read()
CF = {m[1]: re.sub(r'\s+', ' ', m[2]).replace('^', '**') for m in re.finditer(r'def (c\d\d\d) \(Ji al k m p q u0 u1 : ℝ\) : ℝ :=\n(.*?)\n\n', src, re.S)}; assert len(CF) == 7
def sq(u): b = arb(abs(u).upper()); a = arb(abs(u).lower()); return (a * a).union(b * b)
def pw(x, n):
    r = x
    for _ in range(n - 1): r = r * x
    return r
CF = {k: re.sub(r'(\w+) ?\*\* ?(\d+)', r'pw(\1,\2)', v) for k, v in CF.items()}; assert not any('**' in v for v in CF.values())
code = {k: compile(v.strip(), k, 'eval') for k, v in CF.items()}
class Du:                                                    # value + e*derivative
    def __init__(s, a, b=0): s.a, s.b = arb(a), arb(b)
    def c(o): return o if isinstance(o, Du) else Du(o)
    def __add__(s, o): o = Du.c(o); return Du(s.a + o.a, s.b + o.b)
    __radd__ = __add__
    def __neg__(s): return Du(-s.a, -s.b)
    def __sub__(s, o): return s + (-Du.c(o))
    def __rsub__(s, o): return Du.c(o) - s
    def __mul__(s, o): o = Du.c(o); return Du(s.a * o.a, s.a * o.b + s.b * o.a)
    __rmul__ = __mul__
    def __truediv__(s, o): o = Du.c(o); return Du(s.a / o.a, (s.b - s.a / o.a * o.b) / o.a)
def ev(key, k, m, p, q, U0, U1, d=0):
    if d == 0: al = 1 - k * U0; Ji = 1 / (al * al + sq(U1)).sqrt(); return eval(code[key], dict(pw=pw, Ji=Ji, al=al, k=k, m=m, p=p, q=q, u0=U0, u1=U1))
    u, v = Du(U0, d == 1), Du(U1, d == 2); al = 1 - k * u; g = al * al + v * v; g.a = al.a * al.a + sq(v.a); r = 1 / g.a.sqrt(); Ji = Du(r, -g.b * (r * r * r) / 2)
    return Du.c(eval(code[key], dict(pw=pw, Ji=Ji, al=al, k=k, m=m, p=p, q=q, u0=u, u1=v))).b
def fields(at, a, eta):
    p, q, k, m, _ = at; y, h = a; AL = arb(0, arb('2.5e-4').upper())
    aj = [AL * (y[j] + AL * h[j]) for j in range(5)]; U0, U1 = aj[0] + eta, aj[1] + eta; a2, a3, a4 = aj[2:]; e = lambda s, d=0: ev(s, k, m, p, q, U0, U1, d)
    al = 1 - k * U0; J2 = al * al + sq(U1)
    dF = lambda d: e('c000', d) + e('c100', d) * a2 + e('c010', d) * a3 + e('c001', d) * a4 + e('c110', d) * a2 * a3 + e('c200', d) * a2 * a2 + e('c300', d) * a2 * a2 * a2
    r = dict(NF1=1 - 1 / (J2 * J2), NF2=e('c010') + e('c110') * a2, NF3=e('c100') + 2 * e('c200') * a2 + e('c110') * a3 + 3 * e('c300') * a2 * a2 + k * k,
             NF4=e('c200') + 3 * e('c300') * a2, NF5=e('c110'), NF6=e('c300'), NF7a=dF(1) + 3 * m * m + k * p - U1 * q * k / (4 * al * al), NF7b=dF(2) + 5 * k * m - q * k * U0 / (4 * al))
    return {n: float(abs(v).upper()) for n, v in r.items()}
L = {m[1]: Fr(m[2]) for m in re.finditer(r'\n  (N[DF]\d) := ([\d.e-]+)', open(LEAN + '/E02S/Const.lean').read())}
def slow(xa, xb, lo):
    X = xa.union(xb); br = [float(t) for t in BR if float(xa.lower()) - 1e-9 <= float(t) <= float(xb.upper()) + 1e-9]; o = None
    for l in ([br[0] - 1e-7, br[0] + 1e-7] if br else [lo]):
        v = [[f.at(S([X, 1]), max(l, 0.0))[j] * fac[j] for j in range(5)] for f in (PSI, H2)]; o = v if o is None else [[a.union(b) for a, b in zip(r, s)] for r, s in zip(o, v)]
    return o
best = {}
def run(sa, sb, st, tip, dep=0):
    xa, xb = sa - ST, sb - ST; xm = float(xb.upper()); assert sb > sa
    sl = slow(xa, xb, float(((xa + xb) / 2).mid())); at = st(sa, sb)
    eta = '1e-4' if xm <= 8 else '1e-3' if xm <= 16.25 else '0.02'
    f = fields(at, sl, arb(0, arb(eta).upper()))
    if tip: f = dict(ND7=f['NF5'])
    bad = [n for n, v in f.items() if Fr(v) > L[n[:3]]]
    if bad:
        assert dep < 12, (bad, f, float(xa.mid())); c = (sa + sb) / 2; c = arb(c.mid()); run(sa, c, st, tip, dep + 1); run(c, sb, st, tip, dep + 1); return
    for n, v in f.items():
        if v > best.get(n, (0,))[0]: best[n] = (v, float(xa.mid()))
if __name__ == '__main__':
    from flint import ctx as cx; cx.prec = 80
    grp = [R[i:i + 25] for i in range(0, len(R), 25)][::-1]
    for g in grp:
        hull = [ball(min(r[13 + 2 * j] for r in g), max(r[14 + 2 * j] for r in g)) for j in range(5)]; tb = min(arb(g[-1][1]), TT) if g is not grp[0] else TT
        sa, sb = 8 - tb, 8 - arb(g[0][0]); xb = float((sb - ST).upper()); xa = float((sa - ST).lower())
        if xa <= 12: run(sa, sb, lambda a, b, h=hull: h, True)
        if xb >= 12: run(sa, sb, lambda a, b, h=hull: h, False)
    def tail(a, b):
        kb, mb, pb, qs = HT.profile_bounds(arb(a.lower())); bl = lambda z: arb(0, z.upper()); return [bl(pb), a.union(b) + bl(qs), bl(kb), bl(mb), None]
    for i in range(13 * 40, 32 * 40): run(arb(i) / 40, arb(i + 1) / 40, tail, False)
    for n, (v, x) in sorted(best.items()): print(f'PASS {n:5s} own sup bound {v:.12g} (cell at x = {x:.3f}) <= Lean {float(L[n[:3]]):.12g}, rel room {float(L[n[:3]])/v-1:.2e}')
