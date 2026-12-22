"""[cert, given the CAPD rows, the step-1 tail theorem, and the hull of F in outA5.txt] Independent recomputation of the C^4-dependent fixed numbers
from the LEAN definitions.  psi3C, h2C are evaluated from SDDef/Data.lean + Basis.lean (own code; c4fun is not imported).
Quadrature: in x, on each CAPD row (length 2e-4): int g = g0*h + g1*[..]/2 + g2(hull)*[..]/3 with Taylor series obtained from the profile ODE."""
import sys, re, json, math, time
from fractions import Fraction as Fr
from flint import arb, arb_series, ctx
ctx.prec = 128
sys.path[:0] = ['/home/claude/s1spec/step3']
import hstail as HT
LEAN = '/mnt/c/Users/micahw/hairclip/lean/CWFlow/Hairclip'
strip = lambda s: re.sub(r'--[^\n]*', ' ', re.sub(r'/-.*?-/', ' ', s, flags=re.S))
D = strip(open(f'{LEAN}/SDDef/Data.lean', encoding='utf-8').read()); BS = strip(open(f'{LEAN}/SDDef/Basis.lean', encoding='utf-8').read())
A = lambda q: arb(Fr(q).numerator) / arb(Fr(q).denominator)
num = {m[1]: Fr(int(m[2]), int(m[3] or 1)) for m in re.finditer(r'def (\w+) : ℝ := \(?(-?\d+)(?: / (\d+))?', D)}
def coefs(n):
    t = re.search(r'def %s : List \(List ℝ\) := \[(.*?)\]\s*\]' % n, D, re.S)[1] + ']'
    return [[A(Fr(int(a), int(b or 1))) for a, b in re.findall(r'\((-?\d+)(?: / (\d+))? : ℝ\)', r)] for r in re.findall(r'\[(.*?)\]', t)]
herm = {}
for s in 'LR':
    t = re.search(r'def phi%s : ℕ → ℕ → ℝ(.*?)\| _, _' % s, BS, re.S)[1]
    for m in re.finditer(r'\| (\d), (\d) => \(?(-?\d+)(?: / (\d+))?', t): herm[s, int(m[1]), int(m[2])] = Fr(int(m[3]), int(m[4] or 1))
BR = [Fr(x) for x in re.findall(r'\d+(?:/\d+)?', re.search(r'def slowBreaksPos : List ℝ :=\s*\[(.*?)\]', strip(open(f'{LEAN}/U1/Defs.lean', encoding='utf-8').read()), re.S)[1])]
assert len(BR) == 21 and BR[0] == 0 and BR[20] == 28
N = 7                                                     # series length
S = lambda c, n=None: arb_series(list(c), prec=n or N)
fac = [math.factorial(i) for i in range(12)]
def powser(base, e): return (base.log() * e).exp()
class Slow:
    def __init__(s, pre, lam):
        s.co = coefs(pre + 'CoefL'); s.lam = A(num['slowLAMT']) * lam; s.st, s.XC, s.c1, s.c2 = (A(num[pre + k]) for k in ('STIP', 'XC', 'C1', 'C2'))
        s.hl = [None] * 20; s.hr = [[arb(0)] * 5 for _ in range(20)]
        z = s.raw(0, S([0, 1])); s.hl[0] = [arb(0), -z[1], arb(0), -6 * z[3], arb(0)]
        for e in range(19):
            x = S([A(BR[e + 1]), 1]); l, r = s.raw(e, x), s.raw(e + 1, x); s.hl[e + 1] = [(l[k] - r[k]) * fac[k] for k in range(5)]
        x = S([A(28), 1]); l, r = s.raw(19, x), s.ext(x); s.hr[19] = [(r[k] - l[k]) * fac[k] for k in range(5)]
        s.poly = [s.mono(e) for e in range(20)]
    def raw(s, e, x):
        a, b = A(BR[e]), A(BR[e + 1]); y = 1 - 2 * (x - a) / (b - a); b1 = b2 = S([0])
        for c in reversed(s.co[e][1:]): b1, b2 = 2 * y * b1 - b2 + c, b1
        return y * b1 - b2 + s.co[e][0]
    def mono(s, e):                                      # raw + correction, exact-coefficient polynomial in (x - mid)/half
        a, b = A(BR[e]), A(BR[e + 1]); from flint import arb_poly
        y = arb_poly([0, 1]); T = [arb_poly([1]), -y]
        while len(T) < len(s.co[e]): T.append(-2 * y * T[-1] - T[-2])
        P = sum((T[i] * c for i, c in enumerate(s.co[e])), arb_poly([0])); h = (y + 1) * (arb(1) / 2); L = b - a
        for side, H in (('L', s.hl[e]), ('R', s.hr[e])):
            for d in range(5):
                for i in range(10):
                    if (side, d, i) in herm: P += h ** i * (H[d] * L ** d * A(herm[side, d, i]))
        return P, (a + b) / 2, (b - a) / 2
    def ext(s, x):
        sg = x + s.st; a = 1 - 4 * s.lam; aj = arb(1); r = S([0])
        for j in range(4):
            if j: aj = aj * (a - 4 * j + 4) * (a - 4 * j + 3) * (a - 4 * j + 2) * (a - 4 * j + 1) / j
            r += aj * powser(sg, a - 4 * j)
        t = arb(4) / 3
        return s.c1 * r + s.c2 * (-3 * powser(sg / 4, t) + 3 * ((s.XC + s.st) / 4) ** t).exp()
    def at(s, xs, fl):                                   # xs series, fl float location used to select the piece (cells never cross a break: caller unions)
        if fl >= 28: return s.ext(xs)
        e = next(i for i in range(20) if fl < BR[i + 1]); P, m, h = s.poly[e]; y = (xs - m) / h; r = S([0])
        for c in reversed(P.coeffs()): r = r * y + c
        return r

PSI, H2 = Slow('psi', 1), Slow('h2', 2)
if __name__ == '__main__':
    sys.path[:0] = ['/home/claude/s1spec/step3nl_v4c/agent_int/v3']
    import c4fun as C4                                    # comparison only
    w = [0.0, 0.0]; wj = 0.0
    pts = [0.0, 0.03, 0.4999, 0.5001, 0.77, 1.4, 1.9999, 2.0001, 3.3, 4.9999, 5.0001, 7.7, 9.9999, 10.0001, 13.7, 16.99, 17.01, 21.7, 25.99, 26.01, 27.5, 27.9999, 28.0001, 31.2, 34.2, 57.0]
    for i, (own, C) in enumerate(((PSI, C4.PSI), (H2, C4.H2))):
        for x in pts:
            a = own.at(S([arb(x), 1]), x); b = C.jets_any(arb(x), x, 5)
            w[i] = max(w[i], max(float(abs(a[k] * fac[k] - b[k]).upper()) / max(1, float(abs(b[k]).upper())) for k in range(5)))
        for e in range(1, 20):                            # C^4 joins
            x = S([A(BR[e]), 1]); l, r = own.at(x, float(BR[e]) - 1e-9), own.at(x, float(BR[e])); wj = max(wj, max(float(abs(l[k] - r[k]).upper()) for k in range(5)))
    print('own psi3C/h2C jets 0..4 vs c4fun at', len(pts), 'points, max rel diff', w, '; max own jump at joins', wj)
