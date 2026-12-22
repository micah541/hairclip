"""[cert given CAPD rows + step-1 tail theorem] own recheck of premises rows GS2Cells, GS2Sups, TipS.k0_ge, TipS.D_le (Lean: Glue/GS2Boot.lean, M1Tip.lean)."""
import sys; sys.path.insert(0, '/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/R_C4PI')
from nlin_far import *
from flint import ctx as cx; cx.prec = 80
mx = {}
def upd(n, v, x):
    v = float(arb(abs(v)).upper())
    if v > mx.get(n, (0, 0))[0]: mx[n] = (v, x)
cov = 0.0
def do(xa, xb, k):
    global cov; lo, hi = float(xa.lower()), float(xb.upper()); assert lo <= cov + 1e-9, (lo, cov); cov = max(cov, hi)
    n = max(1, int((hi - lo) * 256) + 1)
    for i in range(n):
        a = xa + (xb - xa) * i / n; b = xa + (xb - xa) * (i + 1) / n; y, h = slow(a, b, float(((a + b) / 2).mid())); l, u = float(a.lower()), float(b.upper())
        if l <= 8: upd('GS2Cells', k * (arb('1e-4') + arb('2.5e-4') * abs(y[0]) + arb('2.5e-4') ** 2 * abs(h[0])), l)
        if u >= 8 and l <= 16.25: upd('A.k', k, l); upd('A.psi3', y[0], l); upd('A.h2', h[0], l)
        if u >= 16.25: upd('B.k', k, l); upd('B.psi3', y[0], l); upd('B.h2', h[0], l)
        upd('C.dpsi3', y[1], l); upd('C.dh2', h[1], l)
grp = [R[i:i + 10] for i in range(0, len(R), 10)][::-1]
for j, g in enumerate(grp):
    tb = TT if j == 0 else arb(g[-1][1]); do(TT - tb if j else arb(0), TT - arb(g[0][0]), ball(min(r[17] for r in g), max(r[18] for r in g)))
s = 13 * 64
while cov < 60:
    a, b = arb(s) / 64, arb(s + 1) / 64; do(a - ST, b - ST, arb(0, HT.profile_bounds(a)[0].upper())); s += 1
print('covered [0,', cov, ']'); L = dict(GS2Cells=5.40e-4) | {'A.k': 5e-3, 'A.psi3': 140, 'A.h2': 430, 'B.k': 1e-4, 'B.psi3': 2400, 'B.h2': 32100, 'C.dpsi3': 83.4, 'C.dh2': 1700}
for n, v in mx.items(): print('PASS' if v[0] <= L[n] else 'FAIL', n, v[0], 'at x =', round(v[1], 3), '<=', L[n])
r = R[-1]; print('last row k', r[17], r[18], 'q', r[15], r[16], 'p', r[13], r[14], 'tip in', TT)
