"""[cert given CAPD rows, step-1 tail theorem, outA5 hull of F and the bump bound] own quadrature + sups; writes quad_out.json (lo, hi)."""
import sys, json, time, math
sys.path.insert(0, '/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/R_C4PI')
from own_int import *
t0 = time.time(); ball = lambda a, b: arb(a).union(arb(b)); ab = lambda z: arb(abs(z).upper())
def rows(p):
    r = []
    for l in open(p):
        if l.startswith('END'): break
        r.append([float(t) for t in l.split()])
    return r
R = rows('/home/claude/s1_tight/prof/prof_tight.txt') + rows('/home/claude/s1_tight/ext813/ext813_prof.txt'); R.sort(key=lambda r: r[0])
TTlo, TThi = map(float, open('/home/claude/s1_tight/curve_br2.txt').readline().split()[1:]); TT = ball(TTlo, TThi); ST = 8 - TT
def atoms(p, q, k, m, d):                                # Taylor series from p'=-kq, q'=1+kp, k'=m, m'=p/4, d'=k
    P, Q, K, M, Dl = [p], [q], [k], [m], [d]
    for n in range(N - 1):
        kq = sum((K[i] * Q[n - i] for i in range(n + 1)), arb(0)); kp = sum((K[i] * P[n - i] for i in range(n + 1)), arb(0))
        P.append(-kq / (n + 1)); Q.append(((1 if n == 0 else 0) + kp) / (n + 1)); Dl.append(K[n] / (n + 1)); k1 = M[n] / (n + 1); m1 = P[n] / 4 / (n + 1); K.append(k1); M.append(m1)
    return [S(v) for v in (P, Q, K, M, Dl)]
last = R[-1]; D0 = TT - arb(last[2]); thT = ball(last[11], last[12]) - ball(last[17], last[18]) * D0        # th(tip); d th/d tau = -k
# F = e^phi w*: outA5 hulls of F (ws0) and e^phi w*' (ws1); F' = ws1 + phi' ws0; nodes = intersections of neighbouring hulls, then mean value form in each row
FR = []; T0_ = A(Fr(2884857583980813, 281474976710656)); CC = TT / T0_
for l in open('/home/claude/s1spec/step3/outA5.txt'):
    g = l[:2]
    if g not in ('MB', 'MC'): continue
    v = [float(t) for t in l.split()[1:]]
    if g == 'MB': FR.append([32 - arb(v[1]), 32 - arb(v[0]), ball(v[12], v[13]), ball(v[14], v[15]), 0])
    else: FR.append([CC * (T0_ - v[1]) + ST, CC * (T0_ - v[0]) + ST, ball(v[20], v[21]), ball(v[22], v[23]) * ball(0.99999, 1.00001), 1 if v[0] >= 10.2490 - 4 - 1e-2 else 0])
FR.sort(key=lambda r: float(r[0].mid()))
for r in FR: X_ = r[0].union(r[1]) - ST; r[3] += X_ / 3 * (1 + X_ * X_) ** (arb(-1) / 3) * r[2]
BUMP = arb((0.8324 * 9.0923e-8 + 0.4245 * 2.5707e-7) * 1.01); fj0 = [0]
def isec(a, b):
    lo, hi = max(a.lower(), b.lower()), min(a.upper(), b.upper()); assert lo <= hi, ('empty', a, b); return arb(lo).union(arb(hi))
for a_, b_ in zip(FR, FR[1:]): assert abs(a_[1] - b_[0]).upper() < 1e-8, ('gap', a_[1], b_[0])
ND = [FR[0][2]] + [isec(a_[2], b_[2]) for a_, b_ in zip(FR, FR[1:])] + [FR[-1][2]]          # F at the joins (joins equal up to 1e-8: covered by the 1e-8 pad below)
ND = [z + arb(0, 1e-8) for z in ND]
for i, r in enumerate(FR): ND[i + 1] = isec(ND[i + 1], ND[i] + r[3] * (r[1] - r[0]) + arb(0, 1e-8))
for i in range(len(FR) - 1, -1, -1): ND[i] = isec(ND[i], ND[i + 1] - FR[i][3] * (FR[i][1] - FR[i][0]) + arb(0, 1e-8))
FL = [(float(r[0].lower()), float(r[1].upper())) for r in FR]
def Fh(sa, sb):
    while FL[fj0[0]][1] < sa and fj0[0] < len(FR) - 1: fj0[0] += 1
    i = max(0, fj0[0] - 3); out = None; bm = 0
    while i < len(FR) and FL[i][0] <= sb:
        if FL[i][1] >= sa:
            r = FR[i]; X = arb(max(sa, FL[i][0])).union(arb(min(sb, FL[i][1]))); h = isec(r[2] + arb(0, 1e-8), isec(ND[i] + r[3] * (X - r[0]), ND[i + 1] - r[3] * (r[1] - X)) + arb(0, 1e-8)); out = h if out is None else out.union(h); bm = max(bm, r[4])
        i += 1
    return out, bm
AGL = A(Fr('0.983055791092600994574013384408317506313323974609375'))
names = ['Lf1', 'Lf2', 'gA', 'gB', 'g0', 'h2c', 'f1', 'f2']; n8 = 8
G = [[arb(0)] * n8 for _ in range(n8)]; PF = [arb(0)] * n8; F2lo = arb(0); F2hi = arb(0); L1b = [arb(0)] * n8
B = {k: arb(0) for k in ['RA2', 'RB2'] + [f'{a}_{j}' for a in ('e1', 'e2', 'Pq0', 'Pc0') for j in range(3)] + ['rAs1','rAs2']}
SUP = {k: arb(0) for k in ('CD1', 'CD0', 'CA1', 'CA0', 'CB0', 'ku')}; AGm = arb(2)
AM = A(Fr('2.5e-4')); al = arb(0, AM)
def smooth7(u): return u ** 4 * (35 - 84 * u + 70 * u ** 2 - 20 * u ** 3)
dd = lambda f, k=1: (f if k == 0 else dd(f.derivative(), k - 1))
def build(sig, at, fl, rc):
    """series of the 8 functions (order >= 2) and rho/rho(rc)"""
    p, q, k, m, d = at; s = S([sig, 1]); x = s - ST; w = powser(1 + x * x, arb(2) / 3) / 4; rho = (rc - w).exp()
    cth, psi2 = d.sin(), d.cos()
    if fl < 29: chi = S([1])
    else: chi = smooth7((32 - s) / 3)
    ys = [f.at(x, xf) for f, xf in ((PSI, fl - STf), (H2, fl - STf))]
    return p, q, k, m, cth, psi2, chi, ys, rho
STf = float(ST.mid())
def cu(b, L0):
    p, q, k, m, cth, psi2, chi, (y, h), rho = b; y1, h1 = y.derivative(), h.derivative(); c0 = L0(k, m, p); o = []
    for f in (chi * p, chi * psi2):
        r = rho * f; Lr = -dd(r, 4) - dd(k * k * r, 2) + dd((5 * k * m + q / 4) * r) + c0 * r; o.append(Lr / rho)
    return o + [chi * (y - q * y1), chi * y1 * cth, chi * y, chi * h, chi * p, chi * psi2], rho
C0 = lambda k, m, p: arb(1) / 4 - 3 * m * m - k * p
def coeff(f, i):
    c = f.coeffs(); return c[i] if i < len(c) else arb(0)
def cell(sa, sb, sc, atc, ath, first=False, last_=False):
    """sa, sb, sc arb (sigma); atc centre state at sc, ath hull state; accumulates"""
    global AGm, F2lo, F2hi
    fa, fb, fc = float(sa.lower()), float(sb.upper()), float(sc.mid()); X = sa.union(sb)
    u, v = sb - sc, sa - sc; h0 = sb - sa; I1 = (u * u - v * v) / 2; I2 = (u ** 3 - v ** 3) / 3
    xc = sc - ST; rc = (1 + xc * xc) ** (arb(2) / 3) / 4; e0 = (-rc).exp()
    bc = build(sc, atoms(*atc), fc, rc); fcs, rr = cu(bc, C0)
    # hull: union over slow pieces met
    x1, x2 = fa - STf - 2e-9, fb - STf + 2e-9; brs = [float(t) for t in BR if x1 <= float(t) <= x2]; locs = [fc] if not brs else [brs[0] + STf - 1e-7, brs[0] + STf + 1e-7]
    H = None
    for lo in locs:
        bh = build(X, atoms(*ath), lo if fa < 29 <= fb and lo < 29 and False else (min(lo, 28.99) if fb <= 29 + 1e-12 else max(lo, 29.0)), rc)
        # slow functions at the right piece
        xs = S([X, 1]) - ST; ys = [f.at(xs, lo - STf) for f in (PSI, H2)]; bh = bh[:7] + (ys, bh[8]); fh, rh = cu(bh, C0)
        val = [[coeff(rh * fh[i], 0)] for i in range(8)]
        g = [[coeff(rh * fh[i] * fh[j], 2) if j <= i else None for j in range(8)] for i in range(8)]
        gl = [coeff(rh * fh[i], 2) for i in range(8)]
        y0, y1, hh0, hh1 = coeff(ys[0], 0), coeff(ys[0], 1), coeff(ys[1], 0), coeff(ys[1], 1)
        cur = (val, g, gl, [y0, y1, hh0, hh1], coeff(rh, 0), coeff(bh[6], 0))
        if H is None: H = cur
        else: H = ([[a[0].union(b[0])] for a, b in zip(H[0], cur[0])], [[None if a is None else a.union(b) for a, b in zip(r1, r2)] for r1, r2 in zip(H[1], cur[1])],
                   [a.union(b) for a, b in zip(H[2], cur[2])], [a.union(b) for a, b in zip(H[3], cur[3])], H[4].union(cur[4]), H[5].union(cur[5]))
    val, g2, gl, yy, rh0, chh = H
    for i in range(8):
        for j in range(i + 1):
            f = rr * fcs[i] * fcs[j]; G[i][j] += e0 * (coeff(f, 0) * h0 + coeff(f, 1) * I1 + g2[i][j] * I2)
    FF, bump = Fh(fa, fb); Fm, Fr_ = arb(FF.mid()), arb(FF.rad())
    for i in range(8):
        f = rr * fcs[i]; T = e0 * (coeff(f, 0) * h0 + coeff(f, 1) * I1 + gl[i] * I2); s_ = ab(e0 * val[i][0]) * h0
        if fb <= 29 + 1e-12: PF[i] += Fm * T + arb(0, (Fr_ * s_).upper())
        else: PF[i] += arb(0, (ab(FF) * s_).upper())
        if bump: L1b[i] += s_ * BUMP
    rhoh = ab(e0 * rh0); f3h = ab(FF) + (BUMP if bump else 0); W = ab(rhoh * h0)
    F2hi += W * f3h * f3h
    if fb <= 29 + 1e-12:
        fl = max(0.0, float(abs(FF).lower())) ; fl = max(arb(fl) - (BUMP if bump else 0), arb(0)); F2lo += arb((e0 * rh0).lower()) * h0 * fl * fl if fl > 0 else 0
    pH, qH, kH, mH, dH = ath; y0, y1, hh0, hh1 = yy; q_, k_, c_ = ab(qH), ab(kH), ab(dH.sin())
    c1 = ab(pH) * ab(chh), ab(dH.cos()) * ab(chh), f3h
    u0 = al * y0 + al * al * hh0; den = 1 - kH * u0; ra = ab(qH * hh1 - hh0 + qH * (y1 + al * hh1) * kH * (y0 + al * hh0) / den); rb = ab(c_ * (hh1 + (y1 + al * hh1) * kH * (y0 + al * hh0) / den))
    B['RA2'] += W * (ab(chh) * ra) ** 2; B['RB2'] += W * (ab(chh) * rb) ** 2
    u0a, u1a = ab(AM * ab(y0) + AM * AM * ab(hh0)), ab(AM * ab(y1) + AM * AM * ab(hh1)); ag = arb((1 - k_ * (u0a + A(Fr('0.02')))).lower()); AGm = min(AGm, ag)
    for n_, vv in (('CD1', q_ * k_ / (4 * ag * ag)), ('CD0', q_ * u1a * k_ * k_ / (4 * ag ** 3)), ('CA1', q_ / ag), ('CA0', q_ * u1a * k_ / ag ** 2), ('CB0', u1a * k_ / ag ** 2)): SUP[n_] = max(SUP[n_], ab(vv))
    m3 = A(Fr(1, 1000)); u0b, u1b = ab(y0) + m3 * ab(hh0), ab(y1) + m3 * ab(hh1)
    for j in range(3):
        B[f'e1_{j}'] += W * c1[j] * (u0b + q_ * u1b / AGL); B[f'e2_{j}'] += W * c1[j] * c_ * u1b / AGL
def main():
    from flint import ctx as cx; cx.prec = 80
    GR = 4; n = 0
    # tau ascending = sigma descending; process sigma ascending for Fh
    grp = [R[i:i + GR] for i in range(0, len(R), GR)][::-1]
    un = lambda g, j: ball(min(r[13 + 2 * j] for r in g), max(r[14 + 2 * j] for r in g))
    for gi, g in enumerate(grp):
        ta, tb = arb(g[0][0]), arb(g[-1][1]); c = g[len(g) // 2]
        if gi == 0: tb = TT
        hull = [un(g, j) for j in range(5)]; cen = [ball(c[3 + 2 * j], c[4 + 2 * j]) for j in range(5)]; hull[4] -= thT; cen[4] -= thT
        cell(8 - tb, 8 - ta, 8 - arb(c[2]), cen, hull); n += 1
        if n % 5000 == 0: print(n, f'{time.time()-t0:.0f}s', flush=True)
    th13 = ball(R[0][11], R[0][12]).union(ball(R[0][17], R[0][18])) - thT
    for i in range(13 * 200, 32 * 200):
        sa, sb = arb(i) / 200, arb(i + 1) / 200; kb, mb, pb, qs = HT.profile_bounds(sa); mu = (sa / 4) ** (arb(1) / 3)
        kb0, *_ = HT.profile_bounds(arb(13)); dl = th13 + arb(0, (kb0 / (arb(13) / 4) ** (arb(1) / 3)).upper()); bl = lambda z: arb(0, z.upper()); sc = (sa + sb) / 2
        cell(sa, sb, sc, [bl(pb), sc + bl(qs), bl(kb), bl(mb), dl], [bl(pb), sa.union(sb) + bl(qs), bl(kb), bl(mb), dl]); n += 1
    e = lambda z: [float(z.lower()), float(z.upper())]
    out = dict(cells=n, names=names, G=[[e(G[max(i, j)][min(i, j)]) for j in range(8)] for i in range(8)], PF=[e(PF[i] + arb(0, L1b[i].upper())) for i in range(8)], F2=[float(F2lo.lower()), float(F2hi.upper())],
               box={k: e(v) for k, v in B.items()}, sup={k: e(v) for k, v in SUP.items()}, AGmin=e(AGm), thT=e(thT))
    json.dump(out, open('quad_out.json', 'w'), indent=1); print(json.dumps(out, indent=0)[:200], f'{time.time()-t0:.0f}s')
if __name__ == '__main__': main()
