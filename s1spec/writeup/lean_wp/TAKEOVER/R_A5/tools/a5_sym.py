#!/usr/bin/env python3
"""R_A5 check, part 1 [sym, exact]: the A5 Lean-shaped objects in the atoms of TipRay/Jets.lean (BA: Y rY rH u k_i b_i; mid: iq = 1/Yp, N_i, P_i).
 (S1) evaluation-difference split, k <= 4:  E_k(b2,b3,b4) = EA + EB2 b2 + EB3 b3 + EB4 b4 + EQ b2^2 with
      EA = E(0,0,0), EB2 = (E(1,0,0) - E(-1,0,0))/2, EB3 = E(0,1,0) - EA, EB4 = E(0,0,1) - EA, EQ = (E(1,0,0) + E(-1,0,0))/2 - EA;
      EB2 = 0 (k <= 1), EB3 = 0 (k <= 2), EB4 = 0 (k <= 3), EQ = 0 (k <= 3).
 (S2) closed forms: EB_kk = r^k cB (k = 2, 3, 4), r = Y iq, cB = rY iq + N0 rH iq^2; EQ(4) closed form; staged EB32.
 (S3) dcB = d/dsigma cB;  dB22 = d/dsigma (r^2 cB - sigma^2) = 2 r r1 cB + r^2 dcB - 2 sigma.
 (S4) chart split: chi_k := E_k - Dat_k(sigma, b) with b2 = w3 + P2, b3 = w4 + P3, D2 = s w2 + s^2 w3, D3 = s w2 + 3 s^2 w3 + s^3 w4 equals
      chiAdd0_k + beta_k2 D2 + beta_k3 D3,  chiAdd0_k = A_k + B_k2 P2 + B_k3 P3 - (B_k2/s - 2 B_k3/s^2) w2, beta_k2 = B_k2/s^2 - 3 B_k3/s^3, beta_k3 = B_k3/s^3,
      A_k = EA_k - Dat_k(s, b0, b1, 0, 0), B_k2 = EB2_k - S(k,2) s^2, B_k3 = EB3_k - S(k,3) s^3   (k <= 3).
 (S5) certificate identification of the D beta22 field: s * dsig(B22_cert / s^2) (n1_chart.py DBETA22, rebuilt verbatim) == dB22/s - 2 B22/s^2 under
      rY = cos d0, rH = sin d0, k_i = d_{i+1}, Y = s + e0, iq = 1/Yp  -- exact at random rational points (Weierstrass t = tan(d0/4)); and B22_cert == B22.
Output R_A5/out/a5_sym.json.  No certified number is produced here."""
import sys, os, json, random, time, hashlib
import sympy as sp
T0 = time.time(); CHK = {}
def ok(name, val):
    CHK[name] = bool(val); print('%-110s %s (%.0fs)' % (name, bool(val), time.time() - T0), flush=True); assert val, name
s, Y, rY, rH, u, iq = sp.symbols('s Y rY rH u iq'); K = sp.symbols('k0:6'); Bs = sp.symbols('b0:6')
al = 1 - K[0] * u; Yp = al * rY - Bs[0] * rH
RULE = {s: sp.Integer(1), Y: Yp, rY: -K[0] * rH, rH: K[0] * rY, u: Bs[0]}
for i in range(5): RULE[K[i]] = K[i + 1]; RULE[Bs[i]] = Bs[i + 1]
def Dsig(e):
    out = sum((sp.diff(e, a) * r for a, r in RULE.items() if e.has(a)), sp.Integer(0))
    if e.has(iq): out += sp.diff(e, iq) * (-iq ** 2 * Dsig(Yp))
    return out
N0 = al * rH + Bs[0] * rY; Fx = N0 * iq
E = [sp.expand(Fx)]
for k in range(1, 5): E.append(sp.expand(Y * iq * Dsig(E[-1])))
print('E_k monomials', [len(sp.Add.make_args(e)) for e in E], '(%.0fs)' % (time.time() - T0), flush=True)
b2, b3, b4 = Bs[2], Bs[3], Bs[4]
at = lambda e, t2, t3, t4: e.subs({b2: t2, b3: t3, b4: t4}, simultaneous=True)
EA, EB2, EB3, EB4, EQ = {}, {}, {}, {}, {}
for k in range(5):
    EA[k] = sp.expand(at(E[k], 0, 0, 0)); p1 = at(E[k], 1, 0, 0); m1 = at(E[k], -1, 0, 0)
    EB2[k] = sp.expand((p1 - m1) / 2); EQ[k] = sp.expand((p1 + m1) / 2 - EA[k]); EB3[k] = sp.expand(at(E[k], 0, 1, 0) - EA[k]); EB4[k] = sp.expand(at(E[k], 0, 0, 1) - EA[k])
    ok('S1 k=%d: E_k == EA + EB2 b2 + EB3 b3 + EB4 b4 + EQ b2^2 (evaluation-difference definitions)' % k,
       sp.expand(E[k] - EA[k] - EB2[k] * b2 - EB3[k] * b3 - EB4[k] * b4 - EQ[k] * b2 ** 2) == 0)
ok('S1 zeros: EB2 = 0 (k<=1), EB3 = 0 (k<=2), EB4 = 0 (k<=3), EQ = 0 (k<=3)', all(EB2[k] == 0 for k in (0, 1)) and all(EB3[k] == 0 for k in (0, 1, 2))
   and all(EB4[k] == 0 for k in range(4)) and all(EQ[k] == 0 for k in range(4)))
ok('S1: E_k has no b5, no k5 (k<=4); no b4, no k4 (k<=3)', all(not E[k].has(Bs[5]) and not E[k].has(K[5]) for k in range(5)) and all(not E[k].has(b4) and not E[k].has(K[4]) for k in range(4)))
r = Y * iq; cB = rY * iq + N0 * rH * iq ** 2
for k in (2, 3, 4):
    ok('S2: EB_%d%d == r^%d cB' % (k, k, k), sp.expand({2: EB2, 3: EB3, 4: EB4}[k][k] - r ** k * cB) == 0)
N1 = Dsig(N0); P1 = Dsig(Yp); r1 = Dsig(r); FX1 = Dsig(Fx)
EB32s = r ** 3 * (N0 * (-6 * P1 * rH * iq ** 3 + 4 * K[0] * rY * iq ** 2) + 3 * N1 * rH * iq ** 2 - 3 * rY * P1 * iq ** 2 - 4 * K[0] * rH * iq) + 3 * r ** 2 * r1 * cB + r ** 2 * Y * rH * iq ** 2 * FX1
ok('S2: staged EB32 formula (DESIGN_A5 sec. 2.2) == EB2[3]', sp.expand(EB32s - EB2[3]) == 0)
ok('S2: r1 == 1 - Y P1 iq^2 on iq Yp = 1', sp.expand((r1 - (1 - Y * P1 * iq ** 2)).subs(iq, 1 / Yp)) == 0 or sp.simplify((r1 - (1 - Y * P1 * iq ** 2)).subs(iq, 1 / Yp)) == 0)
EQ4s = sp.factor(EQ[4]); print('EQ(4) factored:', EQ4s, flush=True)
dcB = -(K[0] * rH) * iq - rY * P1 * iq ** 2 + N1 * rH * iq ** 2 + N0 * K[0] * rY * iq ** 2 - 2 * N0 * rH * P1 * iq ** 3
ok('S3: dcB == d/dsigma cB', sp.expand(Dsig(cB) - dcB) == 0)
B22 = r ** 2 * cB - s ** 2; dB22 = 2 * r * r1 * cB + r ** 2 * dcB - 2 * s
ok('S3: dB22 == d/dsigma B22', sp.expand(Dsig(B22) - dB22) == 0)
ok('S3: B22, dB22 involve only (s, Y, iq, rY, rH, u, k0, k1, b0, b1)', (B22.free_symbols | dB22.free_symbols) <= {s, Y, iq, rY, rH, u, K[0], K[1], Bs[0], Bs[1]})
# S4
w2, w3, w4, P2, P3 = sp.symbols('w2 w3 w4 P2 P3')
STIR = {0: {0: 1}, 1: {1: 1}, 2: {1: 1, 2: 1}, 3: {1: 1, 2: 3, 3: 1}, 4: {1: 1, 2: 7, 3: 6, 4: 1}}
Dat = lambda k, bb: sum(c * s ** m * bb[m] for m, c in STIR[k].items())
D2 = s * w2 + s ** 2 * w3; D3 = s * w2 + 3 * s ** 2 * w3 + s ** 3 * w4
for k in range(4):
    Ak = EA[k] - Dat(k, [Bs[0], Bs[1], 0, 0, 0]); Bk2 = EB2[k] - STIR[k].get(2, 0) * s ** 2; Bk3 = EB3[k] - STIR[k].get(3, 0) * s ** 3
    chi = (E[k] - Dat(k, Bs)).subs({b2: w3 + P2, b3: w4 + P3}, simultaneous=True)
    chiAdd0 = Ak + Bk2 * P2 + Bk3 * P3 - (Bk2 / s - 2 * Bk3 / s ** 2) * w2
    rhs = chiAdd0 + (Bk2 / s ** 2 - 3 * Bk3 / s ** 3) * D2 + (Bk3 / s ** 3) * D3
    ok('S4 k=%d: E_k - Dat_k == chiAdd0 + beta_k2 D^2w\' + beta_k3 D^3w\'' % k, sp.simplify(sp.expand(chi - rhs)) == 0)
ok('S4: beta_02 = beta_03 = beta_12 = beta_13 = beta_23 = 0 (B_k2 = 0 for k <= 1, B_k3 = 0 for k <= 2)', all(EB2[k] == 0 for k in (0, 1)) and all(EB3[k] == 0 for k in (0, 1, 2)))
# shell coefficients k = 4: B_4i = EB_4i - S(4,i) s^i
print('term counts: EA', [len(sp.Add.make_args(EA[k])) for k in range(5)], 'EB2', [len(sp.Add.make_args(EB2[k])) for k in range(5)],
      'EB3', [len(sp.Add.make_args(EB3[k])) for k in range(5)], 'EB4', len(sp.Add.make_args(EB4[4])), 'EQ4', len(sp.Add.make_args(EQ[4])), flush=True)
# ---------------------------------------------------------------- S5: certificate construction (n1_chart.py, verbatim, k <= 2)
ss = sp.Symbol('s', positive=True)
dlf = sp.Function('dl')(ss); uf = sp.Function('u')(ss); ef = sp.Function('e')(ss); Ef = sp.Function('E')(ss)
kf = dlf.diff(ss); bf = uf.diff(ss)
ETA = 2 * sp.sin(dlf / 2) ** 2 + bf * sp.sin(dlf) + uf * kf * sp.cos(dlf)
EPS = (ef / ss + ETA) / (1 - ETA)
NUM = (1 - kf * uf + bf ** 2) * sp.sin(dlf) + kf * uf * bf * sp.cos(dlf); DEN = (1 - kf * uf) * sp.cos(dlf) - bf * sp.sin(dlf); PHI = NUM / DEN
DS = sp.symbols('d0:6'); US = sp.symbols('u0 b0 b1 b2 b3 b4'); E0 = sp.Symbol('e0')
def to_syms(ex, KK):
    for i in range(KK, -1, -1): ex = ex.subs(Ef.diff(ss, i) if i else Ef, EPS.diff(ss, i) if i else EPS)
    for n in range(6, 0, -1): ex = ex.subs(ef.diff(ss, n), -ETA.diff(ss, n - 1))
    for n in range(5, -1, -1): ex = ex.subs(uf.diff(ss, n) if n else uf, US[n])
    for n in range(5, -1, -1): ex = ex.subs(dlf.diff(ss, n) if n else dlf, DS[n])
    return ex.subs(ef, E0)
Top = lambda F: (1 + Ef) * ss * F.diff(ss); Dop = lambda F: ss * F.diff(ss)
CHI = {}; Fb = bf; Fp = PHI; Db = bf
for kk in range(3):
    if kk: Fb, Fp, Db = Top(Fb), Top(Fp), Dop(Db)
    CHI[kk] = to_syms(sp.expand(Fb - Db), kk) + to_syms(Fp, kk)
B22c = sp.diff(CHI[2], US[3]); ETA_S = ETA.subs({bf: US[1], uf: US[0], kf: DS[1]}).subs(dlf, DS[0])
BETA22c = B22c / ss ** 2
def dsig(ex):
    return (sp.diff(ex, ss) + sp.diff(ex, E0) * (-ETA_S) + sum(sp.diff(ex, DS[i]) * DS[i + 1] for i in range(5)) + sp.diff(ex, US[0]) * US[1]
            + sp.diff(ex, US[1]) * US[2] + sp.diff(ex, US[2]) * US[3])
DBETA22c = ss * dsig(BETA22c)
t = sp.Symbol('t')
def cert_at(ex, pt):
    """exact value of a certificate expression at a rational point (t = tan(d0/4))"""
    sh = 2 * pt['t'] / (1 + pt['t'] ** 2); ch = (1 - pt['t'] ** 2) / (1 + pt['t'] ** 2)      # sin, cos of d0/2 (t = tan(d0/4))
    s0 = 2 * sh * ch; c0 = ch ** 2 - sh ** 2
    ex = ex.subs({sp.sin(DS[0] / 2): sh, sp.cos(DS[0] / 2): ch, sp.sin(DS[0]): s0, sp.cos(DS[0]): c0})
    assert not ex.has(sp.sin) and not ex.has(sp.cos)
    v = ex.subs({ss: pt['s'], E0: pt['e0'], DS[1]: pt['k0'], DS[2]: pt['k1'], DS[3]: pt['k2'], US[0]: pt['u'], US[1]: pt['b0'], US[2]: pt['b1']})
    v = sp.nsimplify(v); assert v.is_Rational, v
    return v, c0, s0
def lean_at(ex, pt, c0, s0):
    sub = {s: pt['s'], Y: pt['s'] + pt['e0'], rY: c0, rH: s0, u: pt['u'], K[0]: pt['k0'], K[1]: pt['k1'], K[2]: pt['k2'], Bs[0]: pt['b0'], Bs[1]: pt['b1']}
    ypv = Yp.subs(sub); sub[iq] = 1 / ypv
    v = sp.nsimplify(ex.subs(sub)); assert v.is_Rational, v
    return v
random.seed(20261208); R = lambda a, b: sp.Rational(random.randint(a, b), random.randint(7, 97))
npts = 6; good = True
for _ in range(npts):
    pt = dict(t=R(-9, 9) / 50, s=sp.Rational(random.randint(140, 600), 10), e0=R(-9, 9) / 100, k0=R(-9, 9) / 100, k1=R(-9, 9) / 100, k2=R(-9, 9) / 100, u=R(-9, 9) / 10, b0=R(-9, 9) / 50, b1=R(-9, 9) / 50)
    v1, c0, s0 = cert_at(B22c, pt); v2, _, _ = cert_at(DBETA22c, pt)
    l1 = lean_at(B22, pt, c0, s0); l2 = lean_at(dB22 / s - 2 * B22 / s ** 2, pt, c0, s0)
    good = good and (v1 == l1) and (v2 == l2)
ok('S5: certificate B_22 == Lean B22 = r^2 cB - s^2 and certificate D beta22 == dB22/s - 2 B22/s^2, exactly at %d rational points' % npts, good)
out = dict(stage='R_A5 a5_sym', checks=CHK, all_pass=all(CHK.values()), EQ4_factored=str(EQ4s),
           counts=dict(E=[len(sp.Add.make_args(e)) for e in E], EA=[len(sp.Add.make_args(EA[k])) for k in range(5)], EB2=[len(sp.Add.make_args(EB2[k])) for k in range(5)],
                       EB3=[len(sp.Add.make_args(EB3[k])) for k in range(5)], EB4_4=len(sp.Add.make_args(EB4[4])), EQ_4=len(sp.Add.make_args(EQ[4]))),
           args=dict(argv=sys.argv[1:], sympy=sp.__version__, python=sys.version.split()[0], script_sha256=hashlib.sha256(open(os.path.abspath(__file__), 'rb').read()).hexdigest(), seed=20261208))
json.dump(out, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'out', 'a5_sym.json'), 'w'), indent=1, sort_keys=True)
print('a5_sym done, all_pass', out['all_pass'], '(%.0fs)' % (time.time() - T0))
