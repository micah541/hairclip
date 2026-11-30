"""D3 pre-check + generator (sympy exact, Fractions). Post-IBP outer integrand G of eps*om*cutQ2 (PW2Q) on [ln350, ln700],
flux F, formal identity K*cutQ2 = G + F'; classification of G with the Lean jet bounds (PW0/PW1/PW2Coef forms at the O box)
into the outer classes; merged true coefficients vs the NumD1L2Comps (L2c) literals; T7 kappa' comps; kappa_2 assembly with
the L2c fields and the addendum parameters vs SAlit kap2k; reserve.  Usage: python3 -B d3_gen.py"""
import re, json, sys, itertools
from fractions import Fraction as Fr
import sympy as sp
H = '/mnt/c/Users/micahw/agents/lean/CWFlow/CWFlow/Hairclip/SAD1/'
OUT = '/home/claude/s1spec/writeup/lean_wp/D1_L2/out/'
K = sp.Symbol('K')
Bs = {(m, q): sp.Symbol('B%d%d' % (m, q)) for m in (1, 2, 3) for q in range(4)}
a = {(i, r): sp.Symbol('a%d_%d' % (i, r)) for i in range(3) for r in range(5)}
z = [sp.Symbol('z%d' % k) for k in range(6)]
# ---- parse cutQ2
src = open(H + 'PW2Q.lean').read()
body = re.search(r'def cutQ2 \(.*?\) : ℝ :=\n(.*?)\n\n', src, re.S).group(1)
loc = {'r1': Bs[1, 0], 'r2': Bs[2, 0], 'r3': Bs[3, 0]}
for (i, r), v in a.items(): loc['a%d_%d' % (i, r)] = v
for k in range(5): loc['z%d' % k] = z[k]
cut = sp.expand(sp.sympify(body.replace('^', '**'), locals=loc))
def D(e):
    """formal s-derivative"""
    e = sp.expand(e); out = 0
    for sym in e.free_symbols:
        n = sym.name; d = sp.diff(e, sym)
        if sym == K: out += d*(-5*K)
        elif n[0] == 'B': m, q = int(n[1]), int(n[2]); out += d*(Bs[m, q + 1] + Bs[m, q])
        elif n[0] == 'a': i, r = int(n[1]), int(n[3]); out += d*a[i, r + 1]
        elif n[0] == 'z': k = int(n[1]); out += d*z[k + 1]
    return sp.expand(out)
def coef(e, za, zb):
    p = sp.Poly(e, *z[:5]); mono = [0]*5; mono[za] += 1; mono[zb] += 1
    return p.coeff_monomial(tuple(mono))
P = {(x, y): coef(cut, x, y) for x in range(5) for y in range(x, 5)}
nz = {k: v for k, v in P.items() if v != 0}; print('cutQ2 pairs:', sorted(nz))
c03, c13, c23, c33 = [K*P[k] for k in ((0, 3), (1, 3), (2, 3), (3, 3))]
G = (K*(P[0, 2]*z[0]*z[2] + P[1, 2]*z[1]*z[2] + P[2, 2]*z[2]**2) - D(c03)*z[0]*z[2] - c03*z[1]*z[2] - D(c13)*z[1]*z[2]
     - c13*z[2]**2 - sp.Rational(1, 2)*D(c23)*z[2]**2 - c33*z[2]*z[4] + sp.Rational(1, 2)*D(D(c33))*z[2]**2)
F = c03*z[0]*z[2] + c13*z[1]*z[2] + sp.Rational(1, 2)*c23*z[2]**2 + c33*z[2]*z[3] - sp.Rational(1, 2)*D(c33)*z[2]**2
res = sp.expand(K*cut - G - D(F)); assert res == 0, res
G = sp.expand(G); print('identity K cutQ2 = G + F\' : OK;', len(G.args), 'monomials in G')
# ---- jet bounds (Lean forms) at the O box: a=FaO, b=FbO, a4,b4 = Fa4O,Fb4O, M1=1, Um=81/500
num = lambda s: Fr(s)
def lean_list(name):
    t = open(H + 'PW0Num.lean').read().split('def %s : ℕ → ℝ' % name)[1]
    return [Fr(x) for x in re.findall(r'\|\s*\d\s*=>\s*([0-9.e+\-]+)', t)[:4]]
A_ = lean_list('FaO'); B_ = lean_list('FbO')
a4 = Fr('7.200200021267e1'); b4 = Fr('2.7069260835648e2')
p = Fr(5123, 5000); M1 = Fr(1); Um = Fr(81, 500); Z0 = Fr(331, 500); Z1 = Fr(583, 500)
aa = lambda k: A_[k]; bb = lambda k: B_[k]
c1 = p*p - p
J = {}  # (i,R) -> {X: value}, X tuple of jet indices
J[0, 0] = {(): aa(1)*c1*Um + bb(1)*p**2*Um**2}
J[0, 1] = {(): aa(1)*c1*p*Um + bb(1)*(2*p)*p**2*Um**2 + aa(2)*M1*c1*Um + bb(2)*M1*p**2*Um**2}
J[0, 2] = {(): aa(1)*c1*p**2*Um + bb(1)*(2*p)**2*p**2*Um**2 + 2*(aa(2)*M1*c1*p*Um + bb(2)*M1*(2*p)*p**2*Um**2)
               + (aa(3)*M1**2 + aa(2)*p**2*Um)*c1*Um + (bb(3)*M1**2 + bb(2)*p**2*Um)*p**2*Um**2,
           (2,): aa(2)*c1*Um + bb(2)*p**2*Um**2}
J[0, 3] = {(): c1*Um*(a4*M1**3 + 3*aa(3)*M1*(p**2*Um) + aa(2)*(p**3*Um)) + 3*(c1*(p*Um)*(aa(3)*M1**2 + aa(2)*(p**2*Um)))
               + 3*(c1*(p**2*Um)*(aa(2)*M1)) + c1*(p**3*Um)*aa(1) + p**2*Um**2*(b4*M1**3 + 3*bb(3)*M1*(p**2*Um) + bb(2)*(p**3*Um))
               + 3*(2*p*(p**2*Um**2)*(bb(3)*M1**2 + bb(2)*(p**2*Um))) + 3*((2*p)**2*(p**2*Um**2)*(bb(2)*M1)) + (2*p)**3*(p**2*Um**2)*bb(1),
           (2,): c1*Um*(3*aa(3)*M1) + 3*(c1*(p*Um)*aa(2)) + p**2*Um**2*(3*bb(3)*M1) + 3*(2*p*(p**2*Um**2)*bb(2)),
           (3,): c1*Um*aa(2) + p**2*Um**2*bb(2)}
J[1, 0] = {(): aa(0) + bb(0)*(M1 + p*Um)}
J[1, 1] = {(): aa(1)*M1 + bb(0)*(2*p**2*Um) + bb(1)*M1*(M1 + p*Um), (2,): bb(0)}
J[1, 2] = {(): aa(1)*p**2*Um + aa(2)*M1**2 + 2*bb(0)*p**3*Um + 5*p**2*Um*M1*bb(1) + p**3*Um**2*bb(1) + bb(2)*M1**2*(M1 + p*Um),
           (2,): aa(1) + bb(1)*(3*M1 + p*Um), (3,): bb(0)}
J[1, 3] = {(): M1**4*bb(3) + M1**3*Um*bb(3)*p + M1**3*aa(3) + 9*M1**2*Um*bb(2)*p**2 + 3*M1*Um**2*bb(2)*p**3 + 3*M1*Um*aa(2)*p**2
               + 7*M1*Um*bb(1)*p**3 + 7*Um**2*bb(1)*p**4 + Um*aa(1)*p**3 + 2*Um*bb(0)*p**4,
           (2,): 6*M1**2*bb(2) + 3*M1*Um*bb(2)*p + 3*M1*aa(2) + 9*Um*bb(1)*p**2, (3,): 4*M1*bb(1) + Um*bb(1)*p + aa(1),
           (4,): bb(0), (2, 2): 3*bb(1)}
J[2, 0] = {(): aa(0)}
J[2, 1] = {(): aa(1)*M1}
J[2, 2] = {(): aa(2)*M1**2 + aa(1)*p**2*Um, (2,): aa(1)}
J[2, 3] = {(): M1**3*aa(3) + 3*M1*Um*aa(2)*p**2 + Um*aa(1)*p**3, (2,): 3*M1*aa(2), (3,): aa(1)}
TOP = {(1, 2): ('b0', bb(0), bb(1)), (2, 3): ('a1', aa(1), aa(2))}   # exact top jet f(V0) z3, |f| <= f0, |f'| <= f1
SUP = {0: Z0, 1: Z1}
def fold(I):
    I = sorted(I); fac = Fr(1)
    while len(I) > 2 and I[0] < 2: fac *= SUP[I[0]]; I = I[1:]
    return tuple(I), fac
cls = {}; kap = {'a1': {}, 'b0': {}}; mons = []
for t in G.args:
    c, rest = t.as_coeff_Mul(); fs = rest.as_powers_dict()
    assert fs.pop(K) == 1
    bk = [s for s in fs if s.name[0] == 'B']; ak = [s for s in fs if s.name[0] == 'a']; assert len(bk) == 1 and len(ak) == 1 and fs[bk[0]] == 1 and fs[ak[0]] == 1
    m, q = int(bk[0].name[1]), int(bk[0].name[2]); i, R = int(ak[0].name[1]), int(ak[0].name[3])
    zs = []
    for s, e in fs.items():
        if s.name[0] == 'z': zs += [int(s.name[1])]*int(e)
    assert len(zs) == 2
    cF = Fr(int(c.p), int(c.q)); mons.append(dict(c=str(cF), mq=(m, q), iR=(i, R), z=zs))
    for X, v in J[i, R].items():
        if (i, R) in TOP and X == (3,) and sorted(zs) == [2, 2]:
            kap[TOP[i, R][0]][(m, q)] = kap[TOP[i, R][0]].get((m, q), Fr(0)) + cF
            continue
        I, fac = fold(zs + list(X))
        cls.setdefault(I, {}); cls[I][(m, q)] = cls[I].get((m, q), Fr(0)) + abs(cF)*v*fac
print('classes:', sorted(cls)); print('kappa (signed coef per B):', {k: {kk: str(vv) for kk, vv in v.items()} for k, v in kap.items()})
# ---- literals
csrc = open(H + 'NumD1L2Comps.lean').read()
lit = {}
for mm in re.finditer(r'def c_F4_outer_2_(\w+) : Comps := \[(.*)\]', csrc):
    lit[mm.group(1)] = {(int(x), int(y)): Fr(c) for x, y, c in re.findall(r'\((\d+), (\d+), ([0-9.e+\-]+)\)', mm.group(2))}
NAME = {(0, 2): 'cls02_sup_w', (1, 2): 'cls12_sup_w', (2, 2): 'cls22_sup_w', (2, 2, 2): 'cls222_K', (2, 3): 'cls23_K', (2, 4): 'cls24_sup_w2_over_Theta'}
ok = True; rooms = {}
for I, d in sorted(cls.items()):
    L = lit[NAME[I]]
    for k, v in d.items():
        if v == 0: continue
        good = k in L and v <= L[k]; ok &= good
        rooms['%s%s' % (NAME[I], k)] = float((L[k] - v)/L[k]) if k in L else None
        if not good: print('FAIL', I, k, float(v), float(L.get(k, -1)))
for ft, nm in (('a1', 'cls223a1_Kprime'), ('b0', 'cls223b0_Kprime')):
    f0 = [v for v in TOP.values() if v[0] == ft][0][1]; f1 = [v for v in TOP.values() if v[0] == ft][0][2]
    need = {}
    for (m, q), c in kap[ft].items():
        need[(m, q + 1)] = need.get((m, q + 1), Fr(0)) + abs(c)*f0
        need[(m, q)] = need.get((m, q), Fr(0)) + abs(c)*f0*4 + abs(c)*f1*M1
    L = lit[nm]
    for k, v in need.items():
        good = k in L and v <= L[k]; ok &= good; rooms['%s%s' % (nm, k)] = float((L[k] - v)/L[k]) if k in L else None
        if not good: print('FAIL', nm, k, float(v), float(L.get(k, -1)))
print('class coefficient check:', 'ALL OK' if ok else 'FAIL'); print('min room', min(v for v in rooms.values() if v is not None))
# ---- kappa_2 assembly (Lean literals; T5comb field)
Lf = dict(s02=Fr('1.901320125787e-9'), s12=Fr('1.689498346065e-8'), s22=Fr('1.4553567035549e-7'), K222=Fr('1.1366649077025e5'),
          Ka=Fr('1.9482089850067e4'), Kb=Fr('2.6787873559825e4'), K23=Fr('2.2730345983907e4'), s24=Fr('7.6534129247832e-8'),
          e1=Fr('7.6911692129824e-12'), e2=Fr('5.3311122344754e-12'), T5=Fr('1.5598212566782e-10'))
mu02, mu12, d24, mu, dT5 = Fr(131, 20), Fr(463, 100), Fr(423, 10000), Fr(131, 1000), Fr(93, 10**7)
aO = Fr(16, 25)
chainA = Lf['K23'] + 2*Z1*(Lf['K222'] + Lf['Ka']/3 + Lf['Kb']/3)
k0 = Lf['s02']*mu02/2; k1 = Lf['s12']*mu12/2
k2 = (Lf['s02']/(2*mu02) + Lf['s12']/(2*mu12) + Lf['s22'] + Z1*Lf['e1']*(Lf['K222'] + Lf['Ka']/3 + Lf['Kb']/3)
      + Lf['s24']/(4*d24*aO) + chainA*(mu/2*Lf['T5'] + Lf['e2']/(2*mu)))
dl = d24 + chainA*mu*dT5/2
print('chainA', float(chainA), 'k0 k1 k2', float(k0), float(k1), float(k2), 'dl', float(dl))
json.dump(dict(classes={str(I): {str(k): str(v) for k, v in d.items()} for I, d in cls.items()},
               kappa={ft: {str(k): str(v) for k, v in d.items()} for ft, d in kap.items()}, rooms=rooms, ok=ok,
               k0=str(k0), k1=str(k1), k2=str(k2), dl=str(dl), chainA=str(chainA),
               k_float=[float(k0), float(k1), float(k2)], dl_float=float(dl), monomials=mons,
               G=str(G), F=str(sp.expand(F))), open(OUT + 'd3_gen.json', 'w'), indent=1)
