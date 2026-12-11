"""LU_GATE: independent port of the Lemma U base-term pipeline (Ghat, Y_next, inner foot weights, outer foot Y adds, design data).

Written from the formulas of lemmaU_v44.tex Step 1 (LU:288-318) and the documented conventions of u1_ghat.py / ghat_arb.py /
ghat_design_arb.py / ramp_U.py (read, not imported).  All arithmetic in fmpq (exact) and arb (outward).  The divergence-form tables are
the pinned tables_exact.pkl (|coef| per monomial (m, i, r); m = order of the derivative on the weight without eps).

A-coefficients (Faa di Bruno; LU Step 1):  a(f) = (1+f^2)^-2,  b(f) = -3 f (1+f^2)^-3, F_k = sup_{|f|<=M0} |a^(k)|, |b^(k)| (exact rational
functions, arb cover);  jets V_1 = m1 (= M1), V_j = p^j U + Z_j (j >= 2, Z_j = |z_j| kept symbolic);
  A(2,r) = d^r a = sum_k F^a_k B_{r,k}(V);  A(1,r) = A(2,r) + sum_q C(r,q) [d^q b] (V_{r-q+1} + p^{r-q+1} U);
  A(0,r) = sum_q C(r,q) ( [d^q a'] (p^2-p) p^{r-q} U + [d^q b'] (2p)^{r-q} p^2 U^2 ).
Each piece is expanded exactly; the bound of a Z-monomial is sum |coef| x (product of sups), as in the chain (no cancellation across the
separately collected pieces)."""
import os, math, pickle
from flint import arb, fmpq, ctx
from common import Q, A, padd, pscale, pmul, pdiff, pcentred, peval, upf, lof, ub, bell_partial, use, CH

TABLES = CH + '/t2_A/base_ibp/rigor/tables_exact.pkl'
PQ = Q(10246, 10000)
NCELL = 1000

def load_tables():
    use(TABLES)
    import sympy  # only to unpickle; entries converted to fmpq immediately
    T0 = pickle.load(open(TABLES, 'rb')); T = {}
    for j, tab in T0.items():
        T[j] = {}
        for ab, mons in tab.items():
            T[j][tuple(int(x) for x in ab)] = {tuple(int(x) for x in k): Q(str(v)) for k, v in mons.items()}
            for k, v in T[j][tuple(int(x) for x in ab)].items(): assert v >= 0 and k[0] <= 3
    return T

# ------------------------------------------------------------------ sups of |a^(k)|, |b^(k)| on [-M0, M0]
def ratfun_derivs(N0, m0, kmax):
    """d^k/dp [N(p)/(1+p^2)^m] = N_k/(1+p^2)^(m+k), N as {(e,): fmpq}"""
    out = []; N = N0; m = m0
    for k in range(kmax + 1):
        out.append((N, m))
        # (N'(1+p^2) - 2 m p N) / (1+p^2)^(m+1)
        N = padd(pmul(pdiff(N, 0), {(0,): Q(1), (2,): Q(1)}), pscale(pmul({(1,): Q(1)}, N), -2 * m)); m = m + 1
    return out

_SUP = {}
def sup_ab(kind, k, M0q, ncell=NCELL):
    key = (kind, k, M0q, ncell)
    if key in _SUP: return _SUP[key]
    if kind == 'a': D = ratfun_derivs({(0,): Q(1)}, 2, 9)
    else: D = ratfun_derivs({(1,): Q(-3)}, 3, 9)
    N, m = D[k]; M0 = A(M0q); best = arb(0)
    for i in range(ncell):
        lo = -M0q + 2 * M0q * Q(i, ncell); hi = -M0q + 2 * M0q * Q(i + 1, ncell)
        x = A(lo).union(A(hi))
        v = abs(pcentred(N, [x]) / ((1 + x * x) ** m)).upper()
        if v > best: best = v
    _SUP[key] = best; return best

# ------------------------------------------------------------------ symbolic At (exact polynomials)
RMAX = 6
NF = RMAX + 3
# variable layout: fa0..fa8 | fb0..fb8 | m1 | Z0..Z9
IFA, IFB, IM1, IZ = 0, NF, 2 * NF, 2 * NF + 1
NV = 2 * NF + 1 + 10
def var(i, c=Q(1)):
    e = [0] * NV; e[i] = 1; return {tuple(e): c}
def const(c):
    return {tuple([0] * NV): Q(c) if not isinstance(c, fmpq) else c} if c != 0 else {}
def ppow(p, k):
    r = const(1)
    for _ in range(k): r = pmul(r, p)
    return r

_BELL = {}
def bell(n, k):
    if (n, k) not in _BELL: _BELL[(n, k)] = bell_partial(n, k)
    return _BELL[(n, k)]

def build_At(Uq):
    Uq = Q(Uq)
    def V(j): return var(IM1) if j == 1 else padd(const(PQ**j * Uq), var(IZ + j))
    def faa(Fbase, r, shift=0):
        if r == 0: return var(Fbase + shift)
        tot = {}
        for k in range(1, r + 1):
            B = bell(r, k); poly = {}
            for e, c in B.items():
                t = const(c)
                for i, ex in enumerate(e):
                    if ex: t = pmul(t, ppow(V(i + 1), ex))
                poly = padd(poly, t)
            tot = padd(tot, pmul(var(Fbase + k + shift), poly))
        return tot
    At = {}
    for r in range(RMAX + 1):
        At[(2, r)] = [faa(IFA, r)]
        t1 = [pscale(pmul(faa(IFB, q), padd(V(r - q + 1), const(PQ**(r - q + 1) * Uq))), math.comb(r, q)) for q in range(r + 1)]
        At[(1, r)] = At[(2, r)] + t1
        lst = []
        for q in range(r + 1):
            lst.append(pscale(faa(IFA, q, 1), math.comb(r, q) * (PQ**2 - PQ) * PQ**(r - q) * Uq))
            lst.append(pscale(faa(IFB, q, 1), math.comb(r, q) * (2 * PQ)**(r - q) * PQ**2 * Uq**2))
        At[(0, r)] = lst
    return At

def eval_At(Asym, M0q, M1q):
    vals = {IM1: A(M1q)}
    for k in range(NF): vals[IFA + k] = sup_ab('a', k, M0q); vals[IFB + k] = sup_ab('b', k, M0q)
    out = {}
    for key, lst in Asym.items():
        o = {}
        for poly in lst:
            for e, c in poly.items():
                zk = []
                v = A(abs(c))
                for i, ex in enumerate(e):
                    if not ex: continue
                    if i >= IZ: zk += [i - IZ] * ex
                    else: v = v * vals[i] ** ex
                zk = tuple(sorted(zk)); o[zk] = o.get(zk, arb(0)) + v
        out[key] = o
    return out

# ------------------------------------------------------------------ Step 1 reductions
def YC_base(tab, j, Ab, Gam):
    n = j + 2; YC = {k: arb(0) for k in range(n + 1)}
    for (a, b), mons in tab.items():
        if (a, b) == (n, n): continue
        gC = arb(0)
        for (m, i, r), co in mons.items(): gC += A(co) * Gam[m] * Ab[(i, r)]
        if a == b: YC[a] += gC
        else: YC[a] += gC / 2; YC[b] += gC / 2
    return YC

def classify(T, j, M0zq, M1zq, At, Gam):
    n = j + 2; sup = {0: A(M0zq), 1: A(M1zq)}; supq = {0: Q(M0zq), 1: Q(M1zq)}; items = []
    for (a, b), mons in T[j].items():
        if (a, b) == (n, n): continue
        W = {}
        for (m, i, r), co in mons.items():
            for zk, v in At[(i, r)].items():
                if zk: W[zk] = W.get(zk, arb(0)) + A(co) * Gam[m] * v
        for X in sorted(W):
            w = W[X]
            lows = [x for x in (a, b) if x < 2]; R = sorted([x for x in (a, b) if x >= 2] + list(X)); Ml = arb(1)
            for l in lows: Ml = Ml * sup[l]
            if len(R) == 1:
                assert len(lows) == 2, ('linear term', (a, b), X)
                lo = sorted(lows, key=lambda l: supq[l]); items.append(('P', lo[1], R[0], w * sup[lo[0]]))
            elif len(R) == 2: items.append(('P', R[0], R[1], w * Ml))
            elif len(R) == 3 and R.count(2) >= 2:
                r_ = list(R); r_.remove(2); r_.remove(2); items.append(('L4', r_[0], w * Ml))
            elif len(R) == 3 and R.count(3) >= 2 and 2 in R: items.append(('S33', w * Ml))
            else: raise ValueError(('unhandled', (a, b), X, R))
    return items

def young_adds(T, j, M0q, M0zq, M1zq, At, Gam, kap, dfrac):
    n = j + 2; amin = (1 + A(M0q) ** 2) ** -2; M1 = A(M1zq)
    add = {k: arb(0) for k in range(n + 1)}; st = dict(dis=arb(0), ndp=0)
    def put(x, y, wt):
        if x > y: x, y = y, x
        assert y <= n, ('index beyond dissipation', x, y)
        if x == n and y == n: st['dis'] += wt
        elif y == n: add[x] += wt * wt / (4 * A(dfrac) * amin); st['ndp'] += 1
        elif x == y: add[x] += wt
        else: add[x] += wt / 2; add[y] += wt / 2
    items = classify(T, j, M0zq, M1zq, At, Gam)
    for it in items:
        if it[0] == 'P': put(it[1], it[2], it[3])
        elif it[0] == 'L4': put(3, it[1], 3 * M1 * it[2]); put(2, it[1], kap * M1 * it[2])
        else:
            assert n >= 4; w = it[1]
            put(3, 3, A(Q(3, 2)) * kap * M1 * w); put(3, 4, A(Q(3, 2)) * M1 * w); put(2, 3, kap * kap / 2 * M1 * w); put(2, 4, kap / 2 * M1 * w)
    return add, st['dis'], st['ndp'], items

def budget(dis, ndp, dfrac, extra):
    """exact: dissipation share used <= 1/2 (only the dis == 0 case occurs; asserted)"""
    assert dis == 0, 'nonzero (n,n) dissipation item: not expected'
    fr = ndp * Q(dfrac) + Q(extra)
    return fr <= Q(1, 2), Q(1, 2) - fr

def ghat(YC, j, M0q, kap2):
    amin = (1 + A(M0q) ** 2) ** -2; Bc = A(Q(3, 2)) * amin; G = {k: YC[k] for k in range(j + 1)}
    G[j] = G[j] + YC[j + 1] * (YC[j + 1] / (4 * Bc) + kap2 / 2); return G

ETAP = lambda: A(Q(15, 8)) / arb(2).log()                  # sup |eta'| (quintic smoothstep in t = ln(y/28)/ln2)
CHIP = lambda: A(Q(15, 8)) / (arb(3) / 2).log()            # sup |chi'|  (t = ln(r/253)/ln1.5)

def run_levels(T, M0q, M1q, Uq, M0zq, M1zq, Gam, kap, kap2, dfrac=Q(2, 25), yadd=None, foot=True):
    """u1 'run' convention: honest Ab (Z-free part of At incl. profile jets), inner foot adds, optional external Y adds"""
    At = eval_At(build_At(Uq), M0q, M1q); Ab = {k: d.get((), arb(0)) for k, d in At.items()}
    etap = ETAP(); DEL = A(Q(1, 10)); M1z = A(M1zq); out = []
    for j in (0, 1, 2):
        YCb = YC_base(T[j], j, Ab, Gam)
        add, dis, ndp, items = young_adds(T, j, M0q, M0zq, M1zq, At, Gam, kap, dfrac)
        fadd = {k: arb(0) for k in add}; extra = Q(0)
        w33 = sum((it[1] for it in items if it[0] == 'S33'), arb(0)); has33 = any(it[0] == 'S33' for it in items)
        if foot:
            if has33:
                c1 = w33 * M1z * etap; fadd[3] += c1 * kap * DEL; extra = Q(1, 10)
            for it in items:
                if it[0] != 'L4': continue
                if it[1] == 3: fadd[3] += it[2] * M1z * etap * DEL
                elif it[1] == 2: fadd[2] += it[2] * M1z * etap
                else: raise ValueError(('foot r', it))
        ok, slack = budget(dis, ndp, dfrac, extra)
        YC = {k: YCb[k] + add.get(k, arb(0)) + fadd.get(k, arb(0)) + ((yadd or {}).get(j, {}).get(k, arb(0))) for k in YCb}
        out.append(dict(G=ghat(YC, j, M0q, kap2), YC=YC, ok=ok, slack=slack, w33=w33, items=items, has33=has33, At=At))
    return out

def outer_foot(levels, M0q, M1q, kap, delo=Q(1, 1000)):
    """ramp_U.py outer L4/S33 foot: Young with delta_o into the global Y (z_3 / global parts), data weight footw_out, W33"""
    CH_ = CHIP(); M1 = A(M1q); amin = (1 + A(M0q) ** 2) ** -2; res = {}
    for j, L in enumerate(levels):
        fw = arb(0); yadd = {2: arb(0), 3: arb(0)}
        if L['has33']:
            c1 = L['w33'] * M1 * CH_; yadd[3] += c1 * kap * A(delo); fw += c1 * kap / A(delo); fw += c1 * c1 / (4 * A(Q(1, 10)) * amin)
        for it in L['items']:
            if it[0] != 'L4': continue
            assert it[1] in (2, 3); yadd[it[1]] += it[2] * M1 * CH_ * A(delo); fw += it[2] * M1 * CH_ / A(delo)
        res[j] = dict(footw_out=fw, yadd=yadd, W33=L['w33'])
    return res

def inner_footw(levels, M0q, M1zq, kap):
    """u2_K.py FOOT block: inner L4/S33 foot data weight footw_j (multiplies J_F) with the reserve dd = a_min/10 for the z_4 part"""
    etap = ETAP(); DEL = A(Q(1, 10)); M1z = A(M1zq); amin = (1 + A(M0q) ** 2) ** -2; res = {}
    for j, L in enumerate(levels):
        fw = arb(0)
        if L['has33']:
            c1 = L['w33'] * M1z * etap; fw += c1 * kap / DEL + c1 * c1 / (4 * A(Q(1, 10)) * amin)
        for it in L['items']:
            if it[0] != 'L4': continue
            if it[1] == 3: fw += it[2] * M1z * etap / DEL
            elif it[1] == 2: fw += it[2] * M1z * etap
            else: raise ValueError(('foot r', it))
        res[j] = fw
    return res
