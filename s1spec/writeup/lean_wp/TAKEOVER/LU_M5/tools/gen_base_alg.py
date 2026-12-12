#!/usr/bin/env python3
"""LU_M5: generate LemmaU/PUBaseAlg.lean -- the pointwise base algebra (Step 1, pointwise part), levels 0..2.

Same route as tools/pre_base.py (PASS), symbolic in the true inputs Fa 0..4, Fb 0..4, G1..G3 (and the atom pExp):
  czSum j e X a z = sum_k T_k                                     (ring; Lean CZ_j_i monomials)
  T_k <= B_k = e X0 (|c| Gam_m) A_{i,r} (|z_a||z_b|)               (mono_bd; top pair: top_bd, a_{2,0} >= amin)
  sum B_k = sum_g e X0 C_g (L_g K_g)                               (ring; one group per (pair, Z-monomial), chain classify)
  e X0 C_g (L_g K_g) <= e X0 (C_g M_g) K_g                          (lows_bd; L = bounded lows, M = their sups)
  sum = e X0 * RHS_j                                               (ring)
RHS_j = -(2 amin) z_n z_n + sum_items cB_j_i * mono_i; items keep the chain's item granularity (levels 0, 1: one Young
step per item later; level 2: merged per column later).  Also writes out/base_items.json (item list with kinds, for the
norm-level generator) and checks the Lean majorant strings against the symbolic expansion at random points.
"""
import json, os, re, sys, random
from fractions import Fraction as Fr
from collections import defaultdict
from math import comb

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.abspath(os.path.join(HERE, *([".."] * 6)))
LEAN = os.path.join(REPO, "lean", "CWFlow", "Hairclip")
M1 = Fr(52, 100); Um = Fr(9, 100); M0z = Fr(4, 25); M1z = Fr(267, 500)
sys.path.insert(0, HERE)
src_pre = open(os.path.join(HERE, "pre_base.py"), encoding="utf-8").read().replace("\nmain()\n", "\n")
NS = {"__file__": os.path.join(HERE, "pre_base.py")}; exec(compile(src_pre, "pre_base", "exec"), NS)
load_cz = NS["load_cz"]

# ------------------------------------------------ polynomials in V (exponent tuples) with Fraction coefficients
V = ["Fa 0", "Fa 1", "Fa 2", "Fa 3", "Fa 4", "Fb 0", "Fb 1", "Fb 2", "Fb 3", "Fb 4", "G1", "G2", "G3", "pExp", "(pExp ^ 2 - pExp)"]
NV = len(V)
def pv(i): e = [0] * NV; e[i] = 1; return {tuple(e): Fr(1)}
def pc(c): return {tuple([0] * NV): Fr(c)} if c != 0 else {}
def padd(*ps):
    d = defaultdict(Fr)
    for q in ps:
        for k, v in q.items(): d[k] += v
    return {k: v for k, v in d.items() if v != 0}
def pmul(a, b):
    d = defaultdict(Fr)
    for k1, v1 in a.items():
        for k2, v2 in b.items(): d[tuple(x + y for x, y in zip(k1, k2))] += v1 * v2
    return {k: v for k, v in d.items() if v != 0}
def psc(c, a): return {k: Fr(c) * v for k, v in a.items()} if c != 0 else {}
def ppow(a, n):
    r = pc(1)
    for _ in range(n): r = pmul(r, a)
    return r
def peval(p, x):
    t = Fr(0)
    for k, v in p.items():
        m = v
        for i, e in enumerate(k): m *= x[i] ** e
        t += m
    return t
def pstr(p):
    if not p: return "0"
    terms = []
    for k in sorted(p):
        v = p[k]; assert v > 0, ("negative coefficient", p)
        fs = ["(%d / %d : ℝ)" % (v.numerator, v.denominator) if v.denominator != 1 else "(%d : ℝ)" % v.numerator]
        for i, e in enumerate(k):
            if e == 1: fs.append(V[i] if " " not in V[i] else "%s" % V[i])
            elif e > 1: fs.append("%s ^ %d" % (V[i], e))
        terms.append(" * ".join(fs))
    return " + ".join(terms)

FA = lambda k: pv(k); FB = lambda k: pv(5 + k); P = pv(13)
# Z-polys: dict zk -> poly
def zadd(*qs):
    d = {}
    for q in qs:
        for k, v in q.items(): d[k] = padd(d.get(k, {}), v)
    return {k: v for k, v in d.items() if v}
def zmul(a, b):
    d = {}
    for k1, v1 in a.items():
        for k2, v2 in b.items():
            k = tuple(sorted(k1 + k2)); d[k] = padd(d.get(k, {}), pmul(v1, v2))
    return {k: v for k, v in d.items() if v}
def zsc(c, a): return {k: pmul(c, v) for k, v in a.items()}
ZC = lambda poly: {(): poly}
ZZ = lambda k: {(k,): pc(1)}

def ajet_sym():
    """symbolic PUAJets majorants (z-polys with polynomial coefficients) and the exact Lean RHS strings"""
    Up = lambda n: pmul(ppow(P, n), pc(Um))                  # pExp^n * Um
    V2 = zadd(ZC(Up(2)), ZZ(2)); V3 = zadd(ZC(Up(3)), ZZ(3))
    W2 = zadd(ZC(psc(2, Up(2))), ZZ(2)); W3 = zadd(ZC(psc(2, Up(3))), ZZ(3)); W4 = zadd(ZC(psc(2, Up(4))), ZZ(4))
    A = {}
    A[(2, 0)] = ZC(FA(0)); A[(2, 1)] = ZC(psc(M1, FA(1)))
    A[(2, 2)] = zadd(ZC(psc(M1**2, FA(2))), zsc(FA(1), V2))
    A[(2, 3)] = zadd(ZC(psc(M1**3, FA(3))), zsc(psc(3 * M1, FA(2)), V2), zsc(FA(1), V3))
    bq = {0: ZC(FB(0)), 1: ZC(psc(M1, FB(1))), 2: zadd(ZC(psc(M1**2, FB(2))), zsc(FB(1), V2)),
          3: zadd(ZC(psc(M1**3, FB(3))), zsc(psc(3 * M1, FB(2)), V2), zsc(FB(1), V3))}
    S0 = ZC(padd(pc(M1), psc(Um, P)))
    A[(1, 0)] = zadd(ZC(FA(0)), zmul(bq[0], S0))
    A[(1, 1)] = zadd(ZC(psc(M1, FA(1))), zmul(bq[1], S0), zmul(bq[0], W2))
    A[(1, 2)] = zadd(A[(2, 2)], zmul(bq[2], S0), zsc(pc(2), zmul(bq[1], W2)), zmul(bq[0], W3))
    A[(1, 3)] = zadd(A[(2, 3)], zmul(bq[3], S0), zsc(pc(3), zmul(bq[2], W2)), zsc(pc(3), zmul(bq[1], W3)), zmul(bq[0], W4))
    def dq(F):
        return {0: ZC(F(1)), 1: ZC(psc(M1, F(2))), 2: zadd(ZC(psc(M1**2, F(3))), zsc(F(2), V2)),
                3: zadd(ZC(psc(M1**3, F(4))), zsc(psc(3 * M1, F(3)), V2), zsc(F(2), V3))}
    da, db = dq(FA), dq(FB)
    pm = pv(14)                                              # the atom (pExp^2 - pExp) > 0
    for r in range(4):
        tot = {}
        for q in range(r + 1):
            ca = pmul(psc(comb(r, q) * Um, pm), ppow(P, r - q))
            cb = psc(comb(r, q) * 2 ** (r - q) * Um ** 2, ppow(P, r - q + 2))
            tot = zadd(tot, zsc(ca, da[q]), zsc(cb, db[q]))
        A[(0, r)] = tot
    m1, um = "(52 / 100 : ℝ)", "(9 / 100 : ℝ)"
    s = {}
    s[(2, 0)] = "Fa 0"
    s[(2, 1)] = f"Fa 1 * {m1}"
    s[(2, 2)] = f"Fa 2 * {m1} ^ 2 + Fa 1 * (pExp ^ 2 * {um} + |z 2|)"
    s[(2, 3)] = f"Fa 3 * {m1} ^ 3 + 3 * Fa 2 * {m1} * (pExp ^ 2 * {um} + |z 2|) + Fa 1 * (pExp ^ 3 * {um} + |z 3|)"
    s[(1, 0)] = f"Fa 0 + Fb 0 * ({m1} + pExp * {um})"
    s[(1, 1)] = f"Fa 1 * {m1} + Fb 1 * {m1} * ({m1} + pExp * {um}) + Fb 0 * (2 * pExp ^ 2 * {um} + |z 2|)"
    s[(1, 2)] = (f"(Fa 2 * {m1} ^ 2 + Fa 1 * (pExp ^ 2 * {um} + |z 2|)) + (Fb 2 * {m1} ^ 2 + Fb 1 * (pExp ^ 2 * {um} + |z 2|)) * ({m1} + pExp * {um})"
                 f" + 2 * (Fb 1 * {m1}) * (2 * pExp ^ 2 * {um} + |z 2|) + Fb 0 * (2 * pExp ^ 3 * {um} + |z 3|)")
    s[(1, 3)] = (f"(Fa 3 * {m1} ^ 3 + 3 * Fa 2 * {m1} * (pExp ^ 2 * {um} + |z 2|) + Fa 1 * (pExp ^ 3 * {um} + |z 3|))"
                 f" + (Fb 3 * {m1} ^ 3 + 3 * Fb 2 * {m1} * (pExp ^ 2 * {um} + |z 2|) + Fb 1 * (pExp ^ 3 * {um} + |z 3|)) * ({m1} + pExp * {um})"
                 f" + 3 * (Fb 2 * {m1} ^ 2 + Fb 1 * (pExp ^ 2 * {um} + |z 2|)) * (2 * pExp ^ 2 * {um} + |z 2|)"
                 f" + 3 * (Fb 1 * {m1}) * (2 * pExp ^ 3 * {um} + |z 3|) + Fb 0 * (2 * pExp ^ 4 * {um} + |z 4|)")
    s[(0, 0)] = f"Fa 1 * ((pExp ^ 2 - pExp) * {um}) + Fb 1 * (pExp ^ 2 * {um} ^ 2)"
    s[(0, 1)] = (f"(Fa 1 * ((pExp ^ 2 - pExp) * pExp * {um}) + Fb 1 * (2 * pExp * pExp ^ 2 * {um} ^ 2))"
                 f" + (Fa 2 * {m1} * ((pExp ^ 2 - pExp) * {um}) + Fb 2 * {m1} * (pExp ^ 2 * {um} ^ 2))")
    s[(0, 2)] = (f"(Fa 1 * ((pExp ^ 2 - pExp) * pExp ^ 2 * {um}) + Fb 1 * ((2 * pExp) ^ 2 * pExp ^ 2 * {um} ^ 2))"
                 f" + 2 * (Fa 2 * {m1} * ((pExp ^ 2 - pExp) * pExp * {um}) + Fb 2 * {m1} * (2 * pExp * pExp ^ 2 * {um} ^ 2))"
                 f" + ((Fa 3 * {m1} ^ 2 + Fa 2 * (pExp ^ 2 * {um} + |z 2|)) * ((pExp ^ 2 - pExp) * {um})"
                 f" + (Fb 3 * {m1} ^ 2 + Fb 2 * (pExp ^ 2 * {um} + |z 2|)) * (pExp ^ 2 * {um} ^ 2))")
    s[(0, 3)] = (f"(Fa 1 * ((pExp ^ 2 - pExp) * pExp ^ 3 * {um}) + Fb 1 * ((2 * pExp) ^ 3 * pExp ^ 2 * {um} ^ 2))"
                 f" + 3 * (Fa 2 * {m1} * ((pExp ^ 2 - pExp) * pExp ^ 2 * {um}) + Fb 2 * {m1} * ((2 * pExp) ^ 2 * pExp ^ 2 * {um} ^ 2))"
                 f" + 3 * ((Fa 3 * {m1} ^ 2 + Fa 2 * (pExp ^ 2 * {um} + |z 2|)) * ((pExp ^ 2 - pExp) * pExp * {um})"
                 f" + (Fb 3 * {m1} ^ 2 + Fb 2 * (pExp ^ 2 * {um} + |z 2|)) * (2 * pExp * pExp ^ 2 * {um} ^ 2))"
                 f" + ((Fa 4 * {m1} ^ 3 + 3 * Fa 3 * {m1} * (pExp ^ 2 * {um} + |z 2|)"
                 f" + Fa 2 * (pExp ^ 3 * {um} + |z 3|)) * ((pExp ^ 2 - pExp) * {um})"
                 f" + (Fb 4 * {m1} ^ 3 + 3 * Fb 3 * {m1} * (pExp ^ 2 * {um} + |z 2|)"
                 f" + Fb 2 * (pExp ^ 3 * {um} + |z 3|)) * (pExp ^ 2 * {um} ^ 2))")
    return A, s

def check_strings(A, s):
    """the Lean strings equal the symbolic expansion (evaluate at random points; |z k| -> random)"""
    random.seed(7)
    for _ in range(3):
        x = [Fr(random.randint(1, 999), random.randint(1, 99)) for _ in range(NV)]
        zz = {k: Fr(random.randint(1, 999), random.randint(1, 99)) for k in range(5)}
        env = {"pExp": x[13], "PQ": x[14], "Fa": lambda k: x[k], "Fb": lambda k: x[5 + k], "Fr": Fr}
        for key, st in s.items():
            py = st.replace("(52 / 100 : ℝ)", "Fr(52,100)").replace("(9 / 100 : ℝ)", "Fr(9,100)").replace("^", "**")
            py = re.sub(r"\|z (\d)\|", lambda m: "Fr(%d,%d)" % (zz[int(m.group(1))].numerator, zz[int(m.group(1))].denominator), py)
            py = py.replace("(pExp ** 2 - pExp)", "PQ"); py = re.sub(r"Fa (\d)", r"Fa(\1)", py); py = re.sub(r"Fb (\d)", r"Fb(\1)", py)
            v1 = eval(py, env)
            v2 = Fr(0)
            for zk, poly in A[key].items():
                m = peval(poly, x)
                for k in zk: m *= zz[k]
                v2 += m
            assert v1 == v2, ("majorant string mismatch", key)

def low_sup(l): return {0: "(4 / 25 : ℝ)", 1: "(267 / 500 : ℝ)"}[l]

def zabs_prod(ks):
    return " * ".join("|z %d|" % k for k in ks) if ks else "1"

def gen():
    cz = load_cz(); A, S = ajet_sym(); check_strings(A, S)
    sup = {0: M0z, 1: M1z}
    out_items = {}; lean = [HEADER]
    lean.append("/-! ### The PUAJets majorants at the base box (`M₁ = 52/100`, `U = 9/100`) -/\n")
    for (i, r) in sorted(S):
        lean.append("/-- `aJ_%d_%d_le` right-hand side. -/\ndef AM_%d_%d (Fa Fb : ℕ → ℝ) (z : ℕ → ℝ) : ℝ :=\n  %s\n" % (i, r, i, r, S[(i, r)]))
    FG = "Fa Fb G1 G2 G3"
    for j in range(3):
        n = j + 2
        mons = defaultdict(Fr)
        for i in range(3):
            for c, m, r, ab in cz[(j, i)]: mons[(m, i, r, ab)] += c
        mons = sorted((kk, v) for kk, v in mons.items() if v != 0)
        used_ir = sorted(set((i, r) for ((m, i, r, ab), _) in mons))
        T, Bs, bnds, defs, Ek = [], [], [], [], []
        parts, partsP, lowsH = [], [], []
        gidx = {}; gparts = defaultdict(list); items = {}
        topB = None
        for kidx, ((m, i, r, (a, b)), c) in enumerate(mons):
            cs = str(c) if c.denominator == 1 else "%d / %d" % (c.numerator, c.denominator)
            T.append("(%s : ℝ) * (X %d * a %d %d * e * (z %d * z %d))" % (cs, m, i, r, a, b))
            if (a, b) == (n, n):
                assert (m, i, r, c) == (0, 2, 0, -2)
                topB = "e * X 0 * (-(2 * (160000 / 167281 : ℝ))) * (z %d * z %d)" % (n, n)
                Bs.append(topB); bnds.append("top_bd (z %d) he hX0 hamin" % n); continue
            Gs = {0: "1", 1: "G1", 2: "G2", 3: "G3"}[m]
            Bk = "e * X 0 * ((%s : ℝ) * %s) * AM_%d_%d Fa Fb z * (|z %d| * |z %d|)" % (abs(c), Gs, i, r, a, b)
            Bs.append(Bk)
            hx = "hXa0" if m == 0 else "hX%d" % m
            bnds.append("mono_bd (c := (%s : ℝ)) (k := %s) (by norm_num) he hX0 %s h%d%d (z %d) (z %d)" % (cs, abs(c), hx, i, r, a, b))
            gm = pc(1) if m == 0 else pv(9 + m)
            plist = []
            for q, zk in enumerate(sorted(A[(i, r)])):
                cp = psc(abs(c), pmul(gm, A[(i, r)][zk]))
                if not cp: continue
                lows = [x for x in (a, b) if x < 2]; Rr = sorted([x for x in (a, b) if x >= 2] + list(zk))
                if zk == (): kind = ("P", a, b); Lk, Kk = [], [a, b]
                elif len(Rr) == 1:
                    lo = sorted(lows, key=lambda l: sup[l]); kind = ("P", lo[1], Rr[0]); Lk, Kk = [lo[0]], [lo[1], Rr[0]]
                elif len(Rr) == 2: kind = ("P", Rr[0], Rr[1]); Lk, Kk = lows, Rr
                elif len(Rr) == 3 and Rr.count(2) >= 2:
                    rr = list(Rr); rr.remove(2); rr.remove(2); kind = ("L4", rr[0]); Lk, Kk = lows, [2, 2, rr[0]]
                elif len(Rr) == 3 and Rr.count(3) >= 2 and 2 in Rr: kind = ("S33",); Lk, Kk = lows, [2, 3, 3]
                else: raise ValueError(("unhandled", j, (a, b), zk))
                Kk = sorted(Kk); Ml = Fr(1)
                for l in Lk: Ml *= sup[l]
                g = ((a, b), zk)
                if g not in gidx: gidx[g] = len(gidx); items[gidx[g]] = dict(kind=list(kind), mono=Kk, coef={})
                gi = gidx[g]; items[gi]["coef"] = padd(items[gi]["coef"], psc(Ml, cp))
                nm = "%d_%d_%d" % (j, kidx, q)
                defs.append("def cp_%s (Fa Fb : ℕ → ℝ) (G1 G2 G3 : ℝ) : ℝ := %s" % (nm, pstr(cp)))
                Mstr = " * ".join(low_sup(l) for l in Lk) if Lk else "1"
                defs.append("def cq_%s (Fa Fb : ℕ → ℝ) (G1 G2 G3 : ℝ) : ℝ := cp_%s Fa Fb G1 G2 G3 * (%s)" % (nm, nm, Mstr))
                pt = "e * X 0 * cp_%s %s * (%s * (%s))" % (nm, FG, zabs_prod(Lk) if Lk else "1", zabs_prod(Kk))
                ptP = "e * X 0 * cq_%s %s * (%s)" % (nm, FG, zabs_prod(Kk))
                plist.append(pt); parts.append(pt); partsP.append(ptP); gparts[gi].append("cq_%s %s" % (nm, FG))
                if Lk: lowsH.append("lows_bd (by unfold cp_%s; nn_tac) (%s) (by positivity)" % (nm, low_hyp(Lk)))
                else: lowsH.append("lows_one (e * X 0) (cp_%s %s) (%s)" % (nm, FG, zabs_prod(Kk)))
            Ek.append((kidx, Bk, plist, (i, r), ["cp_%d_%d_%d" % (j, kidx, q) for q in range(len(A[(i, r)]))]))
        nI = len(items)
        out_items[j] = [items[q] for q in range(nI)]
        lean.append("\n/-! ### Level %d -/\n" % j)
        lean.append("\n".join(defs) + "\n")
        for q in range(nI):
            it = items[q]
            lean.append("/-- level %d item %d: `%s` on `%s` (pair %s). -/\ndef cB_%d_%d (Fa Fb : ℕ → ℝ) (G1 G2 G3 : ℝ) : ℝ :=\n  %s\n" % (
                j, q, it["kind"], it["mono"], [kk for kk, v in gidx.items() if v == q][0], j, q, " + ".join(gparts[q])))
        rhs = "-(2 * (160000 / 167281 : ℝ)) * (z %d * z %d)" % (n, n) + "".join(
            " + cB_%d_%d %s * (%s)" % (j, q, FG, zabs_prod(items[q]["mono"])) for q in range(nI))
        lean.append("/-- The right-hand side of the pointwise base algebra at level %d (per unit `e X₀`). -/\n"
                    "def rhsB_%d (Fa Fb : ℕ → ℝ) (G1 G2 G3 : ℝ) (z : ℕ → ℝ) : ℝ :=\n  %s\n" % (j, j, rhs))
        VA = "{e : ℝ} {X z : ℕ → ℝ} {a : ℕ → ℕ → ℝ} {Fa Fb : ℕ → ℝ} {G1 G2 G3 : ℝ}"
        VN = "{e : ℝ} {X z : ℕ → ℝ} {Fa Fb : ℕ → ℝ} {G1 G2 G3 : ℝ}"
        hyps = "".join("\n    (h%d%d : |a %d %d| ≤ AM_%d_%d Fa Fb z)" % (i, r, i, r, i, r) for (i, r) in used_ir)
        HB = "(he : 0 ≤ e) (hX0 : 0 ≤ X 0) (hX1 : |X 1| ≤ G1 * X 0) (hX2 : |X 2| ≤ G2 * X 0) (hX3 : |X 3| ≤ G3 * X 0)" + hyps + "\n    (hamin : (160000 / 167281 : ℝ) ≤ a 2 0)"
        HL = "(he : 0 ≤ e) (hX0 : 0 ≤ X 0) (hFa : ∀ k, 0 ≤ Fa k) (hFb : ∀ k, 0 ≤ Fb k) (hG1 : 0 ≤ G1) (hG2 : 0 ≤ G2) (hG3 : 0 ≤ G3)\n    (hz0 : |z 0| ≤ 4 / 25) (hz1 : |z 1| ≤ 267 / 500)"
        def chain(xs):
            acc = xs[0]
            for x_ in xs[1:]: acc = "add_le_add (%s) (%s)" % (acc, x_)
            return acc
        thm = []
        thm.append("theorem bT_%d %s :\n    czSum %d e X a z = %s := by\n  simp only [czSum, SA.D1.Div.CZ_%d_0, SA.D1.Div.CZ_%d_1, SA.D1.Div.CZ_%d_2]; ring\n" % (j, "{e : ℝ} {X z : ℕ → ℝ} {a : ℕ → ℕ → ℝ}", j, " + ".join(T), j, j, j))
        thm.append("theorem bB_%d %s\n    %s :\n    %s ≤ %s := by\n  have hXa0 : |X 0| ≤ 1 * X 0 := by rw [abs_of_nonneg hX0, one_mul]\n  exact %s\n" % (
            j, VA, HB, " + ".join(T), " + ".join(Bs), chain(bnds)))
        for (kidx, Bk, plist, ir, cps) in Ek:
            thm.append("theorem bE_%d_%d %s :\n    %s = %s := by\n  simp only [AM_%d_%d, %s]; ring\n" % (
                j, kidx, VN, Bk, " + ".join(plist), ir[0], ir[1], ", ".join(cps[:len(plist)] if False else [c_ for c_ in cps])))
        thm.append("theorem bR_%d %s :\n    %s = %s := by\n  rw [%s]; ring\n" % (
            j, VN, " + ".join(Bs), " + ".join([topB] + parts), ", ".join("bE_%d_%d" % (j, e_[0]) for e_ in Ek)))
        thm.append("theorem bL_%d %s\n    %s :\n    %s ≤ %s :=\n  %s\n" % (
            j, VN, HL, " + ".join([topB] + parts), " + ".join([topB] + partsP), chain(["le_refl _"] + lowsH)))
        thm.append("theorem bF_%d %s :\n    %s = e * X 0 * rhsB_%d %s z := by\n  simp only [rhsB_%d, %s]; ring\n" % (
            j, VN, " + ".join([topB] + partsP), j, FG, j, ", ".join("cB_%d_%d" % (j, q) for q in range(nI))))
        thm.append("/-- **Pointwise base algebra, level %d** (route of `LU_M5/tools/pre_base.py`, PASS). -/" % j)
        thm.append("theorem baseAlg_%d %s\n    %s\n    %s :\n    czSum %d e X a z ≤ e * X 0 * rhsB_%d %s z := by" % (
            j, VA, HB, HL.replace("(he : 0 ≤ e) (hX0 : 0 ≤ X 0) ", ""), j, j, FG))
        thm.append("  rw [bT_%d, ← bF_%d]\n  exact (bB_%d he hX0 hX1 hX2 hX3 %s hamin).trans ((bR_%d).trans_le (bL_%d he hX0 hFa hFb hG1 hG2 hG3 hz0 hz1))" % (
            j, j, j, " ".join("h%d%d" % ir for ir in used_ir), j, j))
        thm.append("")
        thm.append("/-- info: 'CWFlow.Hairclip.Step3.LemmaU.PU.BA.baseAlg_%d' depends on axioms: [propext, Classical.choice, Quot.sound] -/" % j)
        thm.append("#guard_msgs in #print axioms baseAlg_%d\n" % j)
        lean.append("\n".join(thm))
    lean.append("end CWFlow.Hairclip.Step3.LemmaU.PU.BA\n")
    open(os.path.join(LEAN, "LemmaU", "PUBaseAlg.lean"), "w", encoding="utf-8").write("\n".join(lean))
    js = {j: [dict(kind=it["kind"], mono=it["mono"], coef=pstr(it["coef"])) for it in out_items[j]] for j in range(3)}
    json.dump(js, open(os.path.join(HERE, "..", "out", "base_items.json"), "w"), indent=1)
    print({j: len(out_items[j]) for j in range(3)})

def low_hyp(Lk):
    if len(Lk) == 1: return "hz%d" % Lk[0]
    return "mul_le_mul hz%d hz%d (abs_nonneg _) (by norm_num)" % (Lk[0], Lk[1])

def zabs_nonneg(ks):
    return "by positivity"

HEADER = r'''import CWFlow.Hairclip.LemmaU.PUBaseNorm
import CWFlow.Hairclip.LemmaU.PUAJets

/-!
# Lemma U, unit M5 (3/n): the pointwise base algebra, levels 0–2 (`PUBaseAlg`)

GENERATED by `s1spec/writeup/lean_wp/TAKEOVER/LU_M5/tools/gen_base_alg.py`; do not edit by hand. Records `TAKEOVER/LU_M5/`.

For the base weight jets `X` (`|X_m| ≤ Γ_m X₀`), `e ≥ 0`, the PUAJets majorants of the coefficient jets `a i r` at the
base box (`M₁ = 52/100`, `U = 9/100`, symbolic sups `Fa k`, `Fb k` and `Γ_m = G1..G3`, so that the true sups can be
used, `LU_M5/LOG.md` pre-check), `a 2 0 ≥ a_min = (1 + (3/20)²)⁻²` and the lows `|z₀| ≤ 4/25`, `|z₁| ≤ 267/500`:

  `czSum j e X a z ≤ e X₀ (−2a_min z_n² + Σ_i cB_j_i · mono_i)`,  `n = j + 2`,

one item per (pair, `Z`-monomial) exactly as the chain's `g_ghat.classify` (pairs `|z_x||z_y|`, `L⁴` items
`|z₂||z₂||z_r|`, the `{2,3,3}` item `|z₂||z₃||z₃|`). The item list with kinds is `LU_M5/out/base_items.json`.
-/

open Set Real

set_option linter.unusedVariables false

noncomputable section

namespace CWFlow.Hairclip.Step3.LemmaU.PU.BA

open CWFlow.Hairclip.Step3.LemmaU.PU

/-- Nonnegativity of the generated coefficient polynomials (sums of products of nonnegative atoms). -/
syntax "nn_tac" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| nn_tac) => `(tactic| first
      | assumption
      | exact hFa _ | exact hFb _ | exact pExp_pos.le | exact pExp_sq_sub_pos.le
      | (norm_num; done)
      | (apply add_nonneg <;> nn_tac)
      | (apply mul_nonneg <;> nn_tac)
      | (apply pow_nonneg; nn_tac))

theorem mono_bd {c k e X0 Xm Γ a A : ℝ} (hk : |c| = k) (he : 0 ≤ e) (hX0 : 0 ≤ X0) (hXm : |Xm| ≤ Γ * X0)
    (ha : |a| ≤ A) (za zb : ℝ) :
    c * (Xm * a * e * (za * zb)) ≤ e * X0 * (k * Γ) * A * (|za| * |zb|) := by
  have h1 : c * (Xm * a * e * (za * zb)) ≤ |c| * |Xm| * |a| * e * (|za| * |zb|) := by
    have := le_abs_self (c * (Xm * a * e * (za * zb)))
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg he] at this
    linarith
  have hz : 0 ≤ |za| * |zb| := by positivity
  have h2 : |Xm| * |a| ≤ (Γ * X0) * A :=
    mul_le_mul hXm ha (abs_nonneg _) ((abs_nonneg _).trans hXm)
  rw [← hk]
  calc c * (Xm * a * e * (za * zb)) ≤ |c| * |Xm| * |a| * e * (|za| * |zb|) := h1
    _ = |c| * (|Xm| * |a|) * (e * (|za| * |zb|)) := by ring
    _ ≤ |c| * ((Γ * X0) * A) * (e * (|za| * |zb|)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (abs_nonneg _)) (mul_nonneg he hz)
    _ = e * X0 * (|c| * Γ) * A * (|za| * |zb|) := by ring

theorem top_bd (zn : ℝ) {e X0 a : ℝ} (he : 0 ≤ e) (hX0 : 0 ≤ X0) (ha : (160000 / 167281 : ℝ) ≤ a) :
    (-2 : ℝ) * (X0 * a * e * (zn * zn)) ≤ e * X0 * (-(2 * (160000 / 167281 : ℝ))) * (zn * zn) := by
  have h : 0 ≤ X0 * e * (zn * zn) := mul_nonneg (mul_nonneg hX0 he) (mul_self_nonneg zn)
  nlinarith [mul_le_mul_of_nonneg_left ha h]

theorem lows_bd {E C L M K : ℝ} (hEC : 0 ≤ E * C) (hLM : L ≤ M) (hK : 0 ≤ K) :
    E * C * (L * K) ≤ E * (C * M) * K := by
  have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hLM hK) hEC
  calc E * C * (L * K) ≤ E * C * (M * K) := this
    _ = E * (C * M) * K := by ring

theorem lows_one (E C K : ℝ) : E * C * (1 * K) ≤ E * (C * 1) * K := le_of_eq (by ring)
'''

if __name__ == "__main__":
    gen()
