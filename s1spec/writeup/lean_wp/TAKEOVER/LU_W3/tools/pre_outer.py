#!/usr/bin/env python3
"""LU_W3 exact Lean-shaped pre-check for OuterCoefPt (PUOuterDefs.lean:120).

Route checked (exactly what the Lean proof will do):
  1. czSum j = sum of the Lean CZ_j_i monomials  c * X_m * a_{i,r} * e * z_a z_b  (parsed from SAD1/DivAlg*.lean).
  2. Termwise:  c X a e z z <= e |c| |X_m| |a_{i,r}| |z_a||z_b|;  m = 0 terms vanish (remChiJ 0 = 0).
  3. |X_m| <= Theta*phi * |rem_m|  (bridge),  |a_{i,r}| <= PUAJets majorant (aJ_i_r_le) at the base box
     (Fa_k, Fb_k := NumUHair literals for Fa_k_base/Fb_k_base, M1 = 52/100, Um = 9/100, p = 5123/5000).
  4. Young: constant part, a != b:  |z_a z_b| <= (z_a^2 + z_b^2)/2;  linear part v|z_x|: monomial |z_x||z_a||z_b|.
  5. Per class and per m: exact coefficient <= literal comps (NumUOuter.lean), class set subset of coefRhs.
Pure fractions.Fraction.  Also cross-checks the Lean |coef| table against tables_exact.pkl (T) and LU_GK.
"""
import json, os, re, sys
from fractions import Fraction as Fr
from collections import defaultdict

REPO = os.path.abspath(os.path.join(os.path.dirname(__file__), *([".."] * 6)))
LEAN = os.path.join(REPO, "lean", "CWFlow", "Hairclip")
p = Fr(5123, 5000); M1 = Fr(52, 100); Um = Fr(9, 100)

def parse_poly(body):
    body = body.replace("\n", " ").strip()
    terms = re.findall(r"([+-]?)\s*([^+-]+)", body)
    out = []
    for sg, t in terms:
        t = t.strip()
        if not t: continue
        c = Fr(1); X = None; A = None; z = []
        for f in t.split("*"):
            f = f.strip()
            m = re.fullmatch(r"\((X|a|z) (\d+)\)(\^(\d+))?", f)
            if m:
                k, i, e = m.group(1), int(m.group(2)), int(m.group(4) or 1)
                if k == "X": assert X is None and e == 1; X = i
                elif k == "a": assert A is None and e == 1; A = i
                else: z += [i] * e
            elif f == "e": pass
            elif re.fullmatch(r"\d+", f): c *= int(f)
            else: raise ValueError(f)
        assert len(z) == 2 and X is not None and A is not None, t
        out.append((-c if sg == "-" else c, X, A, tuple(sorted(z))))
    return out

def load_cz():
    src = open(os.path.join(LEAN, "SAD1", "DivAlg.lean"), encoding="utf-8").read() + \
          open(os.path.join(LEAN, "SAD1", "DivAlg2.lean"), encoding="utf-8").read()
    cz = {}
    for m in re.finditer(r"def CZ_(\d)_(\d) \(e : ℝ\) \(X a z : ℕ → ℝ\) : ℝ :=\n(.*?)\n\n", src, re.S):
        cz[(int(m.group(1)), int(m.group(2)))] = parse_poly(m.group(3))
    assert len(cz) == 9
    return cz

def lits():
    s = open(os.path.join(LEAN, "LemmaU", "NumUHair.lean"), encoding="utf-8").read()
    g = lambda n: Fr(re.search(rf"\n  {n} : Q\.{n} ≤ ([0-9.e+-]+)\n", s).group(1))
    return [g(f"Fa_{k}_base") for k in range(5)], [g(f"Fb_{k}_base") for k in range(5)]

def comps():
    s = open(os.path.join(LEAN, "LemmaU", "NumUOuter.lean"), encoding="utf-8").read()
    out = {}
    for m in re.finditer(r"def comps_(K\w+) : UComps := \[(.*?)\]", s):
        out[m.group(1)] = {int(a): Fr(b) for a, b in re.findall(r"\((\d+), ([0-9.e+-]+)\)", m.group(2))}
    return out

# polynomials in Z: dict tuple(sorted z indices) -> Fr
def P(*items):
    d = defaultdict(Fr)
    for c, k in items: d[k] += c
    return dict(d)
def padd(*ps):
    d = defaultdict(Fr)
    for q in ps:
        for k, v in q.items(): d[k] += v
    return dict(d)
def pmul(a, b):
    d = defaultdict(Fr)
    for k1, v1 in a.items():
        for k2, v2 in b.items(): d[tuple(sorted(k1 + k2))] += v1 * v2
    return dict(d)
def sc(c, a): return {k: c * v for k, v in a.items()}
C = lambda c: {(): Fr(c)}
Zk = lambda k: {(k,): Fr(1)}

def ajet(Fa, Fb):
    """PUAJets.aJ_i_r_le right-hand sides, verbatim."""
    V2 = padd(C(p**2 * Um), Zk(2)); V3 = padd(C(p**3 * Um), Zk(3))
    W2 = padd(C(2 * p**2 * Um), Zk(2)); W3 = padd(C(2 * p**3 * Um), Zk(3)); W4 = padd(C(2 * p**4 * Um), Zk(4))
    A = {}
    A[(2, 0)] = C(Fa[0]); A[(2, 1)] = C(Fa[1] * M1)
    A[(2, 2)] = padd(C(Fa[2] * M1**2), sc(Fa[1], V2))
    A[(2, 3)] = padd(C(Fa[3] * M1**3), sc(3 * Fa[2] * M1, V2), sc(Fa[1], V3))
    bq = {0: C(Fb[0]), 1: C(Fb[1] * M1), 2: padd(C(Fb[2] * M1**2), sc(Fb[1], V2)),
          3: padd(C(Fb[3] * M1**3), sc(3 * Fb[2] * M1, V2), sc(Fb[1], V3))}
    S0 = C(M1 + p * Um)
    A[(1, 0)] = padd(C(Fa[0]), sc(Fb[0], S0))
    A[(1, 1)] = padd(C(Fa[1] * M1), pmul(bq[1], S0), pmul(bq[0], W2))
    A[(1, 2)] = padd(A[(2, 2)], pmul(bq[2], S0), sc(2, pmul(bq[1], W2)), pmul(bq[0], W3))
    A[(1, 3)] = padd(A[(2, 3)], pmul(bq[3], S0), sc(3, pmul(bq[2], W2)), sc(3, pmul(bq[1], W3)), pmul(bq[0], W4))
    def dq(F):
        return {0: C(F[1]), 1: C(F[2] * M1), 2: padd(C(F[3] * M1**2), sc(F[2], V2)),
                3: padd(C(F[4] * M1**3), sc(3 * F[3] * M1, V2), sc(F[2], V3))}
    da, db = dq(Fa), dq(Fb)
    from math import comb
    for r in range(4):
        tot = {}
        for q in range(r + 1):
            tot = padd(tot, sc(comb(r, q) * (p**2 - p) * p**(r - q) * Um, da[q]),
                       sc(comb(r, q) * (2 * p)**(r - q) * p**2 * Um**2, db[q]))
        A[(0, r)] = tot
    return A

KEYS = {0: ["Ko_00", "Ko_01"], 1: ["Ko_10", "Ko_11", "Ko_12", "Kzo_1_012", "Kzo_1_112", "Kzo_1_113", "Kzo_1_122"],
        2: ["Ko_20", "Ko_21", "Ko_22", "Ko_23", "Kzo_2_022", "Kzo_2_023", "Kzo_2_122", "Kzo_2_123", "Kzo_2_133",
            "Kzo_2_222", "Kzo_2_223"]}

def main():
    cz = load_cz(); Fa, Fb = lits(); cp = comps(); A = ajet(Fa, Fb)
    res = {"levels": {}, "fail": []}
    # cross-check with T (abs-aggregated Lean table)
    sys.path.insert(0, os.path.join(REPO, "s1spec/writeup/lean_wp/TAKEOVER/LU_GK/tools"))
    try:
        import gk_gate as g
        T = g.load_tables(g.TABLES_DEFAULT)
    except Exception as ex:
        T = None; res["T_crosscheck"] = f"skipped: {ex}"
    for j in range(3):
        mons = defaultdict(Fr)   # (m,i,r,(a,b)) -> |c| sum after merging identical monomials
        signed = defaultdict(Fr)
        for i in range(3):
            for c, m, r, ab in cz[(j, i)]:
                signed[(m, i, r, ab)] += c
        for k, v in signed.items():
            if v: mons[k] = abs(v)
        if T is not None:
            Tl = {}
            for ab, d in T[j].items():
                for (m, i, r), c in d.items(): Tl[(m, i, r, tuple(sorted(ab)))] = c
            ok = Tl == dict(mons)
            res.setdefault("T_crosscheck", {})[j] = ok
            if not ok: res["fail"].append(("T mismatch", j))
        cls = defaultdict(lambda: defaultdict(Fr))   # class -> m -> coef
        for (m, i, r, (a, b)), c in mons.items():
            if m == 0: continue
            assert (i, r) in A, (i, r)
            for zk, v in A[(i, r)].items():
                w = c * v
                if zk == ():
                    if a == b: cls[f"Ko_{j}{a}"][m] += w
                    else:
                        cls[f"Ko_{j}{a}"][m] += w / 2; cls[f"Ko_{j}{b}"][m] += w / 2
                elif len(zk) == 1:
                    key = "".join(map(str, sorted((a, b) + zk)))
                    cls[f"Kzo_{j}_{key}"][m] += w
                else:
                    res["fail"].append(("quartic", j, m, i, r, a, b, zk))
        lv = []
        for name, d in sorted(cls.items()):
            if name not in KEYS[j]:
                res["fail"].append(("class not in coefRhs", j, name)); continue
            for m, ex in sorted(d.items()):
                lit = cp[name].get(m)
                row = dict(cls=name, m=m, exact=str(ex), lit=str(lit),
                           room=(float((lit - ex) / lit) if lit else None), ok=(lit is not None and ex <= lit))
                lv.append(row)
                if not row["ok"]: res["fail"].append(("coef", name, m, float(ex), None if lit is None else float(lit)))
        res["levels"][j] = lv
    res["verdict"] = "PASS" if not res["fail"] else "FAIL"
    out = os.path.join(os.path.dirname(__file__), "..", "out", "pre_outer.json")
    os.makedirs(os.path.dirname(out), exist_ok=True)
    json.dump(res, open(out, "w"), indent=1, sort_keys=True, default=str)
    for j in range(3):
        for r in res["levels"][j]:
            print(j, r["cls"], r["m"], "room=%.3e" % r["room"] if r["room"] is not None else None, r["ok"])
    print("T_crosscheck", res.get("T_crosscheck")); print("FAIL" if res["fail"] else "PASS", res["fail"][:20])

main()
