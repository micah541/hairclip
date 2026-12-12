#!/usr/bin/env python3
"""LU_M5 exact Lean-shaped pre-check for BaseSpec j (PUSpec.lean:273), levels 0, 1, 2.

Route checked (what the Lean proof of M5 will do), at a fixed time t, over the support S = [ln 28, supTop]:
  Xi = eps * XBase_0 = eps*Psi;  N_k^2 = int_S Xi z_k^2 (= dCoup k for k < 2).
  1. qB_j = int_S czSum j eps XBase aJ z, monomials c * X_m * a_{i,r} * e * z_a z_b of the Lean CZ_j_i (SAD1/DivAlg*.lean).
  2. Top pair (n,n), n = j+2: the single monomial -2 X_0 a_{2,0} e z_n^2 (asserted), a_{2,0} = coefA(V) >= amin = (1+(3/20)^2)^-2.
  3. Other monomials: c X_m a e z_a z_b <= |c| Gam_m Xi |a_{i,r}| |z_a||z_b|, |X_m| <= Gam_m X_0 (Gam_0 = 1),
     |a_{i,r}| <= PUAJets.aJ_i_r_le majorant at the base box (M0 = 3/20, M1 = 52/100, Um = 9/100, p = 5123/5000), expanded
     into a constant part + Z-monomials (Z_k = |z_k|).
  4. Lows: |z_0| <= M0z = 4/25, |z_1| <= M1z = 267/500 (classification exactly as the chain's g_ghat.classify).
  5. Norm level: int Xi |z_x z_y| <= N_x N_y (Cauchy-Schwarz); L4 identity X <= M1z(3N_3 + kap N_2) + Foot,
     {2,3,3} IBP int Xi|z_2|z_3^2 <= X(kap N_3 + N_4)/2 + S33 foot; interpolation
     N_{j+1}^2 <= N_j N_{j+2} + kap2/2 N_j^2 + int eps Theta phi |rho^| z_j^2;  Young as the chain's put(), merged at level 2
     (eps_merge = 1/10, one Young per column x against the dissipation, share count_x * dfrac * (1 - eps) * amin).
  6. Foot: inner b_in = 2 M1z etap (Young delta = 1/10 for N_3, 1 for N_2), outer b_out = 2 M1 chip (delta_o = 1/1000),
     S33 N_4 part merged with the reserve delta_r = amin/10 (one Young step, LU:303-310).
  7. Ghat_jk = YC_k (k < j), Ghat_jj = YC_j + YC_{j+1}(YC_{j+1}/(4 Bc) + kap2/2), Bc = 3/2 amin.
Checks: (a) at xLit (QHGhat.xLit; the literal input vector) the route values are <= the NumUHair literals GhL, Ynext, footw,
W33 (and footw_out/W33_out <= the QHOuter literals); (b) the route equals the chain DAG (QHGhat E_*, QHOuter EO_*) as a
function of the input vector (exact evaluation at 3 random rational input vectors + xLit): identity => the Lean coefficient
may be taken to be `PE.eval x E_*` at x = the true input vector; (c) dissipation budget per level; (d) rates (R<2), (R2).
Pure fractions.Fraction; no float in any decision.
"""
import json, os, re, sys, random
from fractions import Fraction as Fr
from collections import defaultdict
from math import comb

REPO = os.path.abspath(os.path.join(os.path.dirname(__file__), *([".."] * 6)))
LEAN = os.path.join(REPO, "lean", "CWFlow", "Hairclip")
p = Fr(5123, 5000); M1 = Fr(52, 100); Um = Fr(9, 100)
M0z = Fr(4, 25); M1z = Fr(267, 500); M1out = Fr(52, 100)
amin = Fr(160000, 167281); assert (1 + Fr(3, 20) ** 2) ** -2 == amin
DFRAC = Fr(2, 25); EPSM = Fr(1, 10); DEL = Fr(1, 10); DELO = Fr(1, 1000); DELR = amin / 10; Bc = Fr(3, 2) * amin

def rd(path): return open(os.path.join(LEAN, *path.split("/")), encoding="utf-8").read()

def parse_poly(body):
    body = body.replace("\n", " ").strip(); out = []
    for sg, t in re.findall(r"([+-]?)\s*([^+-]+)", body):
        t = t.strip()
        if not t: continue
        c = Fr(1); X = None; A = None; z = []
        for f in t.split("*"):
            f = f.strip(); m = re.fullmatch(r"\((X|a|z) (\d+)\)(\^(\d+))?", f)
            if m:
                k, i, e = m.group(1), int(m.group(2)), int(m.group(4) or 1)
                if k == "X": X = i
                elif k == "a": A = i
                else: z += [i] * e
            elif f == "e": pass
            elif re.fullmatch(r"\d+", f): c *= int(f)
            else: raise ValueError(f)
        assert len(z) == 2 and X is not None and A is not None, t
        out.append((-c if sg == "-" else c, X, A, tuple(sorted(z))))
    return out

def load_cz():
    src = rd("SAD1/DivAlg.lean") + rd("SAD1/DivAlg2.lean"); cz = {}
    for m in re.finditer(r"def CZ_(\d)_(\d) \(e : ℝ\) \(X a z : ℕ → ℝ\) : ℝ :=\n(.*?)\n\n", src, re.S):
        cz[(int(m.group(1)), int(m.group(2)))] = parse_poly(m.group(3))
    assert len(cz) == 9; return cz

def num(s): return Fr(s)

def parse_dag(src, pref):
    defs = {}
    for m in re.finditer(r"\ndef (%s\d+|E_\w+|EO_\w+) : PE := (.*)" % pref, src):
        defs[m.group(1)] = m.group(2).strip()
    return defs

def pe_eval(defs, name, x, memo):
    if name in memo: return memo[name]
    v = pe_expr(defs, defs[name], x, memo); memo[name] = v; return v

def pe_expr(defs, s, x, memo):
    s = s.strip()
    if s.startswith("(") and s.endswith(")"):
        # strip outer parens if balanced
        d = 0; ok = True
        for i, ch in enumerate(s):
            d += ch == "("; d -= ch == ")"
            if d == 0 and i < len(s) - 1: ok = False; break
        if ok: return pe_expr(defs, s[1:-1], x, memo)
    if re.fullmatch(r"[a-z]\d+|E_\w+|EO_\w+", s): return pe_eval(defs, s, x, memo)
    m = re.fullmatch(r"\.v (\d+)", s)
    if m: return x[int(m.group(1))]
    m = re.fullmatch(r"\.c (\d+) (\d+)", s)
    if m: return Fr(int(m.group(1)), int(m.group(2)))
    m = re.fullmatch(r"\.(add|mul) (.*)", s)
    assert m, s
    args = split_args(m.group(2)); assert len(args) == 2, s
    a, b = pe_expr(defs, args[0], x, memo), pe_expr(defs, args[1], x, memo)
    return a + b if m.group(1) == "add" else a * b

def split_args(s):
    out = []; d = 0; cur = ""
    for ch in s.strip():
        if ch == " " and d == 0:
            if cur: out.append(cur); cur = ""
            continue
        d += ch == "("; d -= ch == ")"; cur += ch
    if cur: out.append(cur)
    return out

def lean_xlit(src, name):
    body = re.search(r"def %s : ℕ → ℝ\n(.*?)\n  \| _ => 0" % name, src, re.S).group(1)
    x = {}
    for m in re.finditer(r"\| (\d+) => \(?([0-9.e+-]+)(?:/([0-9]+))?", body):
        x[int(m.group(1))] = Fr(m.group(2)) / (int(m.group(3)) if m.group(3) else 1)
    return x

# ---------------------------------------------------------------- Z-polynomials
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
    """PUAJets.aJ_i_r_le right-hand sides, verbatim (Fa, Fb: index 0..4)."""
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
    for r in range(4):
        tot = {}
        for q in range(r + 1):
            tot = padd(tot, sc(comb(r, q) * (p**2 - p) * p**(r - q) * Um, da[q]),
                       sc(comb(r, q) * (2 * p)**(r - q) * p**2 * Um**2, db[q]))
        A[(0, r)] = tot
    return A

def route(x, cz, log=None):
    """The Lean route as a function of the 25-input vector x (QHGhat order). Returns dict of outputs."""
    Fa = [x[k] for k in range(5)]; Fb = [x[9 + k] for k in range(5)]
    Gam = {0: Fr(1), 1: x[18], 2: x[19], 3: x[20]}; kap, kap2, etap, chip = x[21], x[22], x[23], x[24]
    A = ajet(Fa, Fb); out = {}; sup = {0: M0z, 1: M1z}
    for j in range(3):
        n = j + 2
        mons = defaultdict(Fr)
        for i in range(3):
            for c, m, r, ab in cz[(j, i)]: mons[(m, i, r, ab)] += c
        top = [(k, v) for k, v in mons.items() if v and k[3] == (n, n)]
        assert top == [((0, 2, 0, (n, n)), Fr(-2))], ("top pair", j, top)
        for k, v in mons.items():
            assert max(k[3]) <= n, ("index beyond n", j, k)
            assert k[0] <= 3 and k[2] <= 3
        YCb = defaultdict(Fr); items = []; Wc = defaultdict(lambda: defaultdict(Fr))
        for (m, i, r, (a, b)), c in mons.items():
            if c == 0 or (a, b) == (n, n): continue
            for zk, v in A[(i, r)].items():
                w = abs(c) * Gam[m] * v
                if zk == ():
                    if a == b: YCb[a] += w
                    else: YCb[a] += w / 2; YCb[b] += w / 2
                    continue
                Wc[(a, b)][zk] += w      # chain classify: one item per (pair, Z-monomial)
        for (a, b) in sorted(Wc):
            for zk in sorted(Wc[(a, b)]):
                w = Wc[(a, b)][zk]
                lows = [q for q in (a, b) if q < 2]; R = sorted([q for q in (a, b) if q >= 2] + list(zk)); Ml = Fr(1)
                for l in lows: Ml *= sup[l]
                if len(R) == 1:
                    assert len(lows) == 2
                    lo = sorted(lows, key=lambda l: sup[l]); items.append(("P", lo[1], R[0], w * sup[lo[0]]))
                elif len(R) == 2: items.append(("P", R[0], R[1], w * Ml))
                elif len(R) == 3 and R.count(2) >= 2:
                    r_ = list(R); r_.remove(2); r_.remove(2); items.append(("L4", r_[0], w * Ml))
                elif len(R) == 3 and R.count(3) >= 2 and 2 in R: items.append(("S33", w * Ml))
                else: raise ValueError(("unhandled", j, (a, b), zk, R))
        merge = (j == 2)
        add = defaultdict(Fr); topw = defaultdict(list)
        def put(xx, yy, wt):
            if xx > yy: xx, yy = yy, xx
            assert yy <= n and not (xx == n and yy == n), (j, xx, yy)
            if yy == n:
                if merge: topw[xx].append(wt)
                else: add[xx] += wt * wt / (4 * DFRAC * amin)
            elif xx == yy: add[xx] += wt
            else: add[xx] += wt / 2; add[yy] += wt / 2
        for it in items:
            if it[0] == "P": put(it[1], it[2], it[3])
            elif it[0] == "L4": put(3, it[1], 3 * M1z * it[2]); put(2, it[1], kap * M1z * it[2])
            else:
                w = it[1]; put(3, 3, Fr(3, 2) * kap * M1z * w); put(3, 4, Fr(3, 2) * M1z * w)
                put(2, 3, kap * kap / 2 * M1z * w); put(2, 4, kap / 2 * M1z * w)
        ndp = 0
        if merge:
            for xx, ws in topw.items():
                add[xx] += sum(ws, Fr(0)) ** 2 / (4 * len(ws) * DFRAC * (1 - EPSM) * amin); ndp += len(ws)
            share = ndp * DFRAC * (1 - EPSM)
        else:
            ndp = sum(1 for it in items for _ in [0]) and None
        has33 = any(it[0] == "S33" for it in items); w33 = sum((it[1] for it in items if it[0] == "S33"), Fr(0))
        # foot (inner: b_in = 2 M1z etap; outer: b_out = 2 M1out chip)
        fadd = defaultdict(Fr); fw_in = Fr(0); fw_out = Fr(0); yadd = defaultdict(Fr)
        if has33:
            c1 = w33 * M1z * etap; fadd[3] += c1 * kap * DEL; fw_in += c1 * kap / DEL + c1 * c1 / (4 * DELR)
            c1o = w33 * M1out * chip; yadd[3] += c1o * kap * DELO; fw_out += c1o * kap / DELO + c1o * c1o / (4 * DELR)
        for it in items:
            if it[0] != "L4": continue
            r_, w = it[1], it[2]; assert r_ in (2, 3)
            if r_ == 3: fadd[3] += w * M1z * etap * DEL; fw_in += w * M1z * etap / DEL
            else: fadd[2] += w * M1z * etap; fw_in += w * M1z * etap
            yadd[r_] += w * M1out * chip * DELO; fw_out += w * M1out * chip / DELO
        YC = {k: YCb[k] + add[k] + fadd[k] + yadd[k] for k in range(n + 1)}
        assert YC[n] == 0, ("YC[n] != 0", j, YC[n])
        G = {k: YC[k] for k in range(j)}; G[j] = YC[j] + YC[j + 1] * (YC[j + 1] / (4 * Bc) + kap2 / 2)
        # budget: count dissipation shares
        cnt = 0
        for it in items:
            if it[0] == "P": cnt += (max(it[1], it[2]) == n)
            elif it[0] == "L4": cnt += (max(3, it[1]) == n) + (max(2, it[1]) == n)
            else: cnt += 2 * (n == 4) + 0  # (3,4) and (2,4)
        if merge:
            used = Fr(3, 2) + sum(len(ws) for ws in topw.values()) * DFRAC * (1 - EPSM) + (Fr(1, 10) if has33 else 0)
            assert sum(len(ws) for ws in topw.values()) == cnt
        else:
            used = Fr(3, 2) + cnt * DFRAC + (Fr(1, 10) if has33 else 0)
        out[j] = dict(G=G, Ynext=YC[j + 1], footw=fw_in, footw_out=fw_out, w33=w33, has33=has33, used=used,
                      ncols=({str(k): len(v) for k, v in topw.items()} if merge else None), nitems=len(items),
                      kinds=sorted(set(it[0] for it in items)), YC=YC)
    return out

def main():
    cz = load_cz()
    qg = rd("LemmaU/QHGhat.lean"); qo = rd("LemmaU/QHOuter.lean"); nu = rd("LemmaU/NumUHair.lean")
    dg = parse_dag(qg, "g"); do = parse_dag(qo, "o")
    xL = lean_xlit(qg, "xLit"); xLO = lean_xlit(qo, "xLitO")
    for i in range(23): pass
    lit = lambda nm: Fr(re.search(r"def %s : ℝ := ([0-9.e+-]+)" % nm, nu).group(1))
    GH = {(j, k): lit("lit_Ghat_%d%d" % (j, k)) for j in range(3) for k in range(j + 1)}
    YN = [lit("lit_Ynext_%d" % j) for j in range(3)]; FW = [Fr(0), lit("lit_footw_1"), lit("lit_footw_2")]
    W33L = lit("lit_W33"); FWO = [Fr(0), Fr("4.38743233423e3"), Fr("4.83352165244e5")]; W33O = Fr("8.00001493991e0")
    res = {"fail": [], "rows": []}
    def chk(name, val, bound, kind="<="):
        ok = val <= bound if kind == "<=" else val == bound
        res["rows"].append(dict(name=name, val=str(val), bound=str(bound), ok=ok,
                                room=(float((bound - val) / bound) if bound else None)))
        if not ok: res["fail"].append(name)
    # (a) at xLit
    R = route(xL, cz)
    for j in range(3):
        for k in range(j + 1): chk("Ghat_%d%d<=lit" % (j, k), R[j]["G"][k], GH[(j, k)])
        chk("Ynext_%d<=lit" % j, R[j]["Ynext"], YN[j])
        chk("footw_%d<=lit" % j, R[j]["footw"], FW[j])
        chk("footw_out_%d<=lit" % j, R[j]["footw_out"], FWO[j])
        chk("budget_%d<=2" % j, R[j]["used"], Fr(2))
    chk("W33<=lit", R[2]["w33"], W33L); chk("W33<=lit_out", R[2]["w33"], W33O)
    # (b) identity with the DAGs: x (25, QHGhat order) <-> xO (outer order: 0..21 same, 22 = chip)
    random.seed(20261211)
    pts = [xL] + [{i: Fr(random.randint(1, 10**6), random.randint(1, 10**4)) for i in range(25)} for _ in range(3)]
    for t, x in enumerate(pts):
        Rx = route(x, cz); mg = {}; mo = {}
        xO = {i: x[i] for i in range(22)}; xO[22] = x[24]
        for i in range(23, 80): xO[i] = Fr(0)
        for j in range(3):
            for k in range(j + 1): chk("pt%d Ghat_%d%d==DAG" % (t, j, k), Rx[j]["G"][k], pe_eval(dg, "E_Ghat_%d%d" % (j, k), x, mg), "==")
            chk("pt%d Ynext_%d==DAG" % (t, j), Rx[j]["Ynext"], pe_eval(dg, "E_Ynext_%d" % j, x, mg), "==")
        for j in (1, 2):
            chk("pt%d footw_%d==DAG" % (t, j), Rx[j]["footw"], pe_eval(dg, "E_footw_%d" % j, x, mg), "==")
            chk("pt%d footw_out_%d==DAG" % (t, j), Rx[j]["footw_out"], pe_eval(do, "EO_footw_out_%d" % j, xO, mo), "==")
        chk("pt%d W33==DAG" % t, Rx[2]["w33"], pe_eval(dg, "E_W33", x, mg), "==")
        chk("pt%d W33==DAGout" % t, Rx[2]["w33"], pe_eval(do, "EO_W33_out_2", xO, mo), "==")
    # (d) rates
    gU = Fr(361147); abar = None
    ab = re.search(r"def abar : ℝ := ([0-9.e+-]+)", open(os.path.join(LEAN, "SA", "Consts.lean"), encoding="utf-8").read()) \
        if os.path.exists(os.path.join(LEAN, "SA", "Consts.lean")) else None
    res["levels"] = {j: dict(used=str(R[j]["used"]), ncols=R[j]["ncols"], nitems=R[j]["nitems"], kinds=R[j]["kinds"],
                             has33=R[j]["has33"], YC={k: str(v) for k, v in R[j]["YC"].items()}) for j in range(3)}
    res["verdict"] = "PASS" if not res["fail"] else "FAIL"
    od = os.path.join(os.path.dirname(__file__), "..", "out"); os.makedirs(od, exist_ok=True)
    json.dump(res, open(os.path.join(od, "pre_base.json"), "w"), indent=1, sort_keys=True, default=str)
    for r in res["rows"]:
        if not r["name"].startswith("pt") or not r["ok"]:
            print(r["name"], "ok" if r["ok"] else "FAIL", "room=%.3e" % r["room"] if r["room"] is not None else "")
    print("identity rows:", sum(1 for r in res["rows"] if r["name"].startswith("pt")), "fails:",
          [r["name"] for r in res["rows"] if r["name"].startswith("pt") and not r["ok"]][:10])
    for j in range(3): print("level", j, res["levels"][j]["used"], res["levels"][j]["ncols"], res["levels"][j]["kinds"])
    print(res["verdict"], res["fail"][:20])

main()
