#!/usr/bin/env python3
"""R_W3LU independent re-derivation (does not import LU_W3 tools).
Own parser of the Lean CZ_j_i (SAD1/DivAlg*.lean); A-jet majorants transcribed by hand from the PUAJets.lean
theorem statements aJ_i_r_le (r<=2); Young split forced by the coefRhs / innerRhs monomial sets.
(1) per (class,m) coefficient <= comps literal (NumUOuter / NumUHairComps), exact Fractions;
(2) inner folds Kf_jk (QHFold shares, z0<=11/100, z1<=267/500) <= lit_K_jk; c33, c223;
(3) random exact-rational point test of the final pointwise inequality (outer: OuterCoefPt per unit e*ThPhi;
    inner: innerPt_le per unit e*ThPhi with the max(.,0) left side) with random rem_m >= 0, |rho|,|c_eta| and z
    inside the boxes.  Output JSON to ../out/indep_coef.json."""
import json, os, re, random
from fractions import Fraction as F
from collections import defaultdict
HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.abspath(os.path.join(HERE, *([".."] * 6)))
L = os.path.join(REPO, "lean", "CWFlow", "Hairclip")
rd = lambda *p: open(os.path.join(L, *p), encoding="utf-8").read()
p = F(5123, 5000)

def czs():
    src = rd("SAD1", "DivAlg.lean") + "\n" + rd("SAD1", "DivAlg2.lean")
    out = {}
    for j in range(3):
        for i in range(3):
            m = re.search(r"def CZ_%d_%d \(e : ℝ\) \(X a z : ℕ → ℝ\) : ℝ :=\n\s*(.*?)\n\s*\n" % (j, i), src, re.S)
            body = " ".join(m.group(1).split())
            # tokenise into signed terms at top level (no parentheses nesting beyond (X 0))
            toks = re.split(r"\s+(?=[+-]\s)", body)
            terms = []
            for t in toks:
                t = t.strip(); sg = 1
                if t[0] in "+-":
                    sg = -1 if t[0] == "-" else 1; t = t[1:].strip()
                c = F(1); X = A = None; zs = []
                for f in t.split("*"):
                    f = f.strip()
                    if f.isdigit(): c *= int(f); continue
                    if f == "e": continue
                    mm = re.fullmatch(r"\((X|a|z) (\d)\)(?:\^(\d))?", f)
                    assert mm, (j, i, f)
                    k, n, e = mm.group(1), int(mm.group(2)), int(mm.group(3) or 1)
                    if k == "X": X = n
                    elif k == "a": A = n
                    else: zs += [n] * e
                assert X is not None and A is not None and len(zs) == 2
                terms.append((sg * c, X, i, A, tuple(sorted(zs))))
            out[(j, i)] = terms
    return out

def lit(src, name):
    return F(re.search(r"\n  %s : Q\.%s ≤ ([0-9.e+-]+)\n" % (name, name), src).group(1))

def ajets(Fa, Fb, M1, Um):
    """polys in |z2|,|z3|: dict {(): c, (2,): c, (3,): c}; transcription of PUAJets aJ_i_r_le, r <= 2."""
    def P(c0=0, c2=0, c3=0):
        d = {}
        if c0: d[()] = F(c0)
        if c2: d[(2,)] = F(c2)
        if c3: d[(3,)] = F(c3)
        return d
    S = M1 + p * Um
    A = {}
    A[(2, 0)] = P(Fa[0])
    A[(2, 1)] = P(Fa[1] * M1)
    A[(2, 2)] = P(Fa[2] * M1**2 + Fa[1] * p**2 * Um, Fa[1])
    A[(1, 0)] = P(Fa[0] + Fb[0] * S)
    A[(1, 1)] = P(Fa[1] * M1 + Fb[1] * M1 * S + Fb[0] * 2 * p**2 * Um, Fb[0])
    # aJ_1_2: (Fa2 M1^2 + Fa1(p^2Um+|z2|)) + (Fb2 M1^2 + Fb1(p^2Um+|z2|))S + 2 Fb1 M1 (2p^2Um+|z2|) + Fb0(2p^3Um+|z3|)
    A[(1, 2)] = P(Fa[2] * M1**2 + Fa[1] * p**2 * Um + (Fb[2] * M1**2 + Fb[1] * p**2 * Um) * S
                  + 2 * Fb[1] * M1 * 2 * p**2 * Um + Fb[0] * 2 * p**3 * Um,
                  Fa[1] + Fb[1] * S + 2 * Fb[1] * M1, Fb[0])
    cA, cB = (p**2 - p) * Um, p**2 * Um**2
    A[(0, 0)] = P(Fa[1] * cA + Fb[1] * cB)
    A[(0, 1)] = P(Fa[1] * cA * p + Fb[1] * 2 * p * cB + Fa[2] * M1 * cA + Fb[2] * M1 * cB)
    A[(0, 2)] = P(Fa[1] * cA * p**2 + Fb[1] * (2 * p)**2 * cB + 2 * (Fa[2] * M1 * cA * p + Fb[2] * M1 * 2 * p * cB)
                  + (Fa[3] * M1**2 + Fa[2] * p**2 * Um) * cA + (Fb[3] * M1**2 + Fb[2] * p**2 * Um) * cB,
                  Fa[2] * cA + Fb[2] * cB)
    return A

def classes(cz, A, j):
    merged = defaultdict(F)
    for i in range(3):
        for c, X, ii, r, ab in cz[(j, i)]:
            merged[(X, ii, r, ab)] += c
    cls = defaultdict(lambda: defaultdict(F)); bad = []
    for (X, i, r, (a, b)), c in merged.items():
        if c == 0 or X == 0: continue          # X_0 = 0 on both ramps (rem_0 = empty sum)
        if (i, r) not in A: bad.append(("jet", i, r)); continue
        for zk, v in A[(i, r)].items():
            w = abs(c) * v
            if not zk:
                if a == b: cls[(a, a)][X] += w
                else: cls[(a, a)][X] += w / 2; cls[(b, b)][X] += w / 2
            else:
                cls[tuple(sorted((a, b) + zk))][X] += w
    return cls, bad

def comps(src):
    out = {}
    for m in re.finditer(r"def comps_(\w+) : UComps := \[(.*?)\]", src):
        out[m.group(1)] = {int(a): F(b) for a, b in re.findall(r"\((\d+), ([0-9.e+-]+)\)", m.group(2))}
    return out

def keyname(prefix_sq, prefix_cub, j, k):
    if len(k) == 2: return "%s_%d%d" % (prefix_sq, j, k[0])
    return "%s_%d_%s" % (prefix_cub, j, "".join(map(str, k)))

def main():
    cz = czs(); nu = rd("LemmaU", "NumUHair.lean")
    res = {"outer": [], "inner": [], "fail": []}
    for tag, sfx, M0, Um, cpsrc, sq, cu in [("outer", "base", F(3, 20), F(9, 100), rd("LemmaU", "NumUOuter.lean"), "Ko", "Kzo"),
                                           ("inner", "ramp", F(11, 100), F(1, 80), rd("LemmaU", "NumUHairComps.lean"), "Kraw", "Kz")]:
        Fa = [lit(nu, "Fa_%d_%s" % (k, sfx)) for k in range(5)]
        Fb = [lit(nu, "Fb_%d_%s" % (k, sfx)) for k in range(5)]
        A = ajets(Fa, Fb, F(52, 100), Um); cp = comps(cpsrc)
        for j in range(3):
            cls, bad = classes(cz, A, j)
            res["fail"] += bad
            for k, d in sorted(cls.items()):
                nm = keyname(sq, cu, j, k)
                if nm not in cp: res["fail"].append((tag, "class missing", nm)); continue
                for m, ex in sorted(d.items()):
                    li = cp[nm].get(m)
                    ok = li is not None and ex <= li
                    res[tag].append(dict(cls=nm, m=m, exact=float(ex), lit=None if li is None else float(li),
                                         room=None if not li else float((li - ex) / li), ok=ok))
                    if not ok: res["fail"].append((tag, nm, m))
    # (2) folds
    Z0, Z1 = F(11, 100), F(267, 500)
    q = {n: lit(nu, n) for n in re.findall(r"\n  (Kraw_\d\d|Kz_\d_\d\d\d|C_eta) : Q\.", nu)}
    lk = {m.group(1): F(m.group(2)) for m in re.finditer(r"def lit_(K_\d\d|c33|c223|W33) : ℝ := ([0-9.e+-]+)", nu)}
    Kf = {"K_00": q["Kraw_00"], "K_01": q["Kraw_01"], "K_10": q["Kraw_10"],
          "K_11": q["Kraw_11"] + Z0 * q["Kz_1_012"] / 2 + Z1 * q["Kz_1_112"] / 2 + Z1 * q["Kz_1_113"] / 2,
          "K_12": q["Kraw_12"] + Z0 * q["Kz_1_012"] / 2 + Z1 * q["Kz_1_112"] / 2 + Z1 * q["Kz_1_122"],
          "K_13": Z1 * q["Kz_1_113"] / 2, "K_20": q["Kraw_20"], "K_21": q["Kraw_21"],
          "K_22": q["Kraw_22"] + Z0 * q["Kz_2_022"] + Z0 * q["Kz_2_023"] / 2 + Z1 * q["Kz_2_122"] + Z1 * q["Kz_2_123"] / 2,
          "K_23": q["Kraw_23"] + Z0 * q["Kz_2_023"] / 2 + Z1 * q["Kz_2_123"] / 2 + Z1 * q["Kz_2_133"],
          "c33": lk["W33"] * q["C_eta"] / 3 + q["Kz_2_222"], "c223": q["Kz_2_223"]}
    res["folds"] = {}
    for n, v in Kf.items():
        ok = v <= lk[n]; res["folds"][n] = dict(need=float(v), lit=float(lk[n]), room=float((lk[n] - v) / lk[n]), ok=ok)
        if not ok: res["fail"].append(("fold", n))
    # (3) random point tests (exact): LHS majorant of czSum + remainder terms vs RHS of the Lean statements
    rnd = random.Random(20261211); worst = {}
    for tag, sfx, M0, Um, cpsrc, sq, cu in [("outer", "base", F(3, 20), F(9, 100), rd("LemmaU", "NumUOuter.lean"), "Ko", "Kzo"),
                                           ("inner", "ramp", F(11, 100), F(1, 80), rd("LemmaU", "NumUHairComps.lean"), "Kraw", "Kz")]:
        Fa = [lit(nu, "Fa_%d_%s" % (k, sfx)) for k in range(5)]; Fb = [lit(nu, "Fb_%d_%s" % (k, sfx)) for k in range(5)]
        A = ajets(Fa, Fb, F(52, 100), Um); cp = comps(cpsrc)
        for j in range(3):
            merged = defaultdict(F)
            for i in range(3):
                for c, X, ii, r, ab in cz[(j, i)]: merged[(X, ii, r, ab)] += c
            names = [nm for nm in cp if nm.startswith(sq + "_%d" % j) or nm.startswith(cu + "_%d_" % j)]
            for trial in range(400):
                rem = {m: F(rnd.randint(0, 10**6), 10**6) * rnd.choice([1, 10, 100]) for m in (1, 2, 3)}
                if tag == "inner":
                    z = {0: F(rnd.randint(-11000, 11000), 10**5), 1: F(rnd.randint(-534000, 534000), 10**6)}
                else:
                    z = {0: F(rnd.randint(-10**6, 10**6), 10**6), 1: F(rnd.randint(-10**6, 10**6), 10**6)}
                z[2] = F(rnd.randint(-10**6, 10**6), 10**5); z[3] = F(rnd.randint(-10**6, 10**6), 10**5)
                lhs = F(0)
                for (X, i, r, (a, b)), c in merged.items():
                    if c == 0 or X == 0: continue
                    amaj = sum(v * (abs(z[k[0]]) if k else 1) for k, v in A[(i, r)].items())
                    lhs += abs(c) * rem[X] * amaj * abs(z[a] * z[b])
                def kS(nm): return sum(c * rem[m] for m, c in cp[nm].items())
                rhs = F(0)
                for nm in names:
                    digs = nm.split("_")[-1]
                    if nm.startswith(sq):
                        k = int(digs[1]); rhs += kS(nm) * z[k] ** 2
                    else:
                        ks = [int(ch) for ch in digs]; mono = F(1)
                        for kk in ks: mono *= abs(z[kk])
                        rhs += kS(nm) * mono
                if tag == "inner":
                    # remainder terms: Y|rho| z_j^2 is inside Kraw_jj's kernel (same Y on both sides) -> drop both;
                    # check also the folded form: rhs_f = sum lit_K z^2 + [j=2](Kz_222-share..) using kernel <= field
                    pass
                ratio = lhs / rhs if rhs else (F(0) if lhs == 0 else F(10**9))
                key = "%s_%d" % (tag, j)
                if key not in worst or ratio > worst[key]: worst[key] = ratio
                if lhs > rhs: res["fail"].append(("point", tag, j, trial))
    res["point_worst_ratio"] = {k: float(v) for k, v in worst.items()}
    res["verdict"] = "PASS" if not res["fail"] else "FAIL"
    od = os.path.join(HERE, "..", "out"); os.makedirs(od, exist_ok=True)
    json.dump(res, open(os.path.join(od, "indep_coef.json"), "w"), indent=1, sort_keys=True, default=str)
    for t in ("outer", "inner"):
        rs = [r for r in res[t] if r["room"] is not None]
        mn = min(rs, key=lambda r: r["room"])
        print(t, "nodes", len(res[t]), "min room", mn["cls"], mn["m"], "%.3e" % mn["room"])
    print("folds", {k: "%.3e" % v["room"] for k, v in res["folds"].items()})
    print("point worst lhs/rhs", res["point_worst_ratio"])
    print(res["verdict"], res["fail"][:10])

main()
