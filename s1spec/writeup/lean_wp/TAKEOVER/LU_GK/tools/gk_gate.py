#!/usr/bin/env python3
"""Exact rational G-K gate (LU_GK) for Lemma U inner and outer divergence-form tables.

Verifies in pure exact `fractions.Fraction` (zero floating-point or interval approximation):
1. Cross-check against LU_M2's exact sympy jet identities (`gk_coeff_list.json` checks C1..C6).
2. Recompute exact `At[(i, r)]` polynomials (`g_ghat.build_At`) from `SA.Consts.p = 5123/5000`
   and `tables_exact.pkl` for both:
   - inner ramp (`M0 = 11/100`, `M1 = 52/100`, `U = 1/80`, `Fa_*_ramp`, `Fb_*_ramp`),
   - outer ramp (`M0 = 15/100`, `M1 = 52/100`, `U = 9/100`, `Fa_*_base`, `Fb_*_base`).
3. Compare every computed exact rational coefficient `c_exact` against every `(m, c_lit)` entry
   in `NumUHairComps.lean` (`comps_Kraw_*`, `comps_Kz_*`) and `NumUOuter.lean`
   (`comps_Ko_*`, `comps_Kzo_*`), asserting exact key equality and `c_exact <= c_lit`.
4. Verify structural zeros (`footw_out_0 == 0`, `W33_out_0 == 0`, `W33_out_1 == 0`) and exact
   rational bounds for `lit_footw_out_1`, `lit_footw_out_2`, `lit_W33_out_2`, plus class key
   alignment with `PUOuterDefs.lean` (`coefRhs`).

Writes deterministic sorted JSON to `../out/gk_gate.json`.
"""
import argparse
import hashlib
import json
import math
import os
import pickle
import re
import sys
from fractions import Fraction

sys.dont_write_bytecode = True

TABLES_DEFAULT = "/home/claude/s1spec/writeup/lemmaU/bulk/fix13_v37chain/t2_A/base_ibp/rigor/tables_exact.pkl"


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def qstr(q: Fraction) -> str:
    return str(q.numerator) if q.denominator == 1 else f"{q.numerator}/{q.denominator}"


# ---- Exact sparse multivariate polynomials over Fraction ----
def padd(a, b):
    out = dict(a)
    for k, v in b.items():
        nv = out.get(k, Fraction(0)) + v
        if nv:
            out[k] = nv
        else:
            out.pop(k, None)
    return out


def pscale(a, s: Fraction):
    if s == 0:
        return {}
    return {k: v * s for k, v in a.items() if v * s != 0}


def pmul(a, b):
    out = {}
    for k1, v1 in a.items():
        for k2, v2 in b.items():
            nk = tuple(x + y for x, y in zip(k1, k2))
            nv = out.get(nk, Fraction(0)) + v1 * v2
            if nv:
                out[nk] = nv
            else:
                out.pop(nk, None)
    return out


def bell_partial(n: int, k: int):
    """Exact partial Bell polynomial B_{n,k}(x_1, ..., x_{n-k+1}) in 1-based tuple exponents."""
    nv = n - k + 1
    zero = (0,) * nv
    if n == 0 and k == 0:
        return {zero: Fraction(1)}
    if n == 0 or k == 0 or k > n:
        return {}
    # dp[(m, j)] -> poly in variables x_1..x_{nv}
    dp = {(0, 0): {zero: Fraction(1)}}
    for m in range(1, n + 1):
        for j in range(1, min(m, k) + 1):
            cur = {}
            for s in range(1, m - j + 2):
                if s > nv:
                    continue
                prev = dp.get((m - s, j - 1))
                if not prev:
                    continue
                coeff = Fraction(math.comb(m - 1, s - 1))
                exp_s = [0] * nv
                exp_s[s - 1] = 1
                var_s = {tuple(exp_s): coeff}
                cur = padd(cur, pmul(prev, var_s))
            if cur:
                dp[(m, j)] = cur
    return dp.get((n, k), {})


# Variable layout matching base/g_ghat.py: fa0..fa8 | fb0..fb8 | m1 | z0..z9
RMAX = 6
NF = RMAX + 3
IFA, IFB, IM1, IZ = 0, NF, 2 * NF, 2 * NF + 1
NV = 2 * NF + 1 + 10
PQ = Fraction(5123, 5000)


def pvar(i: int, c=Fraction(1)):
    e = [0] * NV
    e[i] = 1
    return {tuple(e): Fraction(c)}


def pconst(c: Fraction):
    if c == 0:
        return {}
    return {(0,) * NV: Fraction(c)}


def ppow(p, k: int):
    r = pconst(Fraction(1))
    for _ in range(k):
        r = pmul(r, p)
    return r


def build_At(Uq: Fraction):
    def V(j):
        return pvar(IM1) if j == 1 else padd(pconst((PQ ** j) * Uq), pvar(IZ + j))

    def faa(Fbase, r, shift=0):
        if r == 0:
            return pvar(Fbase + shift)
        tot = {}
        for k in range(1, r + 1):
            B = bell_partial(r, k)
            nv = len(next(iter(B))) if B else (r - k + 1)
            poly = {}
            for e, c in B.items():
                t = pconst(c)
                for i, ex in enumerate(e):
                    if ex:
                        t = pmul(t, ppow(V(i + 1), ex))
                poly = padd(poly, t)
            tot = padd(tot, pmul(pvar(Fbase + k + shift), poly))
        return tot

    At = {}
    for r in range(RMAX + 1):
        At[(2, r)] = [faa(IFA, r)]
        t1 = [
            pscale(
                pmul(faa(IFB, q), padd(V(r - q + 1), pconst((PQ ** (r - q + 1)) * Uq))),
                Fraction(math.comb(r, q)),
            )
            for q in range(r + 1)
        ]
        At[(1, r)] = At[(2, r)] + t1
        lst = []
        for q in range(r + 1):
            lst.append(
                pscale(
                    faa(IFA, q, 1),
                    Fraction(math.comb(r, q)) * (PQ ** 2 - PQ) * (PQ ** (r - q)) * Uq,
                )
            )
            lst.append(
                pscale(
                    faa(IFB, q, 1),
                    Fraction(math.comb(r, q)) * ((2 * PQ) ** (r - q)) * (PQ ** 2) * (Uq ** 2),
                )
            )
        At[(0, r)] = lst
    return At


def eval_At_exact(Asym, Fa, Fb, M1q: Fraction):
    vals = {IM1: M1q}
    for k in range(NF):
        vals[IFA + k] = Fa[k]
        vals[IFB + k] = Fb[k]
    out = {}
    for key, lst in Asym.items():
        o = {}
        for poly in lst:
            for e, c in poly.items():
                zk = []
                v = abs(c)
                for i, ex in enumerate(e):
                    if not ex:
                        continue
                    if i >= IZ:
                        zk.extend([i - IZ] * ex)
                    else:
                        v *= vals[i] ** ex
                zk = tuple(sorted(zk))
                o[zk] = o.get(zk, Fraction(0)) + v
        out[key] = o
    return out


def coef_arrays_exact(T, Ab):
    C = {}
    for j in (0, 1, 2):
        n = j + 2
        C[j] = {k: {} for k in range(j + 2)}
        for (a, b), mons in T[j].items():
            if (a, b) == (n, n):
                continue
            for k in range(j + 2):
                w = Fraction(0)
                if a == k:
                    w += Fraction(1) if a == b else Fraction(1, 2)
                elif b == k:
                    w += Fraction(1, 2)
                if w == 0:
                    continue
                for (m, i, r), co in mons.items():
                    if m == 0:
                        continue
                    val = C[j][k].get(m, Fraction(0)) + (w * co) * Ab.get((i, r), Fraction(0))
                    if val:
                        C[j][k][m] = val
    return C


def coef_Z_exact(T, At):
    Kz = {}
    for j in (0, 1, 2):
        n = j + 2
        Kz[j] = {}
        for (a, b), mons in T[j].items():
            if (a, b) == (n, n):
                continue
            for (m, i, r), co in mons.items():
                if m == 0:
                    continue
                for X, v in At[(i, r)].items():
                    if not X or v == 0:
                        continue
                    key = tuple(sorted([a, b] + list(X)))
                    Kz[j].setdefault(key, {})
                    Kz[j][key][m] = Kz[j][key].get(m, Fraction(0)) + co * v
    return Kz


def classify_exact(T, j, M0zq: Fraction, M1zq: Fraction, At, Gam):
    n = j + 2
    sup = {0: M0zq, 1: M1zq}
    items = []
    for (a, b), mons in T[j].items():
        if (a, b) == (n, n):
            continue
        W = {}
        for (m, i, r), co in mons.items():
            for zk, v in At[(i, r)].items():
                if zk and v != 0:
                    W[zk] = W.get(zk, Fraction(0)) + co * Gam[m] * v
        for X in sorted(W):
            w = W[X]
            lows = [x for x in (a, b) if x < 2]
            R = sorted([x for x in (a, b) if x >= 2] + list(X))
            Ml = Fraction(1)
            for l in lows:
                Ml *= sup[l]
            if len(R) == 1:
                assert len(lows) == 2
                lo = sorted(lows, key=lambda l: sup[l])
                items.append(("P", lo[1], R[0], w * sup[lo[0]]))
            elif len(R) == 2:
                items.append(("P", R[0], R[1], w * Ml))
            elif len(R) == 3 and R.count(2) >= 2:
                r_ = list(R)
                r_.remove(2)
                r_.remove(2)
                items.append(("L4", r_[0], w * Ml))
            elif len(R) == 3 and R.count(3) >= 2 and 2 in R:
                items.append(("S33", w * Ml))
            else:
                raise ValueError(("unhandled", (a, b), X, R))
    return items


def outer_foot_exact(items, M0q: Fraction, M1q: Fraction, kap: Fraction, chip_hi: Fraction, delo=Fraction(1, 1000)):
    amin = (1 + M0q ** 2) ** -2
    fw = Fraction(0)
    w33 = sum((it[1] for it in items if it[0] == "S33"), Fraction(0))
    if any(it[0] == "S33" for it in items):
        c1 = M1q * w33 * chip_hi
        fw += (c1 * kap) / delo
        fw += (c1 * c1) / (4 * Fraction(1, 10) * amin)
    for it in items:
        if it[0] != "L4":
            continue
        assert it[1] in (2, 3)
        fw += (M1q * it[2] * chip_hi) / delo
    return fw, w33


class _SympyInt(Fraction):
    def __new__(cls, n):
        return Fraction(int(n))


class _SympyOne(Fraction):
    def __new__(cls):
        return Fraction(1)


class _SympyZero(Fraction):
    def __new__(cls):
        return Fraction(0)


class _SympyHalf(Fraction):
    def __new__(cls):
        return Fraction(1, 2)


class _SympyNegOne(Fraction):
    def __new__(cls):
        return Fraction(-1)


class _SympyRat(Fraction):
    def __new__(cls, p, q):
        return Fraction(int(p), int(q))


class _SympyFractionUnpickler(pickle.Unpickler):
    """Pure-stdlib Unpickler decoding sympy numeric atoms directly into Fraction."""

    _MAP = {
        "Integer": _SympyInt,
        "One": _SympyOne,
        "Zero": _SympyZero,
        "Half": _SympyHalf,
        "NegativeOne": _SympyNegOne,
        "Rational": _SympyRat,
    }

    def find_class(self, module, name):
        if module == "sympy.core.numbers" and name in self._MAP:
            return self._MAP[name]
        raise pickle.UnpicklingError(f"Unexpected global {module}.{name}")


def load_tables(path: str):
    with open(path, "rb") as f:
        T0 = _SympyFractionUnpickler(f).load()
    T = {}
    for j, tab in T0.items():
        T[j] = {}
        for ab, mons in tab.items():
            T[j][tuple(int(x) for x in ab)] = {
                tuple(int(x) for x in k): (v if isinstance(v, Fraction) else Fraction(str(v)))
                for k, v in mons.items()
            }
            for k, v in T[j][tuple(int(x) for x in ab)].items():
                assert v >= 0 and k[0] <= 3
    return T


def parse_numu_hair(src: str):
    def get_lit(name: str, direction="up"):
        if direction == "up":
            m = re.search(rf"\n  {re.escape(name)} : Q\.{re.escape(name)} ≤ ([0-9.e+-]+)\n", src)
        else:
            m = re.search(rf"\n  {re.escape(name)} : ([0-9.e+-]+) ≤ Q\.{re.escape(name)}\n", src)
        assert m, f"Missing NumUHair literal {name}"
        return Fraction(m.group(1)), m.group(1)

    Fa_base = [get_lit(f"Fa_{k}_base")[0] for k in range(9)]
    Fb_base = [get_lit(f"Fb_{k}_base")[0] for k in range(9)]
    Fa_ramp = [get_lit(f"Fa_{k}_ramp")[0] for k in range(9)]
    Fb_ramp = [get_lit(f"Fb_{k}_ramp")[0] for k in range(9)]
    Gam = {
        0: Fraction(1),
        1: get_lit("G1_Theta_phi")[0],
        2: get_lit("G2_Theta_phi")[0],
        3: get_lit("G3_Theta_phi")[0],
    }
    kap = get_lit("kap_Theta_phi")[0]
    ell1_lo = get_lit("ell1_lo", "down")[0]
    return dict(Fa_base=Fa_base, Fb_base=Fb_base, Fa_ramp=Fa_ramp, Fb_ramp=Fb_ramp, Gam=Gam, kap=kap, ell1_lo=ell1_lo)


def parse_comps_file(src: str):
    pat = re.compile(r"def (comps_\w+) : UComps := \[(.*?)\]")
    out = {}
    for m in pat.finditer(src):
        name, body = m.group(1), m.group(2).strip()
        pairs = []
        if body:
            for pm in re.finditer(r"\(\s*(\d+)\s*,\s*([0-9.e+-]+)\s*\)", body):
                pairs.append((int(pm.group(1)), Fraction(pm.group(2)), pm.group(2)))
        out[name] = pairs
    return out


def parse_outer_derived_lits(src: str):
    out = {}
    for name in ("lit_footw_out_1", "lit_footw_out_2", "lit_W33_out_2"):
        m = re.search(rf"def {name} : ℝ := ([0-9.e+-]+)", src)
        assert m, f"Missing {name} in NumUOuter.lean"
        out[name] = (Fraction(m.group(1)), m.group(1))
    return out


def ceil_dec12(q: Fraction) -> Fraction:
    scale = 10 ** 12
    n = -((-q.numerator * scale) // q.denominator)
    return Fraction(n, scale)


def main():
    default_repo = os.path.abspath(os.path.join(os.path.dirname(__file__), *([".."] * 6)))
    ap = argparse.ArgumentParser()
    ap.add_argument("--repo", default=default_repo)
    ap.add_argument("--tables", default=TABLES_DEFAULT)
    ap.add_argument("--out", required=True)
    args = ap.parse_args()

    lean_u = os.path.join(args.repo, "lean", "CWFlow", "Hairclip", "LemmaU")
    nuh_path = os.path.join(lean_u, "NumUHair.lean")
    nuhc_path = os.path.join(lean_u, "NumUHairComps.lean")
    nuo_path = os.path.join(lean_u, "NumUOuter.lean")
    puod_path = os.path.join(lean_u, "PUOuterDefs.lean")
    m2_gk_path = os.path.join(args.repo, "s1spec", "writeup", "lean_wp", "TAKEOVER", "LU_M2", "out", "gk_coeff_list.json")

    m2_gk = json.load(open(m2_gk_path, encoding="utf-8"))
    assert all(m2_gk["checks"].values()), ("M2 gk_coeff_list check failed", m2_gk["checks"])

    T = load_tables(args.tables)
    numu = parse_numu_hair(open(nuh_path, encoding="utf-8").read())
    inner_comps = parse_comps_file(open(nuhc_path, encoding="utf-8").read())
    nuo_src = open(nuo_path, encoding="utf-8").read()
    outer_comps = parse_comps_file(nuo_src)
    outer_lits = parse_outer_derived_lits(nuo_src)
    puod_src = open(puod_path, encoding="utf-8").read()

    M1q = Fraction(52, 100)
    M0zq = Fraction(4, 25)
    M1zq = Fraction(267, 500)

    # 1. Inner ramp comps check (U = 1/80, Fa_*_ramp, Fb_*_ramp)
    At_in = eval_At_exact(build_At(Fraction(1, 80)), numu["Fa_ramp"], numu["Fb_ramp"], M1q)
    Ab_in = {k: d.get((), Fraction(0)) for k, d in At_in.items()}
    C_in = coef_arrays_exact(T, Ab_in)
    KZ_in = coef_Z_exact(T, At_in)

    # 2. Outer ramp comps check (U = 9/100, Fa_*_base, Fb_*_base)
    At_out = eval_At_exact(build_At(Fraction(9, 100)), numu["Fa_base"], numu["Fb_base"], M1q)
    Ab_out = {k: d.get((), Fraction(0)) for k, d in At_out.items()}
    C_out = coef_arrays_exact(T, Ab_out)
    KZ_out = coef_Z_exact(T, At_out)

    checks = []
    failures = []

    def check_table(scope, lean_name, exact_map):
        assert lean_name in (inner_comps if scope == "inner" else outer_comps), f"Missing {lean_name}"
        pairs = (inner_comps if scope == "inner" else outer_comps)[lean_name]
        lean_ms = sorted(m for m, _, _ in pairs)
        exact_ms = sorted(m for m, v in exact_map.items() if v != 0)
        if lean_ms != exact_ms:
            failures.append(dict(scope=scope, name=lean_name, reason="m-key mismatch", lean_ms=lean_ms, exact_ms=exact_ms))
            return
        for m, lit_q, lit_s in pairs:
            ex_q = exact_map[m]
            ok = ex_q <= lit_q
            row = dict(
                scope=scope,
                name=lean_name,
                m=m,
                exact_q=qstr(ex_q),
                lit_str=lit_s,
                lit_q=qstr(lit_q),
                slack_q=qstr(lit_q - ex_q),
                ok=ok,
            )
            checks.append(row)
            if not ok:
                failures.append(row)

    # Check every inner comps_Kraw_jk and comps_Kz_j_abc
    expected_inner = set()
    for j in range(3):
        for k in range(j + 2):
            nm = f"comps_Kraw_{j}{k}"
            expected_inner.add(nm)
            check_table("inner", nm, C_in[j][k])
        for key in sorted(KZ_in[j]):
            nm = f"comps_Kz_{j}_{''.join(str(x) for x in key)}"
            expected_inner.add(nm)
            check_table("inner", nm, KZ_in[j][key])
    assert set(inner_comps.keys()) == expected_inner, (set(inner_comps) ^ expected_inner)

    # Check every outer comps_Ko_jk and comps_Kzo_j_abc
    expected_outer = set()
    for j in range(3):
        for k in range(j + 2):
            nm = f"comps_Ko_{j}{k}"
            expected_outer.add(nm)
            check_table("outer", nm, C_out[j][k])
        for key in sorted(KZ_out[j]):
            nm = f"comps_Kzo_{j}_{''.join(str(x) for x in key)}"
            expected_outer.add(nm)
            check_table("outer", nm, KZ_out[j][key])
    assert set(outer_comps.keys()) == expected_outer, (set(outer_comps) ^ expected_outer)

    # Check every comps_Ko_* / comps_Kzo_* referenced in PUOuterDefs.coefRhs is covered
    referenced_in_puod = set(re.findall(r"comps_K\w+", puod_src))
    assert referenced_in_puod == expected_outer, (referenced_in_puod ^ expected_outer)

    # 3. Outer foot & W33 exact check
    chip_hi = ceil_dec12(Fraction(15, 8) / numu["ell1_lo"])
    fw_out = {}
    w33_out = {}
    for j in range(3):
        items_j = classify_exact(T, j, M0zq, M1zq, At_out, numu["Gam"])
        fw_out[j], w33_out[j] = outer_foot_exact(items_j, Fraction(15, 100), M1q, numu["kap"], chip_hi)

    assert fw_out[0] == 0, fw_out[0]
    assert w33_out[0] == 0 and w33_out[1] == 0, (w33_out[0], w33_out[1])

    foot_checks = []
    for nm, exact_val in (
        ("lit_footw_out_1", fw_out[1]),
        ("lit_footw_out_2", fw_out[2]),
        ("lit_W33_out_2", w33_out[2]),
    ):
        lit_q, lit_s = outer_lits[nm]
        ok = exact_val <= lit_q
        row = dict(name=nm, exact_q=qstr(exact_val), lit_str=lit_s, lit_q=qstr(lit_q), slack_q=qstr(lit_q - exact_val), ok=ok)
        foot_checks.append(row)
        if not ok:
            failures.append(row)

    out_obj = {
        "gate": "LU_GK",
        "arithmetic": "exact fractions.Fraction only",
        "inputs": {
            "tables_exact_sha256": sha256_file(args.tables),
            "NumUHair_sha256": sha256_file(nuh_path),
            "NumUHairComps_sha256": sha256_file(nuhc_path),
            "NumUOuter_sha256": sha256_file(nuo_path),
            "PUOuterDefs_sha256": sha256_file(puod_path),
            "M2_gk_coeff_list_sha256": sha256_file(m2_gk_path),
        },
        "m2_checks": m2_gk["checks"],
        "counts": {
            "inner_comps_lists": len(inner_comps),
            "outer_comps_lists": len(outer_comps),
            "total_comp_entries_checked": len(checks),
            "outer_foot_and_w33_checked": len(foot_checks),
            "discrepancies": len(failures),
        },
        "structural_zeros": {
            "footw_out_0_is_zero": fw_out[0] == 0,
            "W33_out_0_is_zero": w33_out[0] == 0,
            "W33_out_1_is_zero": w33_out[1] == 0,
            "puouterdefs_keys_match": referenced_in_puod == expected_outer,
        },
        "foot_and_w33_checks": foot_checks,
        "comp_checks": checks,
        "failures": failures,
        "verdict": "PASS" if not failures else "FAIL",
    }

    os.makedirs(os.path.dirname(args.out), exist_ok=True)
    tmp = args.out + ".tmp"
    with open(tmp, "w", encoding="utf-8") as f:
        json.dump(out_obj, f, indent=2, sort_keys=True)
        f.write("\n")
    os.replace(tmp, args.out)
    print(
        f"LU_GK {out_obj['verdict']}: inner={len(inner_comps)} outer={len(outer_comps)} "
        f"entries={len(checks)} foot={len(foot_checks)} discrepancies={len(failures)}"
    )
    sys.exit(0 if not failures else 1)


if __name__ == "__main__":
    main()
