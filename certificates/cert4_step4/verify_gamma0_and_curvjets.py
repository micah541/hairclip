"""Cert 4 (Step 4) rigorous 256-bit arb verifier:
1. Loads s1spec/step4/t2/gamma0_final.json and verifies at 256-bit arb precision:
   - L0 > 103.65
   - Opposite signs C(b2_lo) > 0 and C(b2_hi) < 0 at the certified closing interval endpoints
   - Krawczyk inclusion K(X) strictly inside int(X) on X = [b2_lo, b2_hi], proving a unique
     root b2* in [b2_lo, b2_hi]
2. Re-compiles the symbolic curvature-jet expressions of s1spec/step4/p2/curvjets.py and
   s1spec/step4/p2/t9h/win.py via certificates.arb_print.lambdify_arb (fixing missing
   _print_Rational / _print_Pow bugs) and verifies enclosure/agreement on test arb boxes.
"""
import json
import os
import sys
from pathlib import Path

import sympy as sp
from flint import arb, acb, arb_mat, ctx

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from certificates.arb_print import ArbPrinter, assert_no_raw_int_div, lambdify_arb


def _exp_i(phi, K):
    s, co = phi[0].sin_cos()
    e = [acb(co, s)]
    a = [acb(0, p) for p in phi]
    for k in range(1, K + 1):
        t = acb(0)
        for j in range(1, k + 1):
            t += j * a[j] * e[k - j]
        e.append(t / k)
    return e


def _mul(p, q, K):
    return [sum((p[i] * q[k - i] for i in range(k + 1)), acb(0)) for k in range(K + 1)]


def _jsin_series(j, c, K, fac):
    s, co = (arb(j) * c).sin_cos()
    out = []
    for k in range(K + 1):
        r = k % 4
        v = s if r == 0 else co if r == 1 else -s if r == 2 else -co
        out.append(v * arb(j ** k) / fac[k])
    return out


def _sin_series_from_trig(P, tr, c, K):
    A = P * tr
    out = []
    for k in range(K + 1):
        r = k % 4
        v = A[k, 0] if r == 0 else A[k, 1] if r == 1 else -A[k, 0] if r == 2 else -A[k, 1]
        out.append(v)
    out[0] = out[0] + c
    out[1] = out[1] + 1
    return out


def _eval_arc_taylor(xa, xb, cm, I, tr_cm, tr_I, P, K, fac, jj=None):
    phi = _sin_series_from_trig(P, tr_cm, cm, K)
    phiI = _sin_series_from_trig(P, tr_I, I, K)
    E = _exp_i(phi, K)
    EI = _exp_i(phiI, K)
    if jj is not None:
        E = _mul(E, [acb(v) for v in _jsin_series(jj, cm, K, fac)], K)
        EI = _mul(EI, [acb(v) for v in _jsin_series(jj, I, K, fac)], K)
    s = acb(0)
    for k in range(K):
        s += E[k] * (xb ** (k + 1) - xa ** (k + 1)) / (k + 1)
    return s + EI[K] * (xb ** (K + 1) - xa ** (K + 1)) / (K + 1)


def verify_gamma0():
    ctx.prec = 256
    gpath = ROOT / "s1spec" / "step4" / "t2" / "gamma0_final.json"
    G = json.loads(gpath.read_text(encoding="utf-8"))
    M = int(G["M"])
    JJ = int(G["j"])
    K = 24
    PI = arb.pi()
    FAC = [arb.fac_ui(k) for k in range(K + 2)]

    L0 = arb(float.fromhex(G["L0_hex"]))
    assert L0 > arb("103.65"), f"L0 <= 103.65: {L0}"

    b_base = [arb(float.fromhex(h)) for h in G["b_hex"]]
    assert len(b_base) == M
    man = int(G["b_j_center_exact"]["man"])
    exp = int(G["b_j_center_exact"]["exp"])
    b2_center = arb(man) * (arb(2) ** exp)

    b2_lo = arb("-1.00245655773267901818047079046973376427630764")
    b2_hi = arb("-1.00245655773267901818045451624389224631924883")
    assert b2_lo < b2_center < b2_hi, "b2_center not strictly inside [b2_lo, b2_hi]"
    X = b2_lo.union(b2_hi)

    nodes = [arb(float.fromhex(h)) for h in G["nodes_t"]]
    assert nodes[0] == 0 and nodes[-1] == 1

    def Pmat(b2_val):
        bs = list(b_base)
        bs[JJ - 1] = b2_val
        ent = []
        for k in range(K + 1):
            ent += [bs[n - 1] * arb(n ** k) / FAC[k] for n in range(1, M + 1)]
        return arb_mat(K + 1, M, ent)

    def trig(c):
        ent = []
        for n in range(1, M + 1):
            s, co = (arb(n) * c).sin_cos()
            ent += [s, co]
        return arb_mat(M, 2, ent)

    P_lo = Pmat(b2_lo)
    P_hi = Pmat(b2_hi)
    P_mid = Pmat(b2_center)
    P_box = Pmat(X)

    C_lo = arb(0)
    C_hi = arb(0)
    C_mid = arb(0)
    dC_mid = arb(0)
    dC_box = arb(0)

    for ta, tb in zip(nodes[:-1], nodes[1:]):
        a, b = PI * ta, PI * tb
        cm = ((a + b) / 2).mid()
        xa, xb = a - cm, b - cm
        I = a.union(b)
        tr_cm = trig(cm)
        tr_I = trig(I)

        C_lo += _eval_arc_taylor(xa, xb, cm, I, tr_cm, tr_I, P_lo, K, FAC).real
        C_hi += _eval_arc_taylor(xa, xb, cm, I, tr_cm, tr_I, P_hi, K, FAC).real
        C_mid += _eval_arc_taylor(xa, xb, cm, I, tr_cm, tr_I, P_mid, K, FAC).real
        dC_mid += -_eval_arc_taylor(xa, xb, cm, I, tr_cm, tr_I, P_mid, K, FAC, jj=JJ).imag
        dC_box += -_eval_arc_taylor(xa, xb, cm, I, tr_cm, tr_I, P_box, K, FAC, jj=JJ).imag

    assert C_lo.lower() > 0, f"Expected C(b2_lo) > 0, got {C_lo}"
    assert C_hi.upper() < 0, f"Expected C(b2_hi) < 0, got {C_hi}"
    assert C_mid.overlaps(arb(0)), f"Expected C(b2_center) to overlap 0, got {C_mid}"

    cp = dC_mid.mid()
    Kr = b2_center - C_mid / cp + (1 - dC_box / cp) * (X - b2_center)
    krawczyk_ok = bool(Kr.lower() > X.lower() and Kr.upper() < X.upper())
    contr = float((1 - dC_box / cp).abs_upper())
    assert krawczyk_ok, f"Krawczyk inclusion failed: K={Kr}, X={X}"
    assert contr < 1e-10, f"Contraction too large: {contr}"

    print(f"[gamma0] L0 = {float(L0):.12f} > 103.65: OK")
    print(f"[gamma0] C(b2_lo) = {C_lo.str(8)} > 0, C(b2_hi) = {C_hi.str(8)} < 0: OK")
    print(f"[gamma0] Krawczyk K(X) subset int(X), contr = {contr:.3e}: OK")

    return {
        "L0": float(L0),
        "L0_gt_103_65": bool(L0 > arb("103.65")),
        "b2_lo": str(b2_lo.str(45, radius=False)),
        "b2_hi": str(b2_hi.str(45, radius=False)),
        "C_b2_lo": C_lo.str(12),
        "C_b2_hi": C_hi.str(12),
        "C_b2_center": C_mid.str(12),
        "dC_box": dC_box.str(12),
        "krawczyk_contraction": contr,
        "krawczyk_strict_inclusion": krawczyk_ok,
    }


def verify_curvjets():
    ctx.prec = 256
    p2_dir = str(ROOT / "s1spec" / "step4" / "p2")
    if p2_dir not in sys.path:
        sys.path.insert(0, p2_dir)
    import curvjets as CJ

    args = list(CJ.KS) + list(CJ.ES)
    exprs = [CJ._sub(ex) for ex in CJ._Ks] + [sp.diff(CJ._sub(CJ._Ks[3]), CJ.ES[5])]
    for ex in exprs:
        assert_no_raw_int_div(ArbPrinter().doprint(ex))
    FK_arb = [lambdify_arb(args, ex) for ex in exprs[:4]]
    FA_arb = lambdify_arb(args, exprs[4])

    # Test on representative curvature/normal-graph arb boxes
    test_cases = [
        (
            [arb("1.53", "1e-6"), arb("0.0", "1e-4"), arb("-0.3", "1e-4"), arb("0.0", "1e-4"), arb("0.0", "1e-4")],
            [arb("0.0", "1e-6"), arb("0.0", "1e-6"), arb("0.0", "1e-6"), arb("0.0", "1e-5"), arb("0.0", "1e-4"), arb("0.0", "1e-3")],
        ),
        (
            [arb("0.02", "1e-4"), arb("-0.005", "1e-5"), arb("0.001", "1e-5"), arb("-0.0002", "1e-6"), arb("0.0", "1e-6")],
            [arb("0.0", "5e-4"), arb("0.0", "5e-4"), arb("0.0", "5e-4"), arb("0.0", "5e-4"), arb("0.0", "5e-4"), arb("0.0", "5e-4")],
        ),
    ]
    max_rel_diff = 0.0
    for kb, eb in test_cases:
        for j in range(4):
            v_new = FK_arb[j](*kb, *eb)
            v_orig = CJ.FK[j](*kb, *eb)
            assert v_new.overlaps(v_orig), f"curvjets FK[{j}] mismatch: {v_new} vs {v_orig}"
            rel = float(abs(v_new - v_orig).upper() / max(abs(v_new).upper(), arb(1)))
            max_rel_diff = max(max_rel_diff, rel)
        a_new = FA_arb(*kb, *eb)
        a_orig = CJ.FA(*kb, *eb)
        assert a_new.overlaps(a_orig), f"curvjets FA mismatch: {a_new} vs {a_orig}"
    print(f"[curvjets] lambdify_arb verified against curvjets.py (max rel diff {max_rel_diff:.3e}): OK")
    return {"checked_functions": 5, "max_rel_diff": max_rel_diff, "ok": True}


def verify_win_Df():
    ctx.prec = 256
    # Build exact symbolic Df from s1spec/step4/p2/t9h/win.py lines 22-30
    yv, ph, lm = sp.symbols("y phi lam")
    kk = sp.symbols("k0:5")

    def ddx(e):
        out = sp.diff(e, yv) * sp.cos(ph) / lm + sp.diff(e, ph) * kk[0]
        return out + sum(sp.diff(e, kk[i]) * kk[i + 1] for i in range(4))

    r_ = lm * yv / sp.cos(ph)
    Df = [sp.tan(ph)]
    for _ in range(4):
        Df.append(sp.simplify(r_ * ddx(Df[-1])))

    args = (yv, ph, lm, kk[0], kk[1], kk[2], kk[3])
    for ex in Df:
        assert_no_raw_int_div(ArbPrinter().doprint(ex))
    fDf_arb = [lambdify_arb(args, ex) for ex in Df]

    # Original win.py lambdify setup (for comparison on test boxes)
    mods_orig = [{"cos": lambda a: a.cos(), "sin": lambda a: a.sin(), "tan": lambda a: a.tan(), "sec": lambda a: 1 / a.cos()}, "math"]
    fDf_orig = [sp.lambdify(args, ex, modules=mods_orig) for ex in Df]

    test_boxes = [
        (arb("50.25", "0.25"), arb("0.01", "0.005"), arb("6.74e-5", "1e-9"), arb("1e-4", "1e-6"), arb("-2e-6", "1e-8"), arb("5e-8", "1e-10"), arb("-1e-9", "1e-11")),
        (arb("200.0", "0.5"), arb("-0.02", "0.005"), arb("6.74e-5", "1e-9"), arb("2e-5", "1e-7"), arb("-1e-7", "1e-9"), arb("2e-9", "1e-11"), arb("-5e-11", "1e-12")),
    ]
    max_rel_diff = 0.0
    for box in test_boxes:
        for j in range(5):
            v_new = fDf_arb[j](*box)
            v_orig = fDf_orig[j](*box)
            assert v_new.overlaps(v_orig), f"win Df[{j}] mismatch: {v_new} vs {v_orig}"
            rel = float(abs(v_new - v_orig).upper() / max(abs(v_new).upper(), arb(1)))
            max_rel_diff = max(max_rel_diff, rel)
    print(f"[win.py] lambdify_arb Df[0..4] verified (max rel diff {max_rel_diff:.3e}): OK")
    return {"checked_functions": 5, "max_rel_diff": max_rel_diff, "ok": True}


def main():
    import argparse
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", default=None, help="Optional path to write JSON report")
    args = ap.parse_args()
    res = {
        "prec": 256,
        "gamma0": verify_gamma0(),
        "curvjets": verify_curvjets(),
        "win_Df": verify_win_Df(),
    }
    if args.out:
        Path(args.out).write_text(json.dumps(res, indent=1) + "\n", encoding="utf-8")
        print(f"Wrote {args.out}")


if __name__ == "__main__":
    main()
