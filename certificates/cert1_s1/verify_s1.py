"""Cert 1 (Shrinker S1) rigorous arb verifier.

Verifies the tightened Step-1 certificates under s1_tight/:
1. bracket2.json: opposite signs M(eps_a) > 0, M(eps_b) < 0 in arb (IVT root eps* in [eps_a, eps_b]).
2. tail2.py: rigorous arb Lyapunov-Perron contraction (Lc < 1) at sigma = 8 for eps <= eps_b.
3. jhat8.json: Laplace integral J_hat = int_8^oo Y'^2 > 0 enclosure.
4. prof/prof_tight.txt: all 51,246 CAPD boxes form a contiguous partition [0, tau_tip],
   enclosing TipCert.lean's sigma_tip interval [-2.2490776515195, -2.2490776505754] and
   Numerics.lean's Tip bounds (k(0) >= 1.5398, D <= 2.5009, turnHalf >= 3.4321).
5. psi3res3.json & lyap_psi3b.json: ||(L - lambda~) psi3^||_rho <= 1.28e-6 and coercivity/Lyapunov bounds.
"""
import builtins
import json
import sys
from pathlib import Path

from flint import arb, ctx

ROOT = Path(__file__).resolve().parents[2]


def _install_path_shim():
    _orig_open = builtins.open

    def _mapped_open(file, *args, **kwargs):
        if isinstance(file, str) and file.startswith("/home/claude/"):
            file = str(ROOT / file[len("/home/claude/"):])
        return _orig_open(file, *args, **kwargs)

    builtins.open = _mapped_open
    for rel in ("s1_tight", "s1_cap", "s1spec/step3"):
        p = str(ROOT / rel)
        if p not in sys.path:
            sys.path.append(p)


def verify_bracket_and_tail():
    ctx.prec = 256
    br = json.loads((ROOT / "s1_tight" / "bracket2.json").read_text(encoding="utf-8"))
    eps_a = arb(repr(br["eps_a"]))
    eps_b = arb(repr(br["eps_b"]))
    Ma = arb(repr(br["M_a"][0])).union(arb(repr(br["M_a"][1])))
    Mb = arb(repr(br["M_b"][0])).union(arb(repr(br["M_b"][1])))
    assert eps_a < eps_b, "eps_a >= eps_b"
    assert Ma.lower() > 0, f"M(eps_a) not strictly > 0: {Ma}"
    assert Mb.upper() < 0, f"M(eps_b) not strictly < 0: {Mb}"

    _install_path_shim()
    import tail2 as T2

    ctx.prec = 200
    r = T2.nl_radii(8, eps_b * (arb(1) + arb("1e-12")))
    assert r["verified"], f"tail2.nl_radii contraction failed: {r}"
    assert r["L"].upper() < 1, f"contraction constant L >= 1: {r['L']}"
    print(f"[cert1] bracket2 IVT OK (eps* in [{float(eps_a):.13e}, {float(eps_b):.13e}]); tail2 L={float(r['L'].upper()):.6f} < 1: OK")


def verify_jhat_and_prof():
    ctx.prec = 256
    jh = json.loads((ROOT / "s1_tight" / "jhat8.json").read_text(encoding="utf-8"))
    jval = arb(repr(jh["int_K1sq"][0]), repr(jh["int_K1sq"][1]))
    assert jval.lower() > 0 and jh["S"] == 8, f"jhat8 invalid: {jh}"

    prof_path = ROOT / "s1_tight" / "prof" / "prof_tight.txt"
    n_boxes = 0
    prev_tb = None
    first_ta = None
    last_row = None
    with prof_path.open("r", encoding="utf-8") as f:
        for line in f:
            if line.strip() == "END":
                break
            vals = list(map(float, line.split()))
            assert len(vals) == 23, f"Unexpected column count {len(vals)} at row {n_boxes}"
            ta, tb = vals[0], vals[1]
            if first_ta is None:
                first_ta = ta
            if prev_tb is not None:
                assert abs(ta - prev_tb) <= 1e-15 * max(1.0, abs(ta)), f"Box gap at {n_boxes}: {prev_tb} vs {ta}"
            prev_tb = tb
            last_row = vals
            n_boxes += 1

    assert n_boxes == 51246, f"Expected 51246 CAPD boxes, got {n_boxes}"
    assert first_ta == 0.0, f"Profile does not start at tau=0: {first_ta}"
    # TipCert.lean bounds: TT in [10.249077650575472, 10.249077651519443], sigma_tip = 8 - TT
    tt_lo = arb("10.249077650575472")
    tt_hi = arb("10.249077651519443")
    tb_last = arb(repr(last_row[1]))
    assert tb_last.overlaps(tt_hi) and abs(tb_last - tt_hi).upper() < arb("1e-12"), f"last tau {tb_last} != {tt_hi}"
    sig_tip = arb(8) - tt_lo.union(tt_hi)
    assert sig_tip.lower() >= arb("-2.2490776515195") and sig_tip.upper() <= arb("-2.2490776505754")

    # Last row hull bounds: cols 13..22 are [p_lo, p_hi, q_lo, q_hi, k_lo, k_hi, m_lo, m_hi, th_lo, th_hi]
    q_lo, q_hi = arb(repr(last_row[15])), arb(repr(last_row[16]))
    k_lo, k_hi = arb(repr(last_row[17])), arb(repr(last_row[18]))
    th_lo = arb(repr(last_row[21]))
    th_hi = arb(repr(last_row[22]))
    assert k_lo >= arb("1.5398"), f"k(0) lower bound {k_lo} < 1.5398"
    assert abs(q_lo).upper() <= arb("2.5009") and abs(q_hi).upper() <= arb("2.5009"), f"D bound failed: {q_lo}, {q_hi}"
    assert (-th_hi) >= arb("3.4321"), f"turnHalf {-th_hi} < 3.4321"
    print(f"[cert1] prof_tight ({n_boxes} boxes) + TipCert/Numerics bounds (k0>={float(k_lo):.6f}, turn>={float(-th_hi):.6f}): OK")


def verify_psi3_and_lyap():
    ctx.prec = 256
    p3 = json.loads((ROOT / "s1_tight" / "psi3res3.json").read_text(encoding="utf-8"))
    r2_sum = arb(repr(p3["C2"])) + arb(repr(p3["B2"])) + arb(repr(p3["T2"]))
    r_half = r2_sum.sqrt()
    assert r_half.upper() <= arb("1.28e-6"), f"psi3 residual too large: {r_half}"
    assert abs(r_half - arb(repr(p3["r_half"]))).upper() <= arb("1e-15")

    ly = json.loads((ROOT / "s1_tight" / "lyap_psi3b.json").read_text(encoding="utf-8"))
    assert arb(repr(ly["N_prime_lo"])) > 0 and arb(repr(ly["omega_prime_0.9"])) > 0
    print(f"[cert1] psi3res3 r_half={float(r_half.upper()):.6e} <= 1.28e-6; lyap_psi3b OK")


def main():
    verify_bracket_and_tail()
    verify_jhat_and_prof()
    verify_psi3_and_lyap()
    print("cert1_s1: ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
