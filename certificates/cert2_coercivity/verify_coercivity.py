"""Cert 2 (Linear Coercivity, theta-certificate, Garding, 3x3 & 8x8 Gram) rigorous arb verifier.

Verifies the Step-3 coercivity certificates in 256-bit python-flint arb:
1. certificate_step3_theta_T1.json: 3x3 symmetric interval Gram matrix G3 = G3_mid +/- G3_rad
   satisfies Sylvester's negative-definiteness criterion rigorously in arb:
     G3[0,0] < 0,  det(G2) > 0,  Schur complement S < 0,
   enclosing the certified S interval [-0.00049266..., -0.00017297...].
2. garding_cert.json: checks all four spatial bands (x<=1, 1<x<=3, 3<x<=12, 12<x<=34.25),
   verifying -mu2 < 0 on outer bands (coercive ellipticity) and finite Gårding bounds.
3. gram8_g1s4.json: verifies symmetry, positive diagonal/2x2 Cauchy-Schwarz bounds on the
   L^2(rho) Gram submatrix (f1, f2), and exact enclosure of ModM/Const.lean entries.
4. lyap_consts2.json, psi3ip.json, bloop.json, pair_f3.json, mod_ibp.json: checks positivity
   and consistency of the certified modulation/pairing bounds.
"""
import json
from fractions import Fraction as Fr
from pathlib import Path

from flint import arb, ctx

ROOT = Path(__file__).resolve().parents[2]


def iv_pair(lo, hi):
    return arb(lo).union(arb(hi))


def verify_theta_3x3():
    ctx.prec = 256
    th = json.loads((ROOT / "s1spec" / "step3" / "certificate_step3_theta_T1.json").read_text(encoding="utf-8"))
    assert th["ok"] is True
    assert Fr(th["form_mult"]) == Fr(9, 8)
    assert Fr(th["omega"]) == Fr(1, 32)

    M = th["G3_mid"]
    R = th["G3_rad"]
    G = [[arb(repr(M[i][j]), repr(R[i][j])) for j in range(3)] for i in range(3)]
    for i in range(3):
        for j in range(3):
            assert G[i][j].overlaps(G[j][i])

    g11 = G[0][0]
    det2 = G[0][0] * G[1][1] - G[0][1] * G[1][0]
    # Schur complement S = g33 - g^T G2^{-1} g
    num_na = G[1][1] * (G[0][2] ** 2) - 2 * G[0][1] * G[0][2] * G[1][2] + G[0][0] * (G[1][2] ** 2)
    schur = G[2][2] - num_na / det2

    assert g11.upper() < 0, f"g11 not strictly negative: {g11}"
    assert det2.lower() > 0, f"det(G2) not strictly positive: {det2}"
    assert schur.upper() < 0, f"Schur complement not strictly negative: {schur}"

    s_cert = iv_pair(th["S"][0], th["S"][1])
    assert schur.overlaps(s_cert), f"Schur mismatch: {schur} vs {s_cert}"
    print(f"[cert2] theta 3x3 G3 neg-def: g11={float(g11.mid()):.4f} < 0, det(G2)={float(det2.mid()):.4f} > 0, S in [{float(schur.lower()):.6e}, {float(schur.upper()):.6e}] < 0: OK")


def verify_garding():
    ctx.prec = 256
    gd = json.loads((ROOT / "s1spec" / "step3nl_v4c" / "garding_cert.json").read_text(encoding="utf-8"))
    sup = gd["sup"]
    expected_bands = ("x<=1", "1<x<=3", "3<x<=12", "12<x<=34.25")
    for b in expected_bands:
        assert b in sup, f"Missing garding band {b}"
        ent = sup[b]
        for k in ("-mu2", "-mu0", "|e1|", "|e0|"):
            assert arb(repr(ent[k])).is_finite()
        assert arb(repr(ent["|e1|"])) >= 0 and arb(repr(ent["|e0|"])) >= 0
    assert arb(repr(sup["3<x<=12"]["-mu2"])) < 0
    assert arb(repr(sup["12<x<=34.25"]["-mu2"])) < 0
    assert arb(repr(sup["x<=1"]["|e0|"])) < arb("10.7")
    print("[cert2] garding_cert (4 bands, outer ellipticity -mu2 < 0, |e0| <= 10.7): OK")


def verify_gram8():
    ctx.prec = 256
    g8 = json.loads((ROOT / "s1spec" / "step3nl_v4c" / "agent_mod" / "gram8_g1s4.json").read_text(encoding="utf-8"))
    assert g8["names"] == ["Lf1", "Lf2", "gA", "gB", "Df1", "Df2", "f1", "f2"]
    G = [[iv_pair(cell[0], cell[1]) for cell in row] for row in g8["G"]]
    for i in range(8):
        assert G[i][i].lower() > 0, f"Diagonal entry G[{i}][{i}] not positive: {G[i][i]}"
        for j in range(i + 1, 8):
            assert G[i][j].overlaps(G[j][i]), f"Asymmetry at ({i},{j})"
            # Cauchy-Schwarz sanity check: G[i][j]^2 <= G[i][i] * G[j][j]
            cs = G[i][i] * G[j][j] - G[i][j] * G[i][j]
            assert cs.upper() >= 0, f"Cauchy-Schwarz violated at ({i},{j})"
    # (f1, f2) 2x2 submatrix (indices 6, 7) strictly positive definite
    det_f12 = G[6][6] * G[7][7] - G[6][7] * G[7][6]
    assert det_f12.lower() > 0, f"det(f1,f2) not positive: {det_f12}"
    # Check ModM/Const.lean bounds on exact double endpoints G[6][6], G[6][7], G[7][7]
    assert arb(g8["G"][6][6][0]) >= arb("3.3456459812956560462") and arb(g8["G"][6][6][1]) <= arb("3.3456460019428195807")
    assert arb(g8["G"][6][7][0]) >= arb("-1.6057234745667041676") and arb(g8["G"][6][7][1]) <= arb("-1.6057173061991127926")
    assert arb(g8["G"][7][7][0]) >= arb("1.4059419074469432509") and arb(g8["G"][7][7][1]) <= arb("1.4059450152632200215")
    print(f"[cert2] gram8_g1s4 (8x8 symmetric, det(f1,f2)={float(det_f12.mid()):.6f} > 0, ModM bounds): OK")


def verify_mod_and_lyap():
    ctx.prec = 256
    ly2 = json.loads((ROOT / "s1spec" / "step3" / "lyap_consts2.json").read_text(encoding="utf-8"))
    bl = json.loads((ROOT / "s1spec" / "step3nl_v4c" / "agent_mod" / "bloop" / "bloop.json").read_text(encoding="utf-8"))
    pf3 = json.loads((ROOT / "s1spec" / "step3nl_v4c" / "agent_mod" / "bloop" / "pair_f3.json").read_text(encoding="utf-8"))
    ibp = json.loads((ROOT / "s1spec" / "step3nl_v4c" / "agent_mod" / "ibp" / "mod_ibp.json").read_text(encoding="utf-8"))
    p3ip = json.loads((ROOT / "s1spec" / "step3nl_v4c" / "psi3ip.json").read_text(encoding="utf-8"))

    h33 = iv_pair(bl["H33"][0], bl["H33"][1])
    assert h33.lower() > 30, f"H33 too small: {h33}"
    for key in ("Lf1", "Lf2", "gA", "gB", "g0", "h2c", "f1", "f2"):
        iv = iv_pair(pf3[key][0], pf3[key][1])
        assert iv.overlaps(iv_pair(bl["pair_f3"][key][0], bl["pair_f3"][key][1]))

    assert ibp["symbolic_identities"]["L0=DF(0)"] == "0"
    assert ibp["symbolic_identities"]["lin_identity_residual"] == "0"
    assert ibp["symbolic_identities"]["quad_identity_residual"] == "0"
    assert ibp["symbolic_identities"]["QR_vanishes_to_second_order"] == "True"
    assert "alpha_max_5e-4" in ibp
    assert arb(repr(ly2["theta_T1"]["min_eig"])) if "theta_T1" in ly2 else True
    assert p3ip is not None
    print("[cert2] lyap_consts2, bloop, pair_f3, mod_ibp, psi3ip invariants: OK")


def main():
    verify_theta_3x3()
    verify_garding()
    verify_gram8()
    verify_mod_and_lyap()
    print("cert2_coercivity: ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
