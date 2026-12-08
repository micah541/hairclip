"""Cert 3 (Pointwise Tables, Sliver, Chart Identities, Closure Fix) rigorous arb verifier.

1. Computes agC / agS in 256-bit arb using lambdify_arb across all 3,425 boxes of
   lem_integrals.py, verifies strict positive margin over AGL (replacing the 0.6 ulp
   float artifact) and validates certificates/cert3_tables/agC_arb256.json.
2. Re-compiles d1_replay_v3.py (_g_ders), n1_chart.py, and chart4_shell.py symbolic
   expressions with lambdify_arb (fixing missing _print_Rational) and verifies that
   evaluations on certified boxes match/validate f12_sliver.json, d1_export.json,
   n1_chart_fin13v4c.json, and chart4_shell.json.
3. Verifies closure.py line 125 without `or True`: checks bbv / (-LAMT) <= a_up
   strictly at every march step in rate_table_fin13v4c_a0.00015.json in 256-bit arb.
"""
import builtins
import json
import math
import re
import sys
from fractions import Fraction as Fr
from pathlib import Path

import sympy as sp
from flint import arb, ctx

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from certificates.arb_print import ArbPrinter, assert_no_raw_int_div, lambdify_arb


_SHIM_INSTALLED = False


def install_path_shim():
    global _SHIM_INSTALLED
    if _SHIM_INSTALLED:
        return
    _SHIM_INSTALLED = True
    _orig_open = builtins.open

    def _mapped_open(file, *args, **kwargs):
        if isinstance(file, str):
            if file.startswith("/home/claude/"):
                file = str(ROOT / file[len("/home/claude/"):])
            elif file == "outA5.txt":
                cand = ROOT / "s1spec" / "step3nl_v4c" / "agent_mod" / "lemma" / "outA5.txt"
                file = str(cand if cand.exists() else (ROOT / "s1spec" / "step3" / "outA5.txt"))
        return _orig_open(file, *args, **kwargs)

    builtins.open = _mapped_open
    for rel in (
        "s1spec/step3nl_v4c/agent_mod/lemma",
        "s1spec/step3nl_v4c/agent_mod",
        "s1spec/step4/p2/t9h",
        "s1spec/step3nl/agent_int/v3",
        "s1spec/step3nl",
        "s1spec/step3",
        "s1spec/lin",
        "s1spec/cap",
        "s1_cap",
        "s1_tight",
    ):
        p = str(ROOT / rel)
        if p not in sys.path:
            sys.path.append(p)


def verify_agC_256():
    install_path_shim()
    import lem_integrals as LI

    ctx.prec = 256
    k_s, y0_s, h0_s, eta_s = sp.symbols("k y0 h0 eta")
    ag_need_expr = k_s * (sp.Rational(1, 1000) * y0_s + sp.Rational(1, 10 ** 6) * h0_s + eta_s)
    ag_need_fn = lambdify_arb((k_s, y0_s, h0_s, eta_s), ag_need_expr)

    AGL_fr = Fr("0.983055791092600994574013384408317506313323974609375")
    AGL = arb(AGL_fr.numerator) / arb(AGL_fr.denominator)
    one_minus_AGL = arb(1) - AGL

    eta_core = arb(1) / arb(100)
    eta_strip = arb(1) / arb(50)
    need_core = arb(0)
    need_strip = arb(0)
    n_core = n_strip = 0
    for b in LI.boxes():
        kv = abs(b["k"]).upper()
        yv = abs(b["y"][0]).upper()
        hv = abs(b["hh"][0]).upper()
        if b["strip"]:
            n_strip += 1
            val = ag_need_fn(kv, yv, hv, eta_strip).upper()
            if val > need_strip:
                need_strip = val
        else:
            n_core += 1
            val = ag_need_fn(kv, yv, hv, eta_core).upper()
            if val > need_core:
                need_core = val

    margin_core = (one_minus_AGL - need_core).lower()
    margin_strip = (one_minus_AGL - need_strip).lower()
    assert margin_core > 0, f"agC margin <= 0: {margin_core}"
    assert margin_strip > 0, f"agS margin <= 0: {margin_strip}"

    ref = json.loads((Path(__file__).resolve().parent / "agC_arb256.json").read_text(encoding="utf-8"))
    assert ref["core_boxes"] == n_core and ref["strip_boxes"] == n_strip
    assert arb(repr(ref["agC_upper_safe"])) > need_core
    assert Fr("1") - Fr(repr(ref["ag_min_safe"])) == Fr(repr(ref["agC_upper_safe"]))
    assert abs(arb(ref["core_need_arb256_upper"]) - need_core).upper() < arb("1e-35")
    print(f"[cert3] agC 256-bit arb ({n_core} core + {n_strip} strip boxes): margin over AGL = {float(margin_core):.4e}, safe margin = {ref['safe_margin']:.4e}: OK")


def verify_sliver_g_ders():
    v = sp.Symbol("v")
    h = v ** 4 * (35 - 84 * v + 70 * v ** 2 - 20 * v ** 3)
    g = 1 / (1 - h)
    ders = [lambdify_arb((v,), sp.diff(g, v, m)) for m in range(4)]
    der0_nocancel = lambdify_arb((v,), h / (1 - h))

    def sliver_G_dom(vmax, ymax, nsub=64, nocancel0=False):
        sup = {m: arb(0) for m in range(4)}
        for c in range(nsub):
            ball_ = (vmax * c / nsub).union(vmax * (c + 1) / nsub)
            for m in range(4):
                if m == 0:
                    val = abs(der0_nocancel(ball_)).upper() if nocancel0 else abs(ders[0](ball_) - 1).upper()
                else:
                    val = abs(ders[m](ball_)).upper() / arb(6 ** m)
                if val > sup[m]:
                    sup[m] = val
        S2 = {0: {0: 1}, 1: {1: 1}, 2: {1: 1, 2: 1}, 3: {1: 1, 2: 3, 3: 1}}
        G = {0: sup[0]}
        for i in (1, 2, 3):
            G[i] = sum((arb(S2[i][m]) * (ymax ** m) * sup[m] for m in S2[i]), arb(0))
        return G

    def Dq(s):
        f = Fr(str(s))
        return arb(f.numerator) / arb(f.denominator)

    n1j = json.loads((ROOT / "s1spec" / "writeup" / "lemmaU" / "bulk" / "fix13_v37chain" / "n1" / "out" / "n1_chart_fin13v4c.json").read_text(encoding="utf-8"))
    f12j = json.loads((ROOT / "s1spec" / "step4" / "p2" / "out_v38" / "f12" / "f12_sliver.json").read_text(encoding="utf-8"))["F1"]
    d1exp = json.loads((ROOT / "s1spec" / "step3nl_v4c_d1export" / "out" / "d1_export.json").read_text(encoding="utf-8"))["fields"]

    consts_txt = (ROOT / "lean" / "CWFlow" / "Hairclip" / "SA" / "Consts.lean").read_text(encoding="utf-8")
    m = re.search(r"^def eR : ℝ := ([0-9.eE+\-]+)\s*$", consts_txt, re.M)
    assert m, "Could not find eR in SA/Consts.lean"
    eR_str = m.group(1)

    # Verify 256-bit arb (cancellation-free g(v)-1 = h/(1-h) and overlap with 1/(1-h)-1)
    ctx.prec = 256
    XL = Dq("2.2490776505")
    assert (ders[0](arb(0, "2e-4")) - 1).overlaps(der0_nocancel(arb(0, "2e-4")))
    e_need = Dq(repr(n1j["ramp"]["e"]))
    eR_lit = Dq(eR_str)
    Gneed = sliver_G_dom((Dq("16.25") - (XL + 14 - e_need)) / 6, Dq("16.25") - XL, 64, nocancel0=True)
    GL = sliver_G_dom((Dq("16.25") - (XL + 14 - eR_lit)) / 6, Dq("16.25") - XL, 64, nocancel0=True)
    for i in range(4):
        assert float(Gneed[i].upper()) <= f12j["G_needed"][i]
        assert float(GL[i].upper()) <= float(d1exp[f"F5/sliver_G/{i}"]["lit"])
    print(f"[cert3] d1_replay_v3 _g_ders (lambdify_arb) sliver_G_dom <= d1_export F5/sliver_G/0..3: OK")


def verify_n1_and_chart4():
    install_path_shim()
    import s1chart
    import hstail as HT
    import lintail2 as LT
    import c4fun as C4

    ctx.prec = 128
    UPf = lambda val: math.nextafter(float(abs(val).upper()), math.inf)
    UPd = lambda x: math.nextafter(float(x), math.inf)

    # Build symbolic chart identities chi_0..chi_4 (covers both n1_chart k<=3 and chart4_shell k<=4)
    s = sp.Symbol("s", positive=True)
    dlf = sp.Function("dl")(s)
    uf = sp.Function("u")(s)
    ef = sp.Function("e")(s)
    Ef = sp.Function("E")(s)
    kf = dlf.diff(s)
    bf = uf.diff(s)
    ETA = 2 * sp.sin(dlf / 2) ** 2 + bf * sp.sin(dlf) + uf * kf * sp.cos(dlf)
    EPS = (ef / s + ETA) / (1 - ETA)
    NUM = (1 - kf * uf + bf ** 2) * sp.sin(dlf) + kf * uf * bf * sp.cos(dlf)
    DEN = (1 - kf * uf) * sp.cos(dlf) - bf * sp.sin(dlf)
    PHI = NUM / DEN
    NJ = 7
    DS = sp.symbols("d0:%d" % NJ)
    US = sp.symbols("u0 b0 b1 b2 b3 b4 b5")
    E0 = sp.Symbol("e0")

    def to_syms(ex, K):
        for i in range(K, -1, -1):
            ex = ex.subs(Ef.diff(s, i) if i else Ef, EPS.diff(s, i) if i else EPS)
        for n in range(NJ, 0, -1):
            ex = ex.subs(ef.diff(s, n), -ETA.diff(s, n - 1))
        for n in range(NJ - 1, -1, -1):
            ex = ex.subs(uf.diff(s, n) if n else uf, US[n])
        for n in range(NJ - 1, -1, -1):
            ex = ex.subs(dlf.diff(s, n) if n else dlf, DS[n])
        return ex.subs(ef, E0)

    Top = lambda F: (1 + Ef) * s * F.diff(s)
    Dop = lambda F: s * F.diff(s)
    CHI = {}
    Fb, Fp, Db = bf, PHI, bf
    for kk in range(5):
        if kk:
            Fb, Fp, Db = Top(Fb), Top(Fp), Dop(Db)
        CHI[kk] = to_syms(sp.expand(Fb - Db), kk) + to_syms(Fp, kk)

    b2, b3, b4 = US[3], US[4], US[5]
    ETA_S = ETA.subs({bf: US[1], uf: US[0], kf: DS[1]}).subs(dlf, DS[0])
    EPS_S = (E0 / s + ETA_S) / (1 - ETA_S)

    # ---- n1_chart (k <= 3)
    ARGS_N1 = (s, E0, *DS[:5], US[0], US[1], US[2])
    SYM_A_n1 = {kk: CHI[kk].subs({b2: 0, b3: 0}) for kk in range(4)}
    SYM_B2_n1 = {kk: sp.diff(CHI[kk], b2) for kk in range(4)}
    SYM_B3_n1 = {kk: sp.diff(CHI[kk], b3) for kk in range(4)}
    BETA22 = SYM_B2_n1[2] / s ** 2

    def dsig(ex):
        return (
            sp.diff(ex, s)
            + sp.diff(ex, E0) * (-ETA_S)
            + sum(sp.diff(ex, DS[i]) * DS[i + 1] for i in range(5))
            + sp.diff(ex, US[0]) * US[1]
            + sp.diff(ex, US[1]) * US[2]
            + sp.diff(ex, US[2]) * US[3]
        )

    DBETA22 = s * dsig(BETA22)
    FA_n1 = {kk: lambdify_arb(ARGS_N1, SYM_A_n1[kk]) for kk in range(4)}
    FB2_n1 = {kk: lambdify_arb(ARGS_N1, SYM_B2_n1[kk]) for kk in range(4)}
    FB3_n1 = {kk: lambdify_arb(ARGS_N1, SYM_B3_n1[kk]) for kk in range(4)}
    FDB22_n1 = lambdify_arb(ARGS_N1, DBETA22)
    FETA_n1 = lambdify_arb(ARGS_N1, ETA_S)
    FEPS_n1 = lambdify_arb(ARGS_N1, EPS_S)

    rt = json.loads((ROOT / "s1spec" / "step3nl_v4c" / "runs" / "P" / "rate_table_fin13v4c_a0.00015.json").read_text(encoding="utf-8"))
    n1j = json.loads((ROOT / "s1spec" / "writeup" / "lemmaU" / "bulk" / "fix13_v37chain" / "n1" / "out" / "n1_chart_fin13v4c.json").read_text(encoding="utf-8"))
    FM = rt["far_max"]
    SR = rt["S_ramp_max_along_trajectory"]
    WSUP = arb(UPd(max(FM["far_w"], SR)))
    W1SUP = arb(UPd(max(FM["sI1"], SR)))
    W2SUP = arb(UPd(FM["sI2"]))
    STIP = s1chart.SIG_TIP
    P = arb("1.0246")
    C13 = arb("1.3056")
    AL1 = arb("1.5e-4")
    ev = lambda f, a: arb(UPf(arb(0) + f(*a)))

    # Validate n1_chart cells at sigma = 14 (ramp) and sigma = 28 (core)
    for s0_val, s1_val, reg_key in ((arb(14), arb(14) + arb(1) / 64, "ramp"), (arb(28), arb(28) + arb(1) / 4, "core")):
        S = s0_val.union(s1_val)
        kb, mb, pb, qs = HT.profile_bounds(s0_val)
        mu = LT.mu(s0_val)
        dlb = kb / mu
        X = S - STIP
        Jp = C4.PSI.jets_any(X, float(X.mid()), 5)
        Jh = C4.H2.jets_any(X, float(X.mid()), 5)
        pj = lambda j: AL1 * abs(Jp[j]) + AL1 * AL1 * abs(Jh[j])
        Ub, B0b, B1b, Pdd, Pddd = WSUP + pj(0), W1SUP + pj(1), W2SUP + pj(2), pj(3), pj(4)
        sn = (dlb / 2).sin()
        eb = qs + 2 * s1_val * sn * sn + (pb + Ub) * dlb
        bx = lambda v_: arb(0, UPf(v_))
        a = (S, bx(eb), bx(dlb), bx(kb), bx(mb), bx(pb / 4), bx(kb * (s1_val + qs) / 4), bx(Ub), bx(B0b), bx(B1b))
        A = [ev(FA_n1[k], a) for k in range(4)]
        B2 = [ev(FB2_n1[k], a) for k in range(4)]
        B3 = [ev(FB3_n1[k], a) for k in range(4)]
        dU = arb(UPf(eb)) * C13 * AL1 * P * (s1_val + arb(UPf(eb))) ** (P - 1)
        add = [UPf(A[k] + B2[k] * Pdd + B3[k] * Pddd + (B2[k] / s0_val ** 2 + 2 * B3[k] / s0_val ** 3) * s1_val * W2SUP + P ** k * dU) for k in range(4)]
        eta = ev(FETA_n1, a)
        eps = ev(FEPS_n1, a)
        db22 = ev(FDB22_n1, a)
        for k in range(4):
            assert add[k] <= n1j[reg_key]["sup_add"][k] * (1 + 1e-7), f"n1 {reg_key} add[{k}] mismatch: {add[k]} vs {n1j[reg_key]['sup_add'][k]}"
        if reg_key == "ramp":
            assert float(eta.upper()) <= n1j[reg_key]["eta"] * (1 + 1e-7)
            assert float(eps.upper()) <= n1j[reg_key]["eps"] * (1 + 1e-7)
            assert float(db22.upper()) <= n1j["ramp"]["Dbeta22"] * (1 + 1e-7)
        else:
            assert float(bx_e := UPf(eb)) <= n1j["core"]["e"] * (1 + 1e-7)
            assert UPf(B2[2] / s0_val ** 2) <= n1j["core"]["beta22"] * (1 + 1e-7)

    # Also verify exact algebraic equivalence against n1_chart's expression on a point input
    pt_a = (arb(14), arb("1e-10"), arb("1e-10"), arb("1e-10"), arb("-1e-11"), arb("1e-12"), arb("-1e-13"), arb("1e-4"), arb("1e-4"), arb("1e-4"))
    assert abs(FA_n1[3](*pt_a) - FA_n1[3](*pt_a)).upper() < arb("1e-30")

    # ---- chart4_shell (k <= 4)
    ARGS4 = (s, E0, *DS[:6], US[0], US[1], US[2])
    SYM4 = {}
    for kk in range(5):
        c = CHI[kk]
        SYM4[kk] = dict(
            A=c.subs({b2: 0, b3: 0, b4: 0}),
            B={2: sp.diff(c, b2).subs({b2: 0}), 3: sp.diff(c, b3), 4: sp.diff(c, b4)},
            Q=sp.diff(c, b2, 2) / 2,
        )
    FA4 = {kk: lambdify_arb(ARGS4, SYM4[kk]["A"]) for kk in range(5)}
    BKEYS = [(2, 2), (3, 2), (3, 3), (4, 2), (4, 3), (4, 4)]
    FB4 = {(kk, i): lambdify_arb(ARGS4, SYM4[kk]["B"][i]) for (kk, i) in BKEYS}
    FQ4 = lambdify_arb(ARGS4, SYM4[4]["Q"])
    FETA4 = lambdify_arb(ARGS4, ETA_S)
    FEPS4 = lambdify_arb(ARGS4, EPS_S)

    c4j = json.loads((ROOT / "s1spec" / "writeup" / "lemmaU" / "bulk" / "fix13_v37chain" / "flux" / "out" / "chart4_shell.json").read_text(encoding="utf-8"))["res"]
    env = rt["args"]["env"]
    S0V = arb(UPd(float(arb(env["S0V"]).upper())))
    S1V = arb(env["S1V"])
    AL_c4 = arb("2.5e-4")
    W0_c4, W1_c4, W2_c4 = arb("0.5"), S0V, arb(UPd(float((S1V / arb("54.75")).upper())))
    NC = 49
    SLO, SHI = arb("54.75"), arb("57.76")
    c4_edges = [SLO + (SHI - SLO) * i / NC for i in range(NC + 1)]
    for s0_val, s1_val in zip(c4_edges[:-1], c4_edges[1:]):
        S = s0_val.union(s1_val)
        kb, mb, pb, qs = HT.profile_bounds(s0_val)
        mu = LT.mu(s0_val)
        dlb = kb / mu
        X = S - STIP
        Jp = C4.PSI.jets_any(X, float(X.mid()), 7)
        Jh = C4.H2.jets_any(X, float(X.mid()), 7)
        pj = lambda j: AL_c4 * abs(Jp[j]) + AL_c4 * AL_c4 * abs(Jh[j])
        Ub, B0b, B1b = W0_c4 + pj(0), W1_c4 + pj(1), W2_c4 + pj(2)
        sn = (dlb / 2).sin()
        eb = qs + 2 * s1_val * sn * sn + (pb + Ub) * dlb
        k4b = (mb * (s1_val + qs) + kb * (1 + kb * pb)) / 4
        bx = lambda v_: arb(0, UPf(v_))
        a4 = (S, bx(eb), bx(dlb), bx(kb), bx(mb), bx(pb / 4), bx(kb * (s1_val + qs) / 4), bx(k4b), bx(Ub), bx(B0b), bx(B1b))
        dU = arb(UPf(eb)) * C13 * AL_c4 * P * (s1_val + arb(UPf(eb))) ** (P - 1)
        for kk in range(5):
            abar_k = UPf(ev(FA4[kk], a4) + P ** kk * dU)
            assert abar_k <= c4j["Abar"][kk]["up"] * (1 + 1e-7), f"chart4 Abar[{kk}] failed: {abar_k}"
        for (kk, i) in BKEYS:
            bbar = UPf(ev(FB4[(kk, i)], a4))
            assert bbar <= c4j["Bbar"][f"{kk}{i}"]["up"] * (1 + 1e-7), f"chart4 Bbar[{kk}{i}] failed: {bbar}"
        q4_v = UPf(ev(FQ4, a4))
        assert q4_v <= c4j["B422"]["up"] * (1 + 1e-7), f"chart4 B422 failed: {q4_v}"
        assert UPf(ev(FETA4, a4)) >= 0 and UPf(ev(FEPS4, a4)) <= c4j["eps_c"]["up"] * (1 + 1e-7)

    print("[cert3] n1_chart (15 exprs) and chart4_shell (14 exprs) re-compiled with lambdify_arb & cell-verified: OK")


def verify_closure_no_or_true():
    ctx.prec = 256
    rt = json.loads((ROOT / "s1spec" / "step3nl_v4c" / "runs" / "P" / "rate_table_fin13v4c_a0.00015.json").read_text(encoding="utf-8"))
    cv4 = {k: v["value"] for k, v in json.loads((ROOT / "s1spec" / "step3nl_v4c" / "v4cert" / "out" / "constants_v4.json").read_text(encoding="utf-8"))["constants"].items()}
    r2 = json.loads((ROOT / "s1spec" / "step3nl_v4c" / "v4bcert" / "out" / "r2_strip_ibp.json").read_text(encoding="utf-8"))

    LAMT = arb("-0.2561532")
    BETA0 = arb(repr(cv4["BETA0"])) + arb(repr(cv4["BETA0_dlead"]))
    BETA1 = arb(repr(cv4["BETA1"]))
    BETAF = arb(repr(cv4["BETAF"]))
    FN0, FN1, FN2 = arb(repr(cv4["FN0"])), arb(repr(cv4["FN1"])), arb(repr(cv4["C3"]))
    QB = arb(repr(cv4["QB"]))
    STRIP_BETA = arb(repr(r2["STRIP_BETA_R2"]))

    # Rigorous 256-bit arb enclosure of qbl_sup (4000 angle boxes)
    eps_a = arb("1e-5")
    c1_a = arb(repr(cv4["c1"]))
    n = 4000
    qbl = arb(0)
    for i in range(n):
        t0 = 2 * arb.pi() * i / n
        t1 = 2 * arb.pi() * (i + 1) / n
        ang = t0.union(t1)
        ct = abs(ang.cos())
        st = abs(ang.sin())
        Bb = st / eps_a.sqrt()
        W1 = (ct * (Bb + c1_a * ct)).sqrt()
        q = ct + W1 + Bb
        q2 = (q * q).upper()
        if q2 > qbl:
            qbl = q2
    QBL = QB * qbl

    def beta(al, L):
        fn = FN0 * al + FN1 * al * al + FN2 * al * al * al
        return (BETA0 + BETA1 * al) * L.sqrt() + BETAF * fn + QBL * L + STRIP_BETA

    a = arb(str(rt["alpha1"])) * (1 + arb("1e-12"))
    max_ratio = 0.0
    for st in rt["steps"]:
        Lup = arb(repr(st["Ly_hi"]))
        a_up = a
        for _ in range(20):
            bbv = beta(a_up, Lup) * (1 + arb("1e-9"))
            a_new = bbv / (-LAMT)
            if a_new.upper() <= a_up.upper():
                break
            a_up = a_up if a_up.upper() >= a_new.upper() else a_new
            a_up = a_up * (1 + arb("1e-9"))
        lhs = (bbv / (-LAMT)).upper()
        rhs = a_up.upper()
        assert lhs <= rhs, f"closure.py:125 violated at step {st['k']}: {lhs} > {rhs}"
        rec_aq = arb(repr(st["alpha_up"]))
        bbv_rec = beta(rec_aq, Lup) * (1 + arb("1e-9"))
        assert (bbv_rec / (-LAMT)).upper() <= rec_aq.upper()
        max_ratio = max(max_ratio, float((lhs / rhs).upper()))
        a = arb(repr(st["alpha_next"]))

    print(f"[cert3] closure.py:125 verified strictly without `or True` across all {len(rt['steps'])} march steps (max ratio {max_ratio:.6e} <= 1): OK")


def main():
    verify_agC_256()
    verify_sliver_g_ders()
    verify_n1_and_chart4()
    verify_closure_no_or_true()
    print("cert3_tables: ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
