#!/usr/bin/env python3
"""D5A Unit U0b: Exact Lean-shaped rational replay gate for Z3D.ZoneIIICore.

Pure Python stdlib (fractions.Fraction, math.isqrt, json, hashlib) -- NO arb/flint, NO float
uncertainty in pass/fail decisions. Every transcendental step corresponds 1-to-1 to a closed
Lean lemma provable via norm_num / decide +kernel / Mathlib:

  * sqrt_up(x, digits):      smallest q = m/10^d with x <= q^2        (H6.sqrt_le_q)
  * sqrt_dn(x, digits):      largest  q = m/10^d with q^2 <= x        (Real.le_sqrt)
  * rpow_p_up(y, digits):    y^p <= y * q from y^123 <= q^5000        (Zone3V2.rpow_pExp_le_of)
  * log_up(x, digits, n):    ln x <= q from x <= sum_{k<n} q^k/k!     (Real.sum_le_exp_of_nonneg)
  * log_dn_3_2(...):         q <= ln(3/2) via Real.exp_bound          (Zone3V2.ell1_ge pattern)
  * tanAdd_up(s, d, mode):   mode='H6'   -> (s + d)/(1 - d^2/2 - s*d) (H6.tanAdd_bounds)
                             mode='sharp'-> tu = d/(1 - d^2/2), (s + tu)/(1 - s*tu)

Checks the matrix:
  variants:  R1 (repo H6 devC/devF + EndFace C0)
             R2 (exact LemmaO NumbersCone/Far + EndFace C0)
             R2_sharpC0 (exact LemmaO NumbersCone/Far + tightened EndFace C0 arithmetic)
  tan_mode:  'H6', 'sharp'
  ell_mode:  '0.40546', 'sharp'
  eps:       0, 1e-5

Evaluates all 4 ZoneIIICore fields against current repo literals:
  - boxIII:    LemmaU/Spec.lean (0.10032, 0.42016, 0.014306)
  - boxOutIII: Z3D/Box.lean     (2/5, 9/10)
  - ramp N2:   LemmaU/Spec.lean (8.289e-5, 0.1016, 1.35806, 25350), incl. H_F2 for k=3
  - intIII R6: LN.nIIIneed2     (0.0714437695114328, 0.3270637312032902, 3.0444130630658200)
"""
from fractions import Fraction as F
import hashlib
import json
import math
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
U0B_DIR = os.path.dirname(HERE)
OUT_DIR = os.path.join(U0B_DIR, 'out')
os.makedirs(OUT_DIR, exist_ok=True)

REPO_ROOT = os.path.abspath(os.path.join(U0B_DIR, '..', '..', '..', '..', '..'))
LEMMA_R_PATH = os.path.join(REPO_ROOT, 's1spec', 'writeup', 'lemmaO_v32', 'lemmaR_consts.json')
D5A_JSON_PATH = os.path.join(REPO_ROOT, 's1spec', 'writeup', 'lean_wp', 'TAKEOVER', 'D5A', 'gate', 'out', 'd5a_gate.json')
D5A_R6_PATH = os.path.join(REPO_ROOT, 's1spec', 'writeup', 'lean_wp', 'TAKEOVER', 'D5A', 'gate', 'out', 'd5a_gate_r6_R1_4.json')


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, 'rb') as fp:
        for chunk in iter(lambda: fp.read(65536), b''):
            h.update(chunk)
    return h.hexdigest()


# ---------------------------------------------------------------------------
# Exact Lean-shaped rational primitives
# ---------------------------------------------------------------------------

def ceil_dec(x, digits=9):
    S = 10 ** digits
    n, d = x.numerator, x.denominator
    m = (n * S + d - 1) // d
    q = F(m, S)
    assert q >= x
    return q


def sqrt_up(x, digits=9):
    assert x >= 0
    if x == 0:
        return F(0)
    S = 10 ** digits
    n, d = x.numerator, x.denominator
    num = n * S * S
    m = math.isqrt(num // d)
    while m * m * d < num:
        m += 1
    while m > 0 and (m - 1) * (m - 1) * d >= num:
        m -= 1
    q = F(m, S)
    assert q >= 0 and q * q >= x
    return q


def sqrt_dn(x, digits=9):
    assert x >= 0
    if x == 0:
        return F(0)
    S = 10 ** digits
    n, d = x.numerator, x.denominator
    m = math.isqrt((n * S * S) // d)
    q = F(m, S)
    assert q >= 0 and q * q <= x
    return q


_RPOW_CACHE = {}


def rpow_p_up(y, digits=7):
    """Exact Lean-shaped bound y^p <= y * q from y^123 <= q^5000 (p = 5123/5000)."""
    assert y > 0
    key = (y, digits)
    if key in _RPOW_CACHE:
        return _RPOW_CACHE[key]
    S = 10 ** digits
    n, d = y.numerator, y.denominator
    lhs = pow(n, 123) * pow(S, 5000)
    d123 = pow(d, 123)
    m = max(1, math.ceil((float(y) ** (123.0 / 5000.0)) * S))
    while pow(m, 5000) * d123 < lhs:
        m += 1
    q = F(m, S)
    assert pow(n, 123) * pow(S, 5000) <= pow(m, 5000) * d123
    res = y * q
    _RPOW_CACHE[key] = res
    return res


def taylor_exp(q, n_terms):
    tot = F(1)
    term = F(1)
    for k in range(1, n_terms):
        term = term * q / k
        tot += term
    return tot


def log_up(x, digits=8, n_terms=14):
    """Exact bound ln(x) <= q for x >= 1 via sum_{k < n_terms} q^k/k! >= x (Mathlib sum_le_exp_of_nonneg)."""
    assert x >= 1
    if x == 1:
        return F(0)
    S = 10 ** digits
    m = max(0, math.ceil(math.log(float(x)) * S) - 2)
    while taylor_exp(F(m, S), n_terms) < x:
        m += 1
    while m > 0 and taylor_exp(F(m - 1, S), n_terms) >= x:
        m -= 1
    q = F(m, S)
    assert q >= 0 and taylor_exp(q, n_terms) >= x
    return q


def log_dn_3_2(ell_mode='0.40546'):
    """Verified lower bound on ln(3/2) via Real.exp_bound."""
    if ell_mode == '0.40546':
        q = F('0.40546')
        n = 10
    elif ell_mode == 'sharp':
        q = F('0.4054651')
        n = 12
    else:
        raise ValueError(ell_mode)
    assert 0 <= q <= 1
    # Real.exp_bound: |exp q - sum_{k<n} q^k/k!| <= |q|^n * (n+1) / (n! * n)
    rem = (q ** n) * (n + 1) / (math.factorial(n) * n)
    ub = taylor_exp(q, n) + rem
    assert ub <= F(3, 2), f'exp({q}) upper bound {float(ub)} > 1.5'
    return q


def tanAdd_up(s, d, mode='sharp'):
    """Upper bound on tan(arctan s + d) for s >= 0, 0 <= d <= 1."""
    assert s >= 0 and 0 <= d <= 1
    if mode == 'H6':
        den = 1 - d * d / 2 - s * d
        assert den > 0
        return (s + d) / den
    elif mode == 'sharp':
        c_dn = 1 - d * d / 2
        assert c_dn > 0
        tu = d / c_dn
        den = 1 - s * tu
        assert den > 0
        return (s + tu) / den
    else:
        raise ValueError(mode)


def rpow_3_2_up(x, digits=9):
    """Upper bound on x^(3/2) = x * sqrt(x) for x >= 0."""
    return x * sqrt_up(x, digits)


def rpow_1_4_up(x, digits=9):
    """Upper bound on x^(1/4) = sqrt(sqrt(x)) for x >= 0."""
    return sqrt_up(sqrt_up(x, digits), digits)


# ---------------------------------------------------------------------------
# Fixed model constants (exact Lean rationals)
# ---------------------------------------------------------------------------

p = F(5123, 5000)
cU = F(816, 625)
a1 = F(3, 20000)
abar = F('2.140390000000001e-7')   # SA.abar (Consts.lean:168)
bb = F('2.354880000000001e-9')     # SA.betabar (Consts.lean:172)
DL = F('3.2224577463e-6')          # SA.DL (Consts.lean:381)
qU = F(1) / (1 - 4 * abar)
MdU = bb + DL * a1 + p * abar * a1
cdU = cU * MdU / (p * (F(1, 4) - abar))
assert cdU <= F('1.46343e-8')      # matches Profile.lean:50

H_F2 = (1 - 4 * abar) / (1 - F(4, 1000000))  # exact F2 horizon / qU ratio (LemmaO.tratio / FrameLaw)

# Target repo literals
LIT_BOX = dict(b0=F('0.10032'), b1=F('0.42016'), bz=F('0.014306'))     # LemmaU/Spec.lean:141
LIT_BOXOUT = dict(b0=F(2, 5), b1=F(9, 10))                             # Z3D/Box.lean:117
LIT_N2 = [F('8.289e-5'), F('0.1016'), F('1.35806'), F(25350)]         # LemmaU/Spec.lean:58-62
NEED2 = [F('0.0714437695114328'), F('0.3270637312032902'), F('3.0444130630658200')]


def load_R4():
    assert os.path.exists(LEMMA_R_PATH), f'Missing {LEMMA_R_PATH}'
    J = json.load(open(LEMMA_R_PATH))
    row = [c for c in J['cases'] if c['L_m'] == 50.0][0]
    assert row['n3'] in ('1/250', '0.004')
    return F(str(row['R4_upper'])), sha256_file(LEMMA_R_PATH)


def sharp_cone_C0_bound():
    """Tighter rational witness version of H6/EndFace.lean:303-335 (no new analysis proof)."""
    tc = F('1.6001e-7')
    Lam1_up = F(2824045521, 200000000)      # LemmaO.cone_Lam1_le
    lam_up = F(2449489743, 1000000000)      # LemmaO.cone_lam_le
    w = F(271, 1000)
    K2, K3 = F(9, 50), F(9, 50)
    sLam = sqrt_up(Lam1_up, 9)
    sw1 = sqrt_up(2 + w, 9)
    sw2 = sqrt_up(2 * F(10, 7) / w, 9)
    st = sqrt_up(tc, 10)
    Gam = K3 + lam_up * (F(3, 4) * F(16, 17) ** 3) * (K2 ** 2)
    c0_exact = (sw1 * sLam + F(1, 2) * sw2 * Gam * st) * st
    c0_clean = ceil_dec(c0_exact, 8)
    assert c0_clean >= c0_exact
    return c0_clean


def build_variant(name, ell_mode='0.40546'):
    tc = F('1.6001e-7')
    tf = F('6.134e-9')
    if name == 'R1':
        cone_dev = dict(d0=F('0.00227'), d1=F('0.007481'), d2=F('0.03956'), g3=F('0.023915'))
        far_dev = dict(d0=F('0.00093'), d1=F('0.0043727'), d2=F('0.038095'), g3=F('0.028771'))
    elif name in ('R2', 'R2_sharpC0'):
        c0c = F('0.00227') if name == 'R2' else sharp_cone_C0_bound()
        st_c = sqrt_up(tc, 10)
        st_f = sqrt_up(tf, 10)
        cone_dev = dict(
            d0=c0c,
            d1=ceil_dec(F(2336547, 125000) * st_c, 10),
            d2=ceil_dec(F(2471557, 25000) * st_c, 10),
            g3=sqrt_up(F(357351, 100) * tc, 10),
        )
        far_dev = dict(
            d0=F('0.00093'),
            d1=ceil_dec(F(11164631, 200000) * st_f, 10),
            d2=ceil_dec(F(486386019, 1000000) * st_f, 10),
            g3=sqrt_up(134945 * tf, 10),
        )
    else:
        raise ValueError(name)

    CONE = dict(L=F(50), X=F(3), m2=F('0.03'), s0=F('0.08'), **cone_dev)
    FAR = dict(L=F(113), X=F(2), m2=F('0.04'), s0=F('0.08'), **far_dev)

    ell_dn = log_dn_3_2(ell_mode)
    E = [F('2e-7'), F('1e-5'), F('1e-5')]
    WIN = []
    for yw in (F(50), F(75), F('112.5'), F('168.75'), F('253.125')):
        b = yw * F(3, 2)
        Eu = [b / 28 * e for e in E]
        S0 = sqrt_up(Eu[0] / ell_dn + 2 * sqrt_up(Eu[0] * Eu[1], 14), 10)
        S1 = sqrt_up(Eu[1] / ell_dn + 2 * sqrt_up(Eu[1] * Eu[2], 14), 10)
        U1b = cU * a1 * rpow_p_up(b, 7)
        WIN.append(dict(a=yw, b=b, S0=S0, S1=S1, F0=U1b + S0, D1=p * U1b + S1))
    return dict(name=name, CONE=CONE, FAR=FAR, WIN=WIN, ell_dn=ell_dn)


def U1_up(y, digits=7):
    return cU * a1 * rpow_p_up(y, digits)


def point_bounds_cell(S, lo, hi, fam, tan_mode, chained=False, cont_h3=False):
    L, d0, d1, d2, m2, s0 = fam['L'], fam['d0'], fam['d1'], fam['d2'], fam['m2'], fam['s0']
    rl = lo - d0 * L
    rh = hi + d0 * L
    assert rl > 0
    if not chained:
        if not cont_h3:
            ws = [w for w in S['WIN'] if w['a'] <= rh and w['b'] >= rl]
            assert ws and rh <= S['WIN'][-1]['b']
            F0 = max(w['F0'] for w in ws)
            S0 = max(w['S0'] for w in ws)
            D1 = max(w['D1'] for w in ws)
        else:
            # Continuous H3 window [rh / 1.5, rh] with b = rh <= 379.6875 (exact Lean HandOffWith.h3!)
            assert F(50) <= rh / F(3, 2) <= F('253.125')
            E = [F('2e-7'), F('1e-5'), F('1e-5')]
            Eu = [rh / 28 * e for e in E]
            S0 = sqrt_up(Eu[0] / S['ell_dn'] + 2 * sqrt_up(Eu[0] * Eu[1], 14), 10)
            S1 = sqrt_up(Eu[1] / S['ell_dn'] + 2 * sqrt_up(Eu[1] * Eu[2], 14), 10)
            U1rh = U1_up(rh, 7)
            F0 = U1rh + S0
            D1 = p * U1rh + S1
        b0 = ceil_dec(tanAdd_up(F0, d1, tan_mode), 10)
        sig = 1 + b0 * b0
        bz = ceil_dec(sig * d1 + S0 + p * U1_up(rh, 7) * d0 * L / lo, 10)
        kdev = d2 + m2 * F(3, 2) * d1 * (2 * s0 + d1)
        b1 = ceil_dec(rpow_3_2_up(sig, 10) * (D1 * (hi / rl) + (hi / L) * kdev), 10)
        return b0, b1, bz
    else:
        wl = S['WIN'][-1]
        k0 = F('0.04') / 113
        sF = sqrt_up(F(5, 4), 10)   # sqrt(1 + (1/2)^2)
        delta = k0 * sF * (rh - F('379.5'))
        assert delta >= 0
        F0 = ceil_dec(tanAdd_up(wl['F0'], delta, tan_mode), 10)
        assert F0 < F(1, 2)
        D1 = k0 * rpow_3_2_up(1 + F0 * F0, 10) * rh
        b0 = ceil_dec(tanAdd_up(wl['F0'], delta + d1, tan_mode), 10)
        sig = 1 + b0 * b0
        kdev = d2 + m2 * F(3, 2) * d1 * (2 * s0 + d1)
        b1 = ceil_dec(rpow_3_2_up(sig, 10) * (D1 + (hi / L) * kdev), 10)
        return b0, b1, None


def boxIII_eval(S, tan_mode, eps, scan_mode='cell_1/4'):
    lo_all = F(253) - eps
    hi_all = F('379.5') + eps
    if scan_mode in ('cell_1/4', 'cell_1/64'):
        step = F(1, 4) if scan_mode == 'cell_1/4' else F(1, 64)
        worst = dict(b0=F(0), b1=F(0), bz=F(0))
        r = lo_all
        while r < hi_all:
            r2 = min(r + step, hi_all)
            b0, b1, bz = point_bounds_cell(S, r, r2, S['CONE'], tan_mode, chained=False, cont_h3=False)
            worst['b0'] = max(worst['b0'], b0)
            worst['b1'] = max(worst['b1'], b1)
            worst['bz'] = max(worst['bz'], bz)
            r = r2
        return worst
    elif scan_mode.startswith('pointwise_contH3'):
        # Continuous H3 window [rh / 1.5, rh] with b = rh <= 379.6875 (exact Lean HandOffWith.h3!):
        # N=1 means ZERO case split on [253-eps, 379.5+eps]; N=4 or N=8 splits into N monotone pieces.
        N = int(scan_mode.split('_N')[1]) if '_N' in scan_mode else 8
        d0L = S['CONE']['d0'] * S['CONE']['L']
        worst = dict(b0=F(0), b1=F(0), bz=F(0))
        for i in range(N):
            a = lo_all + (hi_all - lo_all) * i / N
            b = lo_all + (hi_all - lo_all) * (i + 1) / N
            rh = b + d0L
            assert F(50) <= rh / F(3, 2) <= F('253.125')
            E = [F('2e-7'), F('1e-5'), F('1e-5')]
            Eu = [rh / 28 * e for e in E]
            S0 = sqrt_up(Eu[0] / S['ell_dn'] + 2 * sqrt_up(Eu[0] * Eu[1], 14), 10)
            S1 = sqrt_up(Eu[1] / S['ell_dn'] + 2 * sqrt_up(Eu[1] * Eu[2], 14), 10)
            U1rh = U1_up(rh, 7)
            F0 = U1rh + S0
            D1 = p * U1rh + S1
            b0 = ceil_dec(tanAdd_up(F0, S['CONE']['d1'], tan_mode), 10)
            sig = 1 + b0 * b0
            y_over_y1 = a / (a - d0L)
            bz = ceil_dec(sig * S['CONE']['d1'] + S0 + p * U1rh * d0L / a, 10)
            kdev = S['CONE']['d2'] + S['CONE']['m2'] * F(3, 2) * S['CONE']['d1'] * (2 * S['CONE']['s0'] + S['CONE']['d1'])
            b1 = ceil_dec(rpow_3_2_up(sig, 10) * (D1 * y_over_y1 + (b / S['CONE']['L']) * kdev), 10)
            worst['b0'] = max(worst['b0'], b0)
            worst['b1'] = max(worst['b1'], b1)
            worst['bz'] = max(worst['bz'], bz)
        return worst
    else:
        raise ValueError(scan_mode)


def boxOutIII_eval(S, tan_mode, eps):
    # Monotone on [350, 700 + eps] (for Y >= 379.5 chained far; for [350, 379.5] it's inside boxIII <= 0.10032 / 0.42016)
    hi = F(700) + eps
    b0, b1, _ = point_bounds_cell(S, F(380), hi, S['FAR'], tan_mode, chained=True)
    # Note: for chained far, D1 and hi/L and delta are all increasing in hi! Wait: check F0 < 1/2 at hi.
    return dict(b0=b0, b1=b1)


def piece_AB_exact(a, b, fam, Fb, tan_mode, R4=None, b1cap=None, z0cap=None, k3=True):
    L = fam['L']
    kap2 = fam['m2'] + fam['d2']
    kap3 = F('0.004') + fam['g3']
    pm = ceil_dec(tanAdd_up(fam['s0'], fam['d1'], tan_mode), 10)
    sp_ = 1 + pm * pm
    sf = 1 + Fb * Fb
    ln = sqrt_up((b - a) / L, 10)
    assert (b - a) / L <= 2
    Ub = U1_up(b, 7)
    Ks = kap3 + 3 * pm * (kap2 ** 2) * ln
    D1 = rpow_3_2_up(sf, 10) * (b / L) * kap2
    if b1cap is not None and b1cap < D1:
        D1 = b1cap
    N2f = ceil_dec(
        rpow_3_2_up(b / L, 10) * (sf ** 2) * (rpow_1_4_up(sp_, 10) * Ks + 3 * Fb * (kap2 ** 2) * ln),
        10,
    )
    z0 = (Fb + Ub) if (z0cap is None or z0cap > (Fb + Ub)) else z0cap
    Aa = [F(0), F(0), N2f]
    Bb = [z0, D1 + p * Ub, D1 + (p ** 2) * Ub]
    if k3:
        assert R4 is not None
        kap4 = sqrt_up(F(2), 10) * F('0.12') + sqrt_up(R4, 10)
        b_L_52 = ((b / L) ** 2) * sqrt_up(b / L, 10)
        sf_52 = (sf ** 2) * sqrt_up(sf, 10)
        N3f = ceil_dec(
            b_L_52 * sf_52 * rpow_1_4_up(sp_, 10)
            * (kap4 + 10 * (pm + Fb) * kap2 * Ks + (6 + 15 * (pm * pm + Fb * Fb)) * (kap2 ** 3) * ln),
            10,
        )
        Aa.append(N3f + 3 * N2f)
        Bb.append(D1 + (p ** 3) * Ub)
    return Aa, Bb


def ramp_eval(S, b0, b1, bz, tan_mode, eps, R4, safe_j=None):
    cut = F('331.5')
    r_lo = F(253) - eps
    r_hi = F('379.5') + eps
    N = [F(0)] * 4
    for a, b in ((r_lo, cut), (cut, r_hi)):
        Aa, Bb = piece_AB_exact(a, b, S['CONE'], b0, tan_mode, R4=R4, b1cap=b1, z0cap=bz, k3=True)
        el = log_up(b / a, digits=9, n_terms=14)
        sel = sqrt_up(el, 10)
        for k in range(4):
            N[k] += (Aa[k] + Bb[k] * sel) ** 2
    if safe_j is not None:
        N = [x * safe_j for x in N]
    # Note: for k=3, Lean RampNorms has tau integral of lam^4 * ||z_3||^2 <= lam1^4 * qU * rampN2 3
    # F2 gives (t - t1) <= lam1^4 / (1 - 4e-6) = lam1^4 * qU * H_F2.
    N_with_horizon = [N[0], N[1], N[2], N[3] * H_F2]
    return N_with_horizon


def intIII_r6_eval(S, b0, b1, bz, tan_mode, eps=F('1e-5'), nsub=4):
    cut = F('331.5')
    r_lo = F(253) - eps
    r2 = F('379.5')
    top = F(700) + eps
    k0 = F('0.04') / 113
    sF = sqrt_up(F(5, 4), 10)
    wl_F0 = S['WIN'][-1]['F0']
    d1_f = S['FAR']['d1']
    m2_f = S['FAR']['m2']
    d2_f = S['FAR']['d2']
    L_f = S['FAR']['L']

    # Build the 4 pieces (2 cone + 2 far)
    PC = []
    for a, b in ((r_lo, cut), (cut, r2)):
        Aa, Bb = piece_AB_exact(a, b, S['CONE'], b0, tan_mode, b1cap=b1, z0cap=bz, k3=False)
        PC.append((a, b, Aa, Bb))
    for a, b in ((r2, F('600.5')), (F('600.5'), top)):
        psi_d = k0 * sF * (b - r2)
        Fb = ceil_dec(tanAdd_up(wl_F0, psi_d + d1_f, tan_mode), 9)
        assert Fb < F(1, 2)
        Aa, Bb = piece_AB_exact(a, b, S['FAR'], Fb, tan_mode, k3=False)
        PC.append((a, b, Aa, Bb))

    # Cells: 2 cone + 2 * nsub far sub-cells
    cells = []
    for P_idx in (0, 1):
        a, b, Aa, Bb = PC[P_idx]
        cells.append((P_idx, a, b, Bb))
    for P_idx in (2, 3):
        a, b, Aa, Bb = PC[P_idx]
        for i in range(nsub):
            ai = a + (b - a) * i / nsub
            bi = a + (b - a) * (i + 1) / nsub
            psi_d = k0 * sF * (bi - r2)
            Fb = ceil_dec(tanAdd_up(wl_F0, psi_d + d1_f, tan_mode), 9)
            Ub = U1_up(bi, 7)
            sf = 1 + Fb * Fb
            D1 = rpow_3_2_up(sf, 9) * (bi / L_f) * (m2_f + d2_f)
            cells.append((P_idx, ai, bi, [Fb + Ub, D1 + p * Ub, D1 + (p ** 2) * Ub]))

    P700 = rpow_p_up(F(700), 7)
    sLN2 = sqrt_up(log_up(F(2), digits=8, n_terms=14), 9)
    dU = [ceil_dec((p ** k) * cdU * P700 * sLN2, 10) for k in range(3)]
    SAFE = 1 + F('1e-6')

    best = [F(0)] * 3
    worst_case = [None] * 3
    cases = []
    for c_idx, (_, ac, bc, _) in enumerate(cells):
        lo = ac
        hi = min(2 * bc + 3 * eps, top)
        l2 = {}
        met = set()
        for (P_idx, a, b, Bk) in cells:
            x0 = max(a, lo)
            x1 = min(b, hi)
            if x1 <= x0:
                continue
            el = log_up(x1 / x0, digits=8, n_terms=14)
            met.add(P_idx)
            for k in range(3):
                l2[(P_idx, k)] = l2.get((P_idx, k), F(0)) + (Bk[k] ** 2) * el
        tot = [F(0)] * 3
        for P_idx in sorted(met):
            for k in range(3):
                tot[k] += (PC[P_idx][2][k] + sqrt_up(l2[(P_idx, k)], 9)) ** 2
        cases.append(dict(case=c_idx, lo=float(lo), hi=float(hi), pieces=sorted(met), tot=[float(x) for x in tot]))
        for k in range(3):
            if tot[k] > best[k]:
                best[k] = tot[k]
                worst_case[k] = c_idx

    nIII = [ceil_dec((sqrt_up(best[k], 9) + dU[k]) ** 2 * SAFE, 12) for k in range(3)]
    return nIII, worst_case, cases


def fmt_row(val, target):
    room = float(target / val - 1) if val > 0 else 0.0
    return dict(val=float(val), val_rat=f'{val.numerator}/{val.denominator}', target=float(target),
                room_rel=room, ok=bool(val <= target))


def main():
    t0 = time.time()
    R4, r4_sha = load_R4()

    # Cross-check against D5A arb JSONs if present
    d5_ref = json.load(open(D5A_JSON_PATH)) if os.path.exists(D5A_JSON_PATH) else None
    r6_ref = json.load(open(D5A_R6_PATH)) if os.path.exists(D5A_R6_PATH) else None

    sharp_c0 = sharp_cone_C0_bound()
    print(f'U0b Exact Lean-Shaped Rational Replay (R4={float(R4)}, sharp_cone_C0={float(sharp_c0):.10f})')
    print('=' * 96)

    matrix = []
    # Run the informative combinations:
    configs = [
        ('R1',         'H6',    '0.40546', F(0),      'cell_1/4'),
        ('R1',         'H6',    '0.40546', F('1e-5'), 'cell_1/4'),
        ('R1',         'sharp', '0.40546', F('1e-5'), 'cell_1/4'),
        ('R1',         'sharp', '0.40546', F('1e-5'), 'pointwise_contH3_N1'),
        ('R1',         'sharp', 'sharp',   F('1e-5'), 'pointwise_contH3_N8'),
        ('R2',         'H6',    '0.40546', F(0),      'cell_1/4'),
        ('R2',         'sharp', '0.40546', F('1e-5'), 'cell_1/4'),
        ('R2',         'sharp', 'sharp',   F('1e-5'), 'pointwise_contH3_N1'),
        ('R2',         'sharp', 'sharp',   F('1e-5'), 'pointwise_contH3_N8'),
        ('R2_sharpC0', 'H6',    '0.40546', F(0),      'cell_1/4'),
        ('R2_sharpC0', 'sharp', '0.40546', F('1e-5'), 'cell_1/4'),
        ('R2_sharpC0', 'sharp', 'sharp',   F('1e-5'), 'pointwise_contH3_N1'),
        ('R2_sharpC0', 'sharp', 'sharp',   F('1e-5'), 'pointwise_contH3_N8'),
    ]

    for var_name, tan_mode, ell_mode, eps, scan_mode in configs:
        S = build_variant(var_name, ell_mode=ell_mode)
        bx = boxIII_eval(S, tan_mode=tan_mode, eps=eps, scan_mode=scan_mode)
        bo = boxOutIII_eval(S, tan_mode=tan_mode, eps=eps)
        # For ramp, use bx from cell_1/4 (or same bx) and also evaluate with and without 1e-6 Jacobian factor on N2
        N_noJ = ramp_eval(S, bx['b0'], bx['b1'], bx['bz'], tan_mode=tan_mode, eps=eps, R4=R4, safe_j=None)
        N_withJ = ramp_eval(S, bx['b0'], bx['b1'], bx['bz'], tan_mode=tan_mode, eps=eps, R4=R4, safe_j=1 + F('1e-6'))
        nIII, wcase, _ = intIII_r6_eval(S, bx['b0'], bx['b1'], bx['bz'], tan_mode=tan_mode, eps=F('1e-5'), nsub=4)

        rows = {
            'boxIII.b0': fmt_row(bx['b0'], LIT_BOX['b0']),
            'boxIII.b1': fmt_row(bx['b1'], LIT_BOX['b1']),
            'boxIII.bz': fmt_row(bx['bz'], LIT_BOX['bz']),
            'boxOutIII.b0': fmt_row(bo['b0'], LIT_BOXOUT['b0']),
            'boxOutIII.b1': fmt_row(bo['b1'], LIT_BOXOUT['b1']),
            'ramp.N2_0': fmt_row(N_noJ[0], LIT_N2[0]),
            'ramp.N2_1': fmt_row(N_noJ[1], LIT_N2[1]),
            'ramp.N2_2': fmt_row(N_noJ[2], LIT_N2[2]),
            'ramp.N2_3(H_F2,noJ)': fmt_row(N_noJ[3], LIT_N2[3]),
            'ramp.N2_3(H_F2,1e-6J)': fmt_row(N_withJ[3], LIT_N2[3]),
            'intIII.k0': fmt_row(nIII[0], NEED2[0]),
            'intIII.k1': fmt_row(nIII[1], NEED2[1]),
            'intIII.k2': fmt_row(nIII[2], NEED2[2]),
        }
        all_ok_noJ = all(v['ok'] for k, v in rows.items() if '1e-6J' not in k)
        all_ok_J = all(v['ok'] for k, v in rows.items() if 'noJ' not in k)
        tag = f'{var_name:10s} | tan={tan_mode:5s} | ell={ell_mode:7s} | eps={float(eps):.0e} | {scan_mode:16s}'
        print(f'\n[{tag}]  ALL_OK(noJ)={all_ok_noJ}  ALL_OK(1e-6J)={all_ok_J}')
        for rk, rv in rows.items():
            st = 'PASS' if rv['ok'] else 'FAIL'
            print(f'  {st} {rk:22s} val={rv["val"]:.10g}  lit={rv["target"]:.10g}  room={rv["room_rel"]:+.3e}')
        matrix.append(dict(
            variant=var_name, tan_mode=tan_mode, ell_mode=ell_mode, eps=float(eps),
            scan_mode=scan_mode, all_ok_noJ=all_ok_noJ, all_ok_J=all_ok_J,
            worst_intIII_case=wcase, rows=rows,
        ))

    # Cross-check exact rational enclosure >= arb outputs from D5A gate
    checks = []
    if d5_ref:
        # Compare R1/R2 cell_1/4 eps=0 against D5A R1/R2 Z1 & rampN2 (without H_F2 for k=3)
        for vname in ('R1', 'R2'):
            S = build_variant(vname, ell_mode='0.40546')
            bx = boxIII_eval(S, tan_mode='H6', eps=F(0), scan_mode='cell_1/4')
            N_raw = ramp_eval(S, bx['b0'], bx['b1'], bx['bz'], tan_mode='H6', eps=F(0), R4=R4, safe_j=None)
            N_raw[3] = N_raw[3] / H_F2
            for k in ('b0', 'b1', 'bz'):
                arb_v = F(d5_ref['routes'][vname]['Z1'][k])
                assert bx[k] >= arb_v, f'{vname} boxIII.{k}: exact {float(bx[k])} < arb {float(arb_v)}'
                checks.append((f'{vname}.Z1.{k}', float(bx[k] / arb_v - 1)))
            for k in range(4):
                arb_v = F(d5_ref['routes'][vname]['rampN2'][k])
                assert N_raw[k] >= arb_v, f'{vname} N2_{k}: exact {float(N_raw[k])} < arb {float(arb_v)}'
                checks.append((f'{vname}.N2.{k}', float(N_raw[k] / arb_v - 1)))
    if r6_ref:
        m0 = [m for m in matrix if m['variant'] == 'R1' and m['tan_mode'] == 'H6' and m['eps'] == 1e-5][0]
        for k in range(3):
            arb_v = F(r6_ref['nIII'][k])
            u0b_v = m0['rows'][f'intIII.k{k}']['val']
            assert u0b_v >= float(arb_v)
            checks.append((f'R1.intIII_R6.k{k}', u0b_v / float(arb_v) - 1))

    print('\nCross-check vs D5A arb JSON (all exact Fraction >= arb, rel excess):')
    for ck, rel in checks:
        print(f'  {ck:20s}: {rel:+.3e}')

    out = dict(
        tool='u0b_replay.py',
        lemmaR_sha256=r4_sha,
        R4_upper=float(R4),
        sharp_cone_C0=float(sharp_c0),
        sharp_cone_C0_rat=f'{sharp_c0.numerator}/{sharp_c0.denominator}',
        cdU=float(cdU),
        H_F2=float(H_F2),
        arb_crosscheck=checks,
        matrix=matrix,
        seconds=round(time.time() - t0, 2),
    )
    json_path = os.path.join(OUT_DIR, 'u0b_replay.json')
    json.dump(out, open(json_path, 'w'), indent=1, default=str)
    print(f'\nWrote {json_path} in {out["seconds"]} s')


if __name__ == '__main__':
    main()
