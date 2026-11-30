"""AUDIT_chi32: certified (python-flint arb, outward rounding) numbers for the chi_32 boundary audit.
chi(x) = chi_32(sigma) = S((32 - sigma)/3), sigma = x + sigma_tip, S(t) = t^4(35 - 84t + 70t^2 - 20t^3) clipped to [0,1].
sigma_tip in [-2.2490776515195, -2.2490776505754] (s1_tight/README.md; DEFS_DESIGN.md row sigmaTip_mem).
W = exp(-psi), psi = 2 log(1+x^2) on [0, 30.25], psi' = (1-s) 4x/(1+x^2) + s phi', s = S((x-30.25)/8), phi = (1+x^2)^(2/3)/4
(agent_sob/sob_constants_P2.py psi_pp / psi_value).  Run: nice -n 19 python3 -I cert_chi32.py  -> cert_chi32.json"""
import json, sys, os, hashlib
from flint import arb, ctx
ctx.prec = 128
st = arb('-2.2490776515195').union(arb('-2.2490776505754'))
x0 = 29 - st; x1 = 32 - st                           # chi = 1 for x <= x0, chi = 0 for x >= x1
up = lambda b: float(b.upper()); lo = lambda b: float(b.lower())
out = {}
out['x0_true_left_end'] = [lo(x0), up(x0)]
out['x1_true_right_end'] = [lo(x1), up(x1)]
assert up(x0) < 31.25 and lo(x0) > 31.249 and up(x1) < 34.25 and lo(x1) > 34.249
sl = arb(31.25) - x0                                 # sliver (x0, 31.25] where chi < 1 although texts say chi = 1
out['sliver_width'] = [lo(sl), up(sl)]
tmax = arb(up(sl)) / 3                               # t = (sigma - 29)/3 on the sliver, 1 - chi = S(t) <= 35 t^4 (bracket decreasing on [0,1])
out['sup_1_minus_chi_on_sliver_le_35t4'] = up(35 * tmax ** 4)
out['sup_abs_chi1_on_sliver_le_140t3_over_3'] = up(140 * tmax ** 3 / 3)
out['sup_abs_chi2_on_sliver_le_420t2_over_9'] = up(420 * tmax ** 2 / 9)
# (1 - chi) also on [34.25 - ...]: chi = 0 for x >= x1, and x1 < 34.25: no sliver on the right.
gap_r = arb(34.25) - x1
out['right_margin_34p25_minus_x1'] = [lo(gap_r), up(gap_r)]
# ---- W on the true strip: W(x) <= (1 + 31.25^2)^-2 for all x >= 31.249 (covers x >= x0)
phi1 = lambda x: x / (3 * (1 + x * x) ** (arb(1) / 3))
S = lambda t: t ** 4 * (35 - 84 * t + 70 * t * t - 20 * t ** 3)
N = 4000; a, b = arb('30.25'), arb('31.249'); h = (b - a) / N
excess = arb(0)                                      # lower bound of int_{30.25}^{31.249} s (phi' - 4x/(1+x^2)) dx  (integrand >= 0, s and phi' increasing, 4x/(1+x^2) decreasing)
for i in range(N):
    xl = a + i * h; xr = a + (i + 1) * h
    integrand_lo = S((xl - a) / 8) * (phi1(xl) - 4 * xr / (1 + xr * xr)) if i > 0 else arb(0)
    assert lo(phi1(xl) - 4 * xr / (1 + xr * xr)) > 0
    excess += h * arb(lo(integrand_lo)) if lo(integrand_lo) > 0 else arb(0)
need = 2 * ((1 + arb(31.25) ** 2) / (1 + b * b)).log()   # psi(31.249) >= 2 log(1 + 31.25^2)  <=>  excess >= need
out['psi_excess_lower_31p249'] = lo(excess)
out['needed_2log_ratio'] = up(need)
out['W_le_W3125_arb_on_x_ge_31p249'] = bool(lo(excess) > up(need))
assert out['W_le_W3125_arb_on_x_ge_31p249']
# crude alternative (no psi excess): W <= (1+x^2)^-2 for x >= 30.25 (psi' >= 4x/(1+x^2) since phi' >= 4x/(1+x^2) there), so on x >= 31.249
r = (1 + arb(31.25) ** 2) ** 2 / (1 + b * b) ** 2
out['crude_ratio_W31249_over_W3125_arb_le'] = up(r)
out['wstrip_slack_factor_6_over_3r_ge'] = lo(arb(6) / (3 * r))     # E2_AUDIT E2-10: sqrt(6 W(31.25)) vs sqrt(3 sup_strip W)
# ---- C1 Lemma kP2: rho(31.249)^-1 vs rho(31.25)^-1 (qualitative finiteness only)
phi = lambda x: (1 + x * x) ** (arb(2) / 3) / 4
out['rho31249_over_rho3125'] = up((phi(arb('31.25')) - phi(arb('31.249'))).exp())
out['args'] = dict(argv=sys.argv, prec=ctx.prec, script_sha256=hashlib.sha256(open(os.path.abspath(__file__), 'rb').read()).hexdigest(), N=N)
json.dump(out, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'cert_chi32.json'), 'w'), indent=1)
print(json.dumps(out, indent=1))
