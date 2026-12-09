#!/usr/bin/env python3
"""A2 gate: exact-rational check of every numeric side condition of the qB1c <= 0.9 route (Lean-shaped).

All literals are the decimal strings used in the Lean sources (eiC, RampBoxDefs, RampSupNum, Crude, ModSharpNum),
converted exactly with Fraction(str). Each row prints LHS, RHS, ratio and PASS/FAIL. Exit code 1 on any FAIL.
Monotonicity: every bound is monotone in the norms, so the check at the peak (Lam <= peak^2) covers tau_1
(Lam(tau_1) <= 2.5e-15 < peak^2).
"""
from fractions import Fraction as F
import json, sys, hashlib, os

def d(s):
    return F(s)

peak = d("5.3085e-8")
eps = F(1, 100000)
c1 = d("0.5804000000000001")
PHX = d("1.0830000000000002")
KREG = {"KREG01": d("1.4880000000000002"), "KREG12": d("2.0780000000000003"), "KREG24": d("5.222000000000001"),
        "KREG48": d("56.92000000000001"), "KREG812": d("992.4000000000001"), "K12": d("992.4000000000001")}
KR16_up = d("30300")            # tipNum_KR16_le
PHI34 = d("9854657.569177369")  # eiC.PHI34
sqrtPHI_up = d("3139.22")       # rb_sups hsq
V0_up = d("1.8769e-7")          # TipRay.V0_num
s0_up = d("1e-4")               # TipRay.sset0_num (K <= 30300)
wR0 = d("7.475057733935293e-4")
wR1 = d("0.001160564936278624")
wR2 = d("0.015459208322197328")
be0 = d("0.0153") + d("1.1e-5")  # be0_of_s0 at r = 1
alpha1 = F(3, 20000)
# new peak norm boxes
A_up = peak
B_up = d("1.679e-5")
W_up = d("9.5e-7")
Ktip = d("57")
T_tip = d("9e-5")

rows = []
def chk(name, lhs, rhs):
    ok = lhs <= rhs
    rows.append({"row": name, "lhs": float(lhs), "rhs": float(rhs), "ratio": float(lhs / rhs) if rhs else None,
                 "pass": ok})

# peak norm boxes (from A^2 + eps B^2 <= peak^2, W1^2 <= A B + c1 A^2)
chk("B_box: peak^2/eps <= B_up^2", peak ** 2 / eps, B_up ** 2)
chk("W1_box: A_up B_up + c1 A_up^2 <= W_up^2", A_up * B_up + c1 * A_up ** 2, W_up ** 2)
# R6 tip [0,8]: regions r < 4 have K <= 57
for k in ("KREG01", "KREG12", "KREG24", "KREG48"):
    chk(f"R6 {k} <= 57", KREG[k], Ktip)
chk("R6 sset0(57) <= (9e-5)^2", A_up * (Ktip * (PHX * A_up + 2 * W_up)), T_tip ** 2)
chk("R6 sset1(57) <= (9e-5)^2", W_up * (Ktip * (PHX * W_up + 2 * B_up)), T_tip ** 2)
chk("R6 9e-5 <= 0.9*1e-4", T_tip, d("0.9") * d("1e-4"))
# R4 [0,34.25]: Sall34
for k, v in KREG.items():
    chk(f"R4 0<=K<=30300 {k}", v, KR16_up)
chk("R4 sqrt(PHI34) <= 3139.22 (square)", PHI34, sqrtPHI_up ** 2)
S0s_up = s0_up + sqrtPHI_up * V0_up
chk("R4 Sall34 <= 0.018", max(s0_up, S0s_up), d("0.9") * d("0.02"))
# R3 [16.25,60] |w'|
chk("R3a ramp wR1 <= 0.018", wR1, d("0.9") * d("0.02"))
chk("R3b be0 <= 0.018", be0, d("0.9") * d("0.02"))
# R5 [34.25,60] |w|
R5 = wR0 + (d("60") - d("34.25")) * be0
chk("R5 wR0 + 25.75 be0 <= 0.45", R5, d("0.9") * F(1, 2))
# R7 [16.25,31.25]
chk("R7 wR0 <= 0.009", wR0, d("0.9") * d("0.01"))
chk("R7 wR1 <= 0.009", wR1, d("0.9") * d("0.01"))
# R12 strip
chk("R12 wR2 <= 0.018", wR2, d("0.9") * d("0.02"))
chk("R12 wR1 <= 0.018", wR1, d("0.9") * d("0.02"))
chk("R12 wR0 <= 0.018", wR0, d("0.9") * d("0.02"))
chk("R12 xChi0 >= 29+2.249 >= 16.249", d("16.249"), d("29") + d("2.249"))
chk("R12 xChi1 <= 32+2.25 <= 34.25", d("32") + d("2.25"), d("34.25"))
# R10, R11 shape rows
chk("R10 peak^2 <= 0.9e-6", peak ** 2, d("0.9") * d("1e-3") ** 2)
chk("R11 W_up^2 <= 0.9e-6", W_up ** 2, d("0.9") * d("1e-3") ** 2)
# R1, R8, R9 alpha rows
chk("R1 alpha1 <= 0.9*2.5e-4", alpha1, d("0.9") * d("2.5e-4"))
chk("R8 alpha1 <= 0.9*1e-3", alpha1, d("0.9") * d("1e-3"))
chk("R9 alpha1 <= 0.9*5e-4", alpha1, d("0.9") * d("5e-4"))
# R2 IR row: A1 / G_ELL (sset1 at K<=30300 bound 7.48536e-4 <= 9e-4, cert in g_ell.json); recheck the summary number
chk("R2 G_ELL sset1 witness bound <= 9e-4", d("7.48536e-4"), d("9e-4"))
# Jet810 ([8,10.25] |w|,|w'| <= 1e-3) at the peak: region [8,12], K = KREG812 <= 992.5 (ModHyp2 jet16/Jet810 input)
K812 = d("992.5")
chk("J810 KREG812 <= 992.5", KREG["KREG812"], K812)
chk("J810 sset0(992.5) <= (2e-4)^2", A_up * (K812 * (PHX * A_up + 2 * W_up)), d("2e-4") ** 2)
chk("J810 sset1(992.5) <= (2e-4)^2", W_up * (K812 * (PHX * W_up + 2 * B_up)), d("2e-4") ** 2)
chk("J810 2e-4 <= 1e-3", d("2e-4"), d("1e-3"))
# modSharp at any tau: |alpha| <= alpha1 <= 2.5e-4 (premise of modBoundsR2_2)
chk("MS alpha1 <= 2.5e-4", alpha1, d("2.5e-4"))
# hand-off point is inside the peak ellipse
chk("tau1: 2.5e-15 <= peak^2", d("2.5e-15"), peak ** 2)

allok = all(r["pass"] for r in rows)
for r in rows:
    print(f"{'PASS' if r['pass'] else 'FAIL'}  {r['row']:<45} lhs={r['lhs']:.9e} rhs={r['rhs']:.9e} ratio={r['ratio']:.6f}")
src = open(__file__, "rb").read()
out = {"rows": rows, "all_pass": allok, "script_sha256": hashlib.sha256(src).hexdigest()}
odir = os.path.join(os.path.dirname(os.path.abspath(__file__)), "out")
os.makedirs(odir, exist_ok=True)
with open(os.path.join(odir, "a2_gate.json"), "w") as f:
    json.dump(out, f, indent=1)
print("ALL PASS" if allok else "SOME FAIL")
sys.exit(0 if allok else 1)
