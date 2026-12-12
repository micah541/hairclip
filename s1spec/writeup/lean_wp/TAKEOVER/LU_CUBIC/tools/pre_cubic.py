"""Exact pre-check of the numeric facts added by the CubicSpec unit (Lean literals)."""
from fractions import Fraction as F
import json, math
D28pL = F("1.58762")            # PUForm.D28pL
R_ratio = F("10.7868")          # QHLink.QHair.R_ratio = 1.07868e1
L_max = F("3.43119")            # QHLink.QHair.L_max
checks = {
  "D28pL_ge_1": D28pL >= 1,
  "omega_ge_half_at_ln56": F(28, 56) >= F(1, 2),   # 28/e^s decreasing, min at s = ln 56
  "ln56_minus_ln28_is_ln2": F(56, 28) == 2,
  "R_ratio_nonneg": R_ratio >= 0,
  "L_max_nonneg": L_max >= 0,
}
print(json.dumps({k: bool(v) for k, v in checks.items()}, indent=1))
assert all(checks.values())
print("ALL PASS")
