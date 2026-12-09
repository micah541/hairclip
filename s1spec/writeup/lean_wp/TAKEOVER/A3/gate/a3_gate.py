"""A3 gate (exact rationals): the closed arithmetic used by the A3 assembly rows.
Values: Lean literals (SA/Consts.lean dC0, dC1, chiC1; SAProof/LeafR.lean witnesses)."""
from fractions import Fraction as F
import json, sys
def dec(s): return F(s)
dC0 = dec("4.222461018298487e-5"); dC1 = dec("8.557312384026056e-5"); chiC1 = dec("2.140015886974352e-17")
S0E = F(223972007561, 31250000000000)      # S0core EhdispR <= (LeafR S0_EhdispR_le)
S1E = F(12954561899, 125000000000)         # S1core EhdispR <=
S1E2 = F(73282068529, 500000000000)        # S1core (2 EhdispR) <=
kapY = F(1, 10**12)
rows = []
def row(name, lhs, rhs):
    rows.append({"row": name, "lhs": float(lhs), "rhs": float(rhs), "ratio": float(lhs/rhs), "pass": lhs <= rhs})
row("b2core.s1 (1+kapY)(S1core(EhR)+dC1+chiC1) <= 0.6*0.6", (1+kapY)*(S1E+dC1+chiC1), F(6,10)*F(6,10))
row("b2core.s0 S0core(EhR)+dC0 <= 0.6*0.0153", S0E+dC0, F(6,10)*dec("0.0153"))
row("box_core.Z1 S1core(2EhR) <= 0.52", S1E2, F(52,100))
row("box_core.Z0 0.0153 <= 0.02", dec("0.0153"), F(2,100))
row("box_core.M0 0.11 <= 0.11", dec("0.11"), F(11,100))
row("box_core.M1 0.52 <= 0.52", dec("0.52"), F(52,100))
ok = all(r["pass"] for r in rows)
json.dump({"rows": rows, "all_pass": ok}, open(sys.argv[1], "w"), indent=1)
for r in rows: print(("PASS " if r["pass"] else "FAIL ") + f'{r["ratio"]:.6f}  ' + r["row"])
print("ALL PASS" if ok else "SOME FAIL")
