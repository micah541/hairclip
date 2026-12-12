#!/usr/bin/env python3
"""Generate the per-(i,r) literal A-jet lemmas of PUOuterCoef.lean (exact rationals, = PUAJets RHS at the literals)."""
import os
from fractions import Fraction as Fr
D = os.path.dirname(os.path.abspath(__file__))
pre = {"__file__": os.path.join(D, "pre_outer.py")}
exec(compile(open(os.path.join(D, "pre_outer.py")).read().replace("\nmain()\n", "\n"), "pre_outer.py", "exec"), pre)

def q(x):
    x = Fr(x)
    return f"({x.numerator} : ℝ)" if x.denominator == 1 else f"({x.numerator} / {x.denominator} : ℝ)"

Fa, Fb = pre["lits"](); A = pre["ajet"](Fa, Fb)
IRS = [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2)]
out = []
for k in range(5):
    out.append(f"theorem fa{k} (hN : NumUHair QHair) : QHair.Fa_{k}_base ≤ {q(Fa[k])} :=\n  hN.Fa_{k}_base.trans_eq (by norm_num)")
    out.append(f"theorem fb{k} (hN : NumUHair QHair) : QHair.Fb_{k}_base ≤ {q(Fb[k])} :=\n  hN.Fb_{k}_base.trans_eq (by norm_num)")
for (i, r) in IRS:
    poly = A[(i, r)]
    rhs = [q(poly.get((), 0))] + [f"{q(v)} * |zU B {kk[0]} t s|" for kk, v in sorted(poly.items()) if kk != ()]
    hints = []
    for k in range(5):
        for x in (2, 3):
            hints.append(f"mul_le_mul_of_nonneg_right (fa{k} hN) (abs_nonneg (zU B {x} t s))")
            hints.append(f"mul_le_mul_of_nonneg_right (fb{k} hN) (abs_nonneg (zU B {x} t s))")
    fl = ", ".join([f"fa{k} hN" for k in range(5)] + [f"fb{k} hN" for k in range(5)])
    out.append(f"theorem aLit_{i}_{r} {{B : BSData}} {{t s : ℝ}} {{I : Set ℝ}} (hN : NumUHair QHair)\n"
               f"    (H : AJetBox B t s I (3 / 20) (52 / 100) (9 / 100) FaBaseLit FbBaseLit) :\n"
               f"    |aJ B t {i} {r} s| ≤ {' + '.join(rhs)} := by\n"
               f"  have h := aJ_{i}_{r}_le H\n"
               f"  simp only [{', '.join(['FaBaseLit'] + (['FbBaseLit'] if i < 2 else []) + ([] if (i == 2 and r < 2) else ['pExp']))}] at h\n"
               f"  linarith [{fl},\n    {', '.join(hints)}]\n")
open(os.path.join(D, "..", "out", "outer_glue.lean.txt"), "w").write("\n\n".join(out))
