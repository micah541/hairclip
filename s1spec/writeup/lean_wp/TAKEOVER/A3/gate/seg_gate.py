"""A3 gate for the box_seg zones I/II reduction (exact rationals).
Lean route: |z1^A| <= |y f_y| + p|U(alpha,y)|, |U| <= cU*alpha1*y^p, y^p <= 350*c (c^32 >= 350, rpow_pExp_le);
|v_A| <= |v| + |deltaU|, |deltaU| <= 1.46343e-8 * y^p (lemma_dU_num, k = 0)."""
from fractions import Fraction as F
import json, sys
p = F(5123,5000); cU = F(816,625); a1 = F(3,20000); c = F(1202,1000)
rows = []
def row(n,l,r): rows.append({"row":n,"lhs":float(l),"rhs":float(r),"ratio":float(l/r),"pass":l<=r})
row("c^32 >= 350 (as 350 <= c^32)", F(350), c**32)
row("Z1: 0.52 + p*cU*a1*350*c <= 0.61", F(52,100)+p*cU*a1*350*c, F(61,100))
row("Z0: 0.16 + 1.46343e-8*350*c <= 0.161", F(16,100)+F("1.46343e-8")*350*c, F(161,1000))
row("M0: 0.15 <= 3/20", F(15,100), F(3,20))
row("M1: 0.52 <= 13/25", F(52,100), F(13,25))
ok = all(r["pass"] for r in rows)
json.dump({"rows":rows,"all_pass":ok}, open(sys.argv[1],"w"), indent=1)
for r in rows: print(("PASS " if r["pass"] else "FAIL ")+f'{r["ratio"]:.6f}  '+r["row"])
print("ALL PASS" if ok else "SOME FAIL")
