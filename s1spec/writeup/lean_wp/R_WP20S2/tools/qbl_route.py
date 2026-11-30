"""R_WP20S2: feasibility of  (A + W1 + B)^2 <= qblSup * Lam  in Lean (coordinator item, R_WP22 D-2).  Exact rationals.
Route: W1^2 <= A (B + c1 A)  =>  W1 <= (lam A + (B + c1 A)/lam)/2  (AM-GM, any lam > 0)
       =>  A + W1 + B <= p A + r B,  p = 1 + lam/2 + c1/(2 lam),  r = 1 + 1/(2 lam)
       =>  (pA + rB)^2 <= (p^2 + r^2/eps)(A^2 + eps B^2) <= (p^2 + r^2/eps) Lam        (Cauchy-Schwarz; Lam >= A^2 + eps B^2)
So it suffices that  K(lam) := p^2 + r^2/eps <= qblSup  for ONE rational lam (closed arithmetic, norm_num).
q = A + sqrt(A(B + c1 A)) + B is concave and 1-homogeneous, so min_lam K(lam) equals the true sup (tangent majorant): no loss."""
from fractions import Fraction as Fr
import re
tab = open('/mnt/c/Users/micahw/agents/lean/CWFlow/CWFlow/Hairclip/Cells/Table.lean').read()
qbl = Fr(re.search(r'def qblSup : ℚ := ([0-9.e+-]+)', tab).group(1))
m = re.search(r'c1\s*:?=?\s*:?\s*ℚ?\s*:?=\s*([0-9.e+-]+)', tab)
print('qblSup literal', float(qbl), ' c1 match in Table.lean:', m.group(0) if m else None)
eps = Fr(1, 100000)
for c1 in (Fr('0.5804000000000001'), Fr('0.5805')):
    best = None
    for lam in [Fr(n, 4) for n in range(200, 260)]:
        p = 1 + lam / 2 + c1 / (2 * lam); r = 1 + 1 / (2 * lam); K = p * p + r * r / eps
        if best is None or K < best[1]: best = (lam, K)
    print(f'c1 = {float(c1)}: best lam = {best[0]}  K = {float(best[1]):.6f}  room qblSup/K - 1 = {float(qbl / best[1] - 1):.3e}')
    for lam in (Fr(57), Fr(58), Fr(59), Fr(60)):
        p = 1 + lam / 2 + c1 / (2 * lam); r = 1 + 1 / (2 * lam); K = p * p + r * r / eps
        print(f'    lam = {lam}: K = {float(K):.6f}  ok {K <= qbl}  room {float(qbl / K - 1):.3e}')
