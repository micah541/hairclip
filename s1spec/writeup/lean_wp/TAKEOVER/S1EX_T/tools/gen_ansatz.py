"""writes the ansatz coefficient lists of TailAnsatz.lean. python3 -I tools/gen_ansatz.py"""
from fractions import Fraction as F
A=[(F(1),F(-1),F(1))]
N=22
for n in range(N):
    a=A[-1]; b=[(F(j,4)-n-F(1,4))*a[j] for j in range(3)]
    w=[F(j,4)-n-F(5,4) for j in range(3)]; t=(w[1]*b[0]-w[2]*(b[1]-b[0]))/sum(w); A.append((t,b[0]-t,b[1]-b[0]+t))
a=A[-1]; r=[-(F(j,4)-N-F(1,4))*a[j] for j in range(3)]   # -t^2Y' - (linear part) = r t^23
for j in range(3):
    print("/-- coefficients `a_{n,%d}`, `n ≤ 22`, of the ansatz -/"%j); print("def a%d : List ℚ := ["%j+", ".join("(%s)"%str(x[j]) if x[j]<0 else str(x[j]) for x in A).replace("/"," / ")+"]")
for j in range(3): print("def r%d : ℚ := %s"%(j,str(r[j]).replace("/"," / ")))
