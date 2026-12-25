import sys; sys.path.insert(0,sys.path[0] or '.'); import os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from mybase import *
import time; t=time.time()
print([str(v) for v in NR]); print([v.str(12) for v in TN])
B=Base(180,1); print('N',B.N,'l',B.l.str(20),'lam',B.lnlam.exp().str(15),'c',B.c.str(15),'c+lnlT',(B.c+B.lnlT).str(5),'kap(l)*l',(B.k[-1](arb(1))*B.l).str(8),'t',time.time()-t)
# continuity check
m=max(float(abs(B.kd(e,q)(arb(1))-B.kd(e+1,q)(arb(0))).upper()) for e in range(B.N-1) for q in range(5)); print('C4 mismatch',m)
B=Base(2,1);B2=Base(3,-1);print((B.l-B2.l).str(5),(B.lnlam-B2.lnlam).str(5))
