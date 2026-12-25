import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from own13 import *
f=open(os.path.dirname(os.path.abspath(__file__))+'/../out/sweep.txt','a')
TA=arb(982986695892350)/arb(2)**50
for i in range(2,181):
    for s in ([TA,(TA+1)/2,arb(1)] if i==2 else [arb(-1),arb(0),arb(1)]):
        r=c3(i,s); o,B=c1n(i,s)
        print(i,s.str(5,radius=False),*[v.str(8,radius=False) for v in r],*[v.str(8,radius=False) for v in o.values()],B.c.str(14,radius=False),(B.c+B.lnlT).str(4,radius=False),B.l.str(12,radius=False),file=f,flush=True)
print('done',file=f)
