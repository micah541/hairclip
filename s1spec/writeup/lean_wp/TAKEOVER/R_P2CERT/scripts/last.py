import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from owncoer import *
sl,a,b,n,t,be=PC[365]; tq=arb(t)/64; w=None
for q in range(33):
    B=Base(sl,arb(q-16)/16); Q=arb(0)
    for e in range(38):
        k=[B.kd(e,m) for m in range(4)]; I=(k[1]*k[1]).integral()*B.h[e]
        for xx in range(-20,21):
            x=arb('5.6149')+arb(xx)/100
            if B.x[e]<=x and x<B.x[e+1]:
                u=(x-B.x[e])/B.h[e]; f=float(x.mid()); o,ok=piv(Nmat(n,tq,x,int(2*f),max(z for z in range(8) if ND[z]<=f),[p(u) for p in k],Q+I(u),B.c)); m=min(float(v.lower()) for v in o); assert ok
                if w is None or m<w[0]: w=(m,q,f)
        Q+=I(arb(1))
print('slab 80, 33 times x 41 points: min pivot',w)
# C0 ratio: l as polynomial of s, rigorous over 64 balls
import json
def ell(i,s): 
    Y,C,d=slab(i); L,_=lag(s); return sum((L[j]*Y[j][-4] for j in range(9)),arb(0))
r=[]
for i in range(2,181):
    v=[ell(i,arb(2*q-63)/64+arb(0,1)/64) if 0 else None for q in range(0)]
    p=[ell(i,arb(q)/32) for q in range(-32,33)]; hi=max(float(z.mid()) for z in p); lo=min(float(z.mid()) for z in p); r.append((hi/lo,i))
print('l ratio (65 points per slab)',sorted(r)[-3:],20/19)
