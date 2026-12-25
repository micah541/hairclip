"""own INTERVAL check of the piece with the smallest pivot (index 365): the last table cell [5.5,6] in balls of x, the whole time range of the piece in balls of s"""
import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from owncoer import *
sl,a,b,n,t,be=PC[365]; print('piece',sl,a,b,n,t); tq=arb(t)/64
def run(s,xs,xr,label):
    B=Base(sl,s); K=[[B.kd(e,m) for m in range(4)] for e in range(B.N)]; Qe=[arb(0)]
    for e in range(38): Qe.append(Qe[-1]+(K[e][1]*K[e][1]).integral()(arb(1))*B.h[e])
    lo=None;bad=0
    for x in xs:
        x=x+xr*arb(0,1); m=float(x.mid()); e=max(q for q in range(38) if float(B.x[q].mid())<=m); u=(x-B.x[e])/B.h[e]; um=arb(u.mid()); r=u-um
        k=[p(um)+p.derivative()(u)*r for p in K[e]]; QI=Qe[e]+((K[e][1]*K[e][1]).integral()(um)+k[1]**2*r)*B.h[e]
        o,ok=piv(Nmat(n,tq,x,int(2*m),max(z for z in range(8) if ND[z]<=m),k,QI,B.c)); 
        if not ok: bad+=1; continue
        v=min(float(z.lower()) for z in o); lo=v if lo is None or v<lo[0] else lo[0]; lo=(lo,m)
    print(label,'cells',len(xs),'bad',bad,'min lower pivot',lo,flush=True)
N=int(sys.argv[1]); h=arb(1)/(4*N)
run(arb(1) if b==1024 else arb(b)/1024,[arb(11)/2+h*(2*i+1) for i in range(N)],h*(1+arb(1)/10**6),'s=end, x in [5.5,6]')
M=int(sys.argv[2]); d=(arb(b)-arb(a))/1024/(2*M)
for q in range(M): run(arb(a)/1024+d*(2*q+1)+d*arb(0,1),[arb('5.6149')+arb(i)/50 for i in range(-5,15)],arb(0),f's ball {q}')
