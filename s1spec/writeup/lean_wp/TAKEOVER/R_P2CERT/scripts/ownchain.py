"""own first contractions of the S1 link.  Different integrator: state u=(k,m,p,q) and its 2 variational columns are carried together as a 12-vector;
the Taylor series on each step is found by Picard iteration on arb_series; step 1/12, order 28; remainder from an a-priori box; wrapping reduced by mean value form."""
import re
from flint import arb,arb_series,ctx
from math import comb
ctx.prec=500
R='/mnt/c/Users/micahw/hairclip/lean/CWFlow/Hairclip/S1Ex/TailAlg.lean'; t=open(R).read()
g=lambda n:(lambda m:arb(int(m[1]))/arb(10)**int(m[2]))(re.search(r'def %s : ℝ := (\d+) / 10 \^ (\d+)'%n,t)); HH,vr=g('HH'),g('vr')
def F(u):
    k,m,p,q=u[:4]; o=[m,p/4,-(k*q),k*p+1]
    for c in range(4,len(u),4):
        a,b,x,d=u[c:c+4]; o+=[b,x/4,-(k*d+a*q),k*x+a*p]
    return o
N=28; h=arb(1)/12
def ser(u,n):
    ctx.cap=n+1; s=[arb_series([x],1) for x in u]
    for i in range(1,n+1):                       # Picard: gains one order per sweep
        f=F([arb_series(z.coeffs()+[arb(0)]*(i-len(z.coeffs())),i) for z in s]); s=[arb_series([x]+[c/(j+1) for j,c in enumerate((w.coeffs()+[arb(0)]*i)[:i])],i+1) for x,w in zip(u,f)]
    return [(z.coeffs()+[arb(0)]*(n+1))[:n+1] for z in s]
def flow(u):
    I=arb(h/2).union(0).union(h); U=[x+I*y*arb(1,1)/1 for x,y in zip(u,F(u))]
    for _ in range(80):
        W=[x+I*y for x,y in zip(u,F(U))]
        if all(a.contains(b) for a,b in zip(U,W)): break
        U=[w+(w.rad()*arb('0.15')+arb('1e-300'))*arb(0,1) for w in W]
    else: raise Exception('no box')
    a=ser(u,N); b=ser(U,N+1); o=[]
    for x,y in zip(a,b):
        s=y[N+1]
        for c in reversed(x): s=s*h+c
        o.append(s)
    return o
K0=arb('1.539820637871967')+arb(0,'2e-13') if False else arb('1.539820637871967')+arb('2e-13')*arb(0,1); P0=-arb('2.500806276619851')+arb('2e-12')*arb(0,1); SG=-arb('2.249077651121065')+arb('4e-13')*arb(0,1)
z,o=arb(0),arb(1)
for rnd in range(3):
    X=29; kc,pc=arb(K0.mid()),arb(P0.mid()); d=(K0-kc,P0-pc)
    c=[kc,z,pc,z]; b=[K0,z,P0,z, o,z,z,z, z,z,o,z]
    for i in range(X*12):
        c=flow(c); b=flow(b)
        for j in range(4): b[j]=b[j].intersection(c[j]+b[4+j]*d[0]+b[8+j]*d[1])
    mu=((X+SG)/4).root(3); e=(-(3*mu**4-3*(arb(15)/8)**4)).exp().upper()
    a11,a21,a12,a22=[arb(b[i].mid()) for i in (4,5,8,9)]; D=a11*a22-a12*a21; Y=[[a22/D,-a12/D],[-a21/D,a11/D]]
    r0=HH*e*arb(0,1)-c[0]; r1=HH*e*arb(15)/8*arb(0,1)-c[1]; n=[]
    for i,cc in enumerate((kc,pc)):
        C0=(1-i)-Y[i][0]*b[4]-Y[i][1]*b[5]; C1=i-Y[i][0]*b[8]-Y[i][1]*b[9]; n.append(cc+Y[i][0]*r0+Y[i][1]*r1+C0*d[0]+C1*d[1])
    K0,P0=K0.intersection(n[0]),P0.intersection(n[1]); print('X',X,'radii',K0.rad().str(5),P0.rad().str(5),'k0',K0.str(40),'p0',P0.str(40),flush=True)
