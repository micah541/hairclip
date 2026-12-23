# [float/high precision, non rigorous] find eps*, sizes of errors.  python3 -I explore.py mu_num mu_den N
import sys
from fractions import Fraction as F
from flint import arb,ctx,fmpq
ctx.prec=600
def ansatz(N):
    """a_n in Q^3, a_0=(1,-1,1): (C+1)a_{n+1}=(D/4-(n+1/4))a_n ; u-component fixed by solvability of the next order"""
    u=(F(1),F(-1),F(1)); A=[u]
    for n in range(N):
        a=A[-1]; b=[(F(j,4)-n-F(1,4))*a[j] for j in range(3)]
        assert b[0]-b[1]+b[2]==0
        # (C+1)x=b: x0+x1=b0, x1+x2=b1, -x0+x2=b2 ; x=(t,b0-t,b1-b0+t)
        # solvability next: sum_j sgn_j (j/4-n-5/4) x_j=0
        n1=n+1; c=[F(j,4)-n1-F(1,4) for j in range(3)]
        # c0 t - c1(b0-t) + c2(b1-b0+t)=0
        t=(c[1]*b[0]-c[2]*(b[1]-b[0]))/(c[0]+c[1]+c[2])
        x=(t,b[0]-t,b[1]-b[0]+t); assert x[0]+x[1]==b[0] and x[1]+x[2]==b[1] and x[2]-x[0]==b[2]
        A.append(x)
    return A
def state(A,mu,eps):
    s=3*mu**4; y=[sum(a[j]/s**n for n,a in enumerate(A)) for j in range(3)]
    return [eps*y[0],eps*mu*y[1],eps*4*mu*mu*y[2],4*mu**3]
def tay(u,N):   # sigma-forward Taylor coefs
    k,m,p,q=[[x] for x in u]
    for n in range(N):
        kq=sum((k[i]*q[n-i] for i in range(n+1)),arb(0)); kp=sum((k[i]*p[n-i] for i in range(n+1)),arb(0))
        k.append(m[n]/(n+1)); m.append(p[n]/(4*(n+1))); p.append(-kq/(n+1)); q.append((kp+(1 if n==0 else 0))/(n+1))
    return [k,m,p,q]
def hor(c,t):
    s=arb(0)
    for x in reversed(c): s=s*t+x
    return s
mid=lambda z: arb(z.mid())
def run(u,L,H=fmpq(1,8),N=70):
    n=int(L/H)
    for i in range(n): c=tay(u,N); u=[mid(hor(z,-arb(H))) for z in c]
    return u
def tip(u,N=70):   # Newton to q=0 ; returns shift and state
    c=tay(u,N); t=arb(0)
    for _ in range(12):
        v=[hor(z,t) for z in c]; t=mid(t-v[3]/(1+v[0]*v[2]))
    return t,[hor(z,t) for z in c]
def solve(A,mu,Lf):
    S=4*mu**3; e0=arb('1.5346e-4')*(arb(2)**fmpq(1,3)/arb(fmpq(mu.numerator,mu.denominator)))*(-(3*arb(fmpq(mu.numerator,mu.denominator))**4-3*arb(2)**fmpq(4,3))).exp()
    def M(e):
        u=[mid(x) for x in map(lambda z:z if isinstance(z,arb) else arb(fmpq(z.numerator,z.denominator)),state_a(A,mu,e))]
        u=run(u,Lf); t,v=tip(u); return v[1],-arb(fmpq(Lf.p,Lf.q))+t,v
    a,b=e0,e0*arb('1.0001'); fa=M(a)[0]
    for it in range(40):
        fb,s,v=M(b)
        if abs(float(fb))<1e-90 or fa.overlaps(fb): break
        c=mid(b-fb*(b-a)/(fb-fa)); a,fa,b=b,fb,c
    fb,s,v=M(b); return b,s,v,M
def state_a(A,mu,eps):
    y=[sum((a[j]/(3*mu**4)**n for n,a in enumerate(A)),F(0)) for j in range(3)]; f=lambda z:arb(fmpq(z.numerator,z.denominator))
    return [eps*f(y[0]),eps*f(mu*y[1]),eps*f(4*mu*mu*y[2]),f(4*mu**3)]
if __name__=='__main__':
    for mu,N in ((F(3,2),16),(F(3,2),24),(F(13,8),20),(F(7,4),12),(F(7,4),16),(F(7,4),20),(F(2),16)):
        A=ansatz(N); S=4*mu**3; Lf=fmpq(S.numerator,S.denominator)+fmpq(9,4); Lf=fmpq(int(Lf*8),8)
        s0=3*mu**4; top=[float(abs((F(j,4)-N-F(1,4))*A[-1][j])/s0**(N+1)) for j in range(3)]
        e,s,v,M=solve(A,mu,Lf)
        print('mu',mu,'S',float(S),'N',N,'top residual rel',['%.2g'%t for t in top],'eps',float(e),'sigma_tip',(s+arb(fmpq(S.numerator,S.denominator))).str(25,radius=False),'k0',v[0].str(22,radius=False),'p0',v[2].str(22,radius=False),flush=True)
