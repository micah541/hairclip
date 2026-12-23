"""[exact rationals] the tail contraction inequalities, exactly as the Lean lemma would state them. sqrt3 replaced by outward rationals."""
from fractions import Fraction as F
import os,sys; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
R3u=F(17321,10000)
def ans(N):
    from explore import ansatz; return ansatz(N)
def sqrt_up(x):  # rational upper bound of sqrt
    from math import isqrt
    n=isqrt(x.numerator*x.denominator*10**40)+1; return F(n,x.denominator*10**20)
def data(N,mu=F(7,4)):
    A=ans(N); s0=3*mu**4; aN=A[-1]; b=[(F(j,4)-N-F(1,4))*aN[j] for j in range(3)]
    assert b[0]-b[1]+b[2]==0
    # zb=(b0+lb b1+lb^2 b2)/3 ; for b _|_ (1,-1,1): |zb|^2=|b|^2/6
    zb=sqrt_up(sum(x*x for x in b)/6)/s0**(N+1)
    Y=max(sum(abs(a[j])/s0**n for n,a in enumerate(A)) for j in range(3))
    return A,s0,4*mu**3,zb,Y
def ineq(e,N,al,ze,rh,mu=F(7,4)):
    """returns the slack of the three invariance inequalities and the contraction constant"""
    A,s0,sg0,zb,Y=data(N,mu); H=e*Y+al+2*ze
    a=R3u/6*ze+H*rh/(6*sg0)
    z=F(2,3)*(R3u/(12*s0)*(al+ze)+e*zb+H*rh/(3*sg0))
    r=2*mu*H*H
    # Lipschitz in max(|da|,|Z|,|r|/kap) , kap=al : d(eta)<=3 d, d(r)<=kap d with r-scale kap
    kap=mu*H*20
    La=R3u/6+(3*rh+H*kap)/(6*sg0); Lz=F(2,3)*(R3u/(6*s0)+(3*rh+H*kap)/(3*sg0)); Lr=(4*mu*H*3)/kap
    return (a/al,z/ze,r/rh),(La,Lz,Lr),H
def zeta(e,N,mu=F(7,4)):
    A,s0,sg0,zb,Y=data(N,mu); rh=2*mu*(e*Y)**2*F(101,100); ze=F(2,3)*e*zb*F(102,100)+rh*e; al=ze*F(3,10)
    f=lambda x: F(-((-x.numerator*2**200)//x.denominator),2**200)
    ze,al,rh=f(ze),f(al),f(rh)
    I,L,H=ineq(e,N,al,ze,rh,mu); assert all(x<=1 for x in I) and max(L)<1,(list(map(float,I)),list(map(float,L)))
    return ze,rh,al,I,L
if __name__=='__main__':
    for N in (10,12,14,16,18):
        z=zeta(F(12751882731722537,10**29),N); print('N',N,'zeta/eps %.3g'%float(z[0]/F(12751882731722537,10**29)),'varrho %.3g'%float(z[1]),'lhs/rhs',[round(float(x),4) for x in z[3]],'Lip',[round(float(x),4) for x in z[4]])
