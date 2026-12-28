"""[cert] slab closing = structure Arith of P1X/Step.lean, from start bounds (A0,Y0) and the slab numbers to end bounds. arb, outward."""
from cert import *
EPS=arb(2)**-10
def cc(T,V):
    p=arb.pi(); return [0,(V[0]+T[0])*T[4]+6*T[1]*T[3]+4*T[2]**2,6*V[0]*T[3]+6*(V[1]+T[1])*T[2]+2*p*(V[1]+T[1])*T[3],4*V[0]*(V[2]+T[2])+6*V[1]**2,6*V[0]*V[1]+p*V[1]**2,V[0]**2]
def close(A0,Y0,T,muh,h,r0,r3):
    A0,Y0,h,r0,r3=[arb(x) for x in (A0,Y0,h,r0,r3)]; T=[arb(x) for x in T]; p=arb.pi(); s=[arb(0)]*5; m=arb(1)+arb(2)**-20
    for it in range(30):
        c=(T[0]+s[1])*s[1]+2*T[1]*s[0]; assert p*T[0]*s[0]+s[0]**2/2<EPS/2,'small'; eta=c*c/(2*EPS)
        A=arb(ub((arb(muh)+eta*h).exp()*(A0+r0*h)*m)); C=cc(T,[T[j]+s[j+1] for j in range(4)]); L=arb(1)
        while not sum((C[j]*L**j for j in range(1,6)),arb(0))<L**7/4: L*=arb(1.02)
        L=arb(ub(L)); w=[ub(Y0),ub(L**5*A),ub(2*r3/L**2)]; Q=arb(ub(arb(max(w))*m)); lam=arb(ub((Q/A).root(5))); S=[ub((2*lam**(2*j+1)).sqrt()*A) for j in range(5)]
        if it and all(S[j]<=s[j] for j in range(5)): return dict(A=ub(A),Q=ub(Q),L=ub(L),eta_h=ub(eta*h),s=[ub(x) for x in s],which=w,it=it)
        s=[arb(ub(arb(x)*(1.0001 if it<20 else 2))) for x in S]
    raise AssertionError('box does not close')
