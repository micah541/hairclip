"""WtCert (P2W2/Wt.lean) written again from the Lean text.  [float] grid maxima, both strict sides of every node; and [cert] own subdivision check of the five largest ratios (all fields inside too), arb, own code."""
import numpy as np, sys, json
from flint import arb, ctx; ctx.prec=80
from fractions import Fraction as Fr
qA=lambda a:arb(Fr(a).numerator)/Fr(a).denominator
hs=[(0,Fr(9,40)),(2,Fr(-1,5)),(4,Fr(3,40)),(6,Fr(-3,20)),(8,Fr(3,40)),(10,Fr(-1,24)),(13,Fr(-21,160))]; ND=[0,2,4,6,8,10,13,16]
def ins(x,j,M):       # M: number constructor; returns list (name, ratio-form lhs, rhs)
    ph=-sum((M(c)*(x-a) for a,c in hs if a<=ND[j]),M(0)*x); p1=-M(sum(c for a,c in hs if a<=ND[j])); s=1+x*x/64; r=s.sqrt() if isinstance(x,arb) else np.sqrt(s); F=lambda a:ph*s+M(a)*x/32
    return dict(i1=(abs(F(1)),M(Fr('1.61'))*r),i2=(abs(F(2)),M(Fr('2.29'))*r),i3=(abs(F(3)),M(Fr('5.4'))*r),k1=(-F(Fr(3,2)),M(Fr('1.95'))*r),k2=(-F(Fr(5,2)),M(Fr('2.63'))*r),k3=(-F(Fr(7,2)),M(Fr('2.92'))*r),p1=(abs(F(4)),M(Fr('2.9'))*r),
      p2=(abs((p1+ph*ph)*s*s+8*ph*s*x/32+12*x*x/1024+s/8),M(Fr('7.3'))*s),c3=(abs(F(1)),M(Fr('.94'))*r),c4=(abs(F(2)),M(Fr('1.5'))*r),c5=(abs(F(3)),M(Fr('2.2'))*r),Cx=(abs(1+x*ph),M(Fr('6.9'))))
def out(e,rho,z,M,one=False):
    sq=lambda v:v.sqrt() if isinstance(v,arb) else np.sqrt(v); d=M(Fr(22,25)); u=1-z
    if one: Z,Z1,Z2=M(1),M(0),M(0); rho=M(1); fac=None
    else: Z=u*u*u*(1+3*z+6*z*z); Z1=-30*z*z*u*u/d; Z2=-60*z*u*(1-2*z)/(d*d)
    t=M(Fr(1,64))+e; F=lambda a,b:(M(Fr(a)/32)-M(Fr(5,2))*t)*Z+b*t*rho*Z1; r=sq(t)
    G=M(Fr(35,4))*t*t*Z*Z-5*t*Z*(Z/8+8*t*rho*Z1)+(M(Fr(12,1024))+t/8)*Z*Z+2*t*Z*rho*Z1+56*(t*rho*Z1)*(t*rho*Z1)+8*t*t*Z*rho*rho*Z2
    o=dict(oi1=(abs(F(1,4)),M(Fr('1.61'))*r),oi2=(abs(F(2,6)),M(Fr('2.29'))*r),ok1=(-F(Fr(3,2),5),M(Fr('1.95'))*r),ok2=(-F(Fr(5,2),7),M(Fr('2.63'))*r),ok3=(-F(Fr(7,2),8),M(Fr('2.92'))*r),op1=(abs(F(4,8)),M(Fr('2.9'))*r),op2=(abs(G),M(Fr('7.3'))*t),oc3=(abs(F(1,2)),M(Fr('.94'))*r),oc4=(abs(F(2,4)),M(Fr('1.5'))*r),oc5=(abs(F(3,6)),M(Fr('2.2'))*r))
    if one: o['oi3']=(abs(F(3,7)),M(Fr('5.4'))*r)
    else:
        g=1+3*z+6*z*z; v=(M(Fr(3,32))-M(Fr(5,2))*t)*u*g-7*t*rho*30*z*z/d; o['oi3']=(u*v*v,M(Fr('5.4'))*M(Fr('5.4'))*t*g)      # after division by u^3
        ir=1/rho; o.update(zCx=(abs(M(Fr(-3,2))*Z*Z+2*Z*rho*Z1),M(Fr('6.9'))),za1=(abs(4*Z1*(Z1-M(Fr(5,2))*ir*Z)),M(Fr('26.8'))),za3=(abs(4*Z1*Z2-5*ir*(Z*Z2+2*Z1*Z1)+M(Fr(35,2))*ir*ir*Z*Z1),M(66)),za4=(abs(Z2*Z2+M(Fr(35,4))*ir*ir*Z*Z2-5*ir*Z1*Z2),M(1200)))
    return o
if __name__=='__main__':
    f=lambda a:float(a); best={}
    def upd(o):
        for k,(a,b) in o.items(): best[k]=max(best.get(k,-9),float(np.max(a/b)))
    for j in range(7): upd(ins(np.linspace(ND[j],ND[j+1],200001),j,f))
    upd(out(np.linspace(0,1/256,200001),None,0.,f,True)); z=np.linspace(0,1,100001)[:-1]
    for e in np.linspace(0,1/(1.02*444)**2,5): upd(out(e,1.02+.88*z,z,f))
    A=json.load(open('/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/WITN2/out/wt2_run1.json'))['max_ratio']
    for k in A:
        mine=best[k]; sq=mine**.5 if k=='oi3' else mine; print(f'{k:4s} own max {mine:.6f}  wt2 {A[k]}',  '' if mine<=float(A[k])+2e-6 else 'ABOVE')
    I=arb(0,1); cnt=0; bad=set()
    def rec(fun,a,b,depth=0):
        global cnt; cnt+=1; o=fun((a+b)/2+I*((b-a)/2+arb(2)**-60)); fail=[k for k,(x,y) in o.items() if not x<=y]
        if not fail: return
        if depth>22: bad.update(fail); return
        m=(a+b)/2; rec(fun,a,m,depth+1); rec(fun,m,b,depth+1)
    M=qA
    for j in range(7): rec(lambda x:ins(x,j,M),arb(ND[j]),arb(ND[j+1]))
    rec(lambda e:out(e.max(arb(0)) if False else e,None,arb(0),M,True),arb(0),arb(1)/256)
    e0=1/(qA(Fr(51,50))*444)**2; E=e0/2+I*e0/2
    rec(lambda z:out(E,qA(Fr(51,50))+qA(Fr(22,25))*z,z,M),arb(0),arb(1))
    print('[cert] own adaptive check, all 27 fields: fail =',sorted(bad),'boxes',cnt)
