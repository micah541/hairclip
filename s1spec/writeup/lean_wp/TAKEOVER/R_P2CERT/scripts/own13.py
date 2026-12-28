"""own recomputation of C1 rows / norms and C3 norms at exact times.  usage: own13.py what slab s..."""
import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from mybase import *
def wt(X,j,a=0,p=1): return (phi(X,j)*(-p)).exp()*sg(X)**a
def norm2(B,F,FZ,a=0,p=1,z8=False,extra=None):
    """int_0^l W F_e(u)^2 + zone part int W(2l-y) Z^{16?} FZ_e(u)^2, F_e poly in u; W = w^p sg^a ; z8: times Z^8 (om)"""
    l=B.l; tot=arb(0); zz=arb(0)
    for e,u0,u1,j in cells(B):
        x,h=B.x[e],B.h[e]; f=F[e]
        def g(u):
            X=x+h*u; r=wt(X,j,a,p)*f(u)**2
            return r*extra(X,j)**2 if extra else r
        tot+=integ(g,u0,u1)*h
    for e in range(B.N):
        x,h=B.x[e],B.h[e]; lo=(l/10-x)/h; 
        if lo>1: continue
        lo=lo if lo>0 else arb(0); cut=[lo]; b=(l*98/100-x)/h
        if z8 and b>lo and b<1: cut.append(b)
        cut.append(arb(1)); f=FZ[e]
        for a0,a1 in zip(cut,cut[1:]):
            inz=float((x+h*(a0+a1)/2).mid())<float((l*98/100).mid())
            def g(u):
                X=2*l-x-h*u; r=wt(X,7,a,p)*f(u)**2
                if extra: r*=extra(X,7)**2
                if z8 and inz: r*=Zc((X/l-arb(102)/100)/(arb(88)/100))**8
                return r
            zz+=integ(g,a0,a1)*h
    return tot,zz
def c3(i,s):
    B=Base(i,s); k=B.k; N=B.N; Xp=[arb_poly([B.x[e],B.h[e]]) for e in range(N)]
    k1=[B.kd(e,1) for e in range(N)]; k2=[B.kd(e,2) for e in range(N)]; k3=[B.kd(e,3) for e in range(N)]
    th,the=cum(k,B.h); Qf,Ql=cum([p*p for p in k1],B.h); tT,tTl=cum(B.kT,B.h)
    rho=[tT[e]+k3[e]+Xp[e]*k[e]*B.c+k[e]*k[e]*k1[e]-k[e]*Qf[e] for e in range(N)]
    tep=tTl+k[-1](arb(1))*B.lT
    # zone in y: x=2l-y
    rz=[2*tep-tT[e]-2*B.lT*k[e] -k3[e]+(2*B.l-Xp[e])*k[e]*B.c-k[e]*k[e]*k1[e]-k[e]*(2*Ql-Qf[e]) for e in range(N)]
    S,Sl=cum(rho,B.h)
    # int_l^x rho = int_y^l rz
    I,Il=cum(rz,B.h); SZ=[Sl+Il-I[e] for e in range(N)]
    d2=lambda P:[(P[e].derivative().derivative())*(1/B.h[e]**2) for e in range(N)]
    a,b=norm2(B,S,SZ); n1=(a+b).sqrt(); a,b=norm2(B,S,SZ,extra=dphi); n2=(a+b).sqrt()
    a,b=norm2(B,d2(rho),d2(rz),a=4,z8=True); n3=(a+b).sqrt()
    return n1,n2,n3,B.lT-B.c*B.l+Ql,tep,b.sqrt()
def c1n(i,s):
    B=Base(i,s); N=B.N; Xp=[arb_poly([B.x[e],B.h[e]]) for e in range(N)]; k=B.k; K=[[B.kd(e,m) for e in range(N)] for m in range(5)]
    Xz=[2*B.l-p for p in Xp]; o={}
    q=lambda *a,**w:(lambda t:(t[0]+t[1]).sqrt())(norm2(B,*a,**w))
    o['dk']=q(K[1],K[1],p=-1); o['xk']=q([Xp[e]*k[e] for e in range(N)],[Xz[e]*k[e] for e in range(N)]); o['kw']=q(k,k)
    o['qR']=q(K[2],K[2],a=4,z8=True); o['qF']=q([Xp[e]*K[4][e]+4*K[3][e] for e in range(N)],[Xz[e]*K[4][e]-4*K[3][e] for e in range(N)],a=4,z8=True)
    return o,B
def rows(i,s):
    """|k_j| sg^{(j+1)/2} on [0,1.9 l]: sup by subdivision, here values at x=1.9l and a grid"""
    B=Base(i,s); r=[]
    for j in range(5):
        best=(arb(0),0)
        for e in range(B.N):
            p=B.kd(e,j)
            for q in range(9):
                u=arb(q)/8; y=B.x[e]+B.h[e]*u; v=abs(p(u))
                for X in ([y,2*B.l-y] if y*10>=B.l else [y]):
                    w=v*sg(X)**(arb(j+1)/2)
                    if float(w.mid())>float(best[0].mid()): best=(w,float(X.mid()))
        y=B.l/10; e=[e for e in range(B.N) if B.x[e]<=y][-1]; u=(y-B.x[e])/B.h[e]; w=abs(B.kd(e,j)(u))*sg(B.l*19/10)**(arb(j+1)/2)
        r.append((w.str(9),best[0].str(9),round(best[1],2)))
    return r
if __name__=='__main__':
    w,i=sys.argv[1],int(sys.argv[2])
    for s in sys.argv[3:]:
        s=arb(982986695892350)/arb(2)**50 if s=='a' else arb(float(s)) 
        if w=='c3': print(i,s.str(6),[v.str(9) for v in c3(i,s)],flush=True)
        if w=='c1n': o,B=c1n(i,s); print(i,s.str(6),{k:v.str(9) for k,v in o.items()},B.c.str(14),flush=True)
        if w=='rows': print(i,s.str(6),*rows(i,s),sep='\n ',flush=True)
