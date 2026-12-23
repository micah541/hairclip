"""FLOAT recheck (point values, 160 bit, Gauss quadrature; no enclosure) of the residual norms R2,Rs,R1,RIs: r = Im(conj T dW/dtau|_x) - (-k_xx + c p - b sin th), 4-point time difference of own march."""
import sys,os; sys.path.insert(0,'.'); from outer import *; from flint import acb; ctx.prec=160
GL=[arb.legendre_p_root(24,k,weight=True) for k in range(24)]
class Base:
    def __init__(s,W,t,xmax=75.):
        B=W.at(arb(t)); s.B=B; s.E=[]; th=-arb.pi()/2; G=acb(-DS1)
        for E in B.els:
            if float(E.x.mid())>xmax: break
            c=[z.mid() for z in E.ser(0.,0.,0,12)]; P=arb_poly(c); h=E.h.mid(); T=(P.integral()*h+th); s.E.append((E.x.mid(),h,P,T,G)); G=s.G(len(s.E)-1,arb(1)); th=T(arb(1)).mid()
        s.xs=[float(e[0]) for e in s.E]
    def G(s,i,u):
        x,h,P,T,G=s.E[i]; m=max(1,int(np.ceil(float(h)*float(u)/.5))); r=acb(0)
        for j in range(m):
            for z,w in GL: a=T((j+(1+z)/2)*u/m); r+=acb(a.cos(),a.sin())*w
        r=G+r*u*h/(2*m); return acb(r.real.mid(),r.imag.mid())
    def at(s,x):
        i=max(0,int(np.searchsorted(s.xs,float(x.mid()),side='right'))-1); X,h,P,T,G=s.E[i]; u=((x-X)/h).mid(); return s.G(i,u),T(u).mid(),P(u).mid(),(P.derivative()(u)/h).mid()

def Sm(z): z=min(1.,max(0.,z)); return z**4*(35-84*z+70*z*z-20*z**3)
def run(sl,ts,xmax):
    W=Whole(sl); n=json.load(open(S4+'p2/t6c/residuals.json'))['per_slab'][sl-2]['norms']; best=[0.]*4; dl=arb(2)**-20; g=[arb.legendre_p_root(8,k,weight=True) for k in range(8)]
    NQ=int(os.environ.get('NQ','14')); g=[arb.legendre_p_root(NQ,k,weight=True) for k in range(NQ)]
    for t in ts:
        BB=[(Base(W,arb(t)+j*dl,xmax+2),w) for j,w in ((-2,1),(-1,-8),(1,8),(2,-1))]; C=Base(W,arb(t),xmax+2); X=[];w_=[];R=[]; kn=C.xs+[float((C.E[-1][0]+C.E[-1][1]).mid())]; ed=[]
        for a,b in zip(kn,kn[1:]): ed+=[a+(b-a)*i/4 for i in range(4)]
        ed=[z for z in ed if z<=xmax]
        for a,b in zip(ed,ed[1:]):
            for z,w in g:
                x=((arb(a)+arb(b))/2+z*(arb(b)-arb(a))/2).mid(); G,th,k,k1=C.at(x); i=max(0,int(np.searchsorted(C.xs,float(x),side='right'))-1); X0,h,P,_,_=C.E[i]; kpp=P.derivative().derivative()(((x-X0)/h).mid())/h**2
                d=sum((q.at(x)[0]*v for q,v in BB),acb(0))/(12*dl)*2/W.dt; T=acb(th.cos(),-th.sin()); r=(T*d).imag-(-kpp+C.B.c*(T*G).imag+C.B.b*T.imag); X.append(float(x));w_.append(float(w)*(b-a)/2);R.append(float(r.mid()))
        X,w_,R=map(np.array,(X,w_,R)); N=len(ed)-1; S1=np.zeros(NQ*N);S2=np.zeros(NQ*N);s1=s2=0.
        zz=np.array([float(z) for z,_ in g]); V=np.polynomial.legendre.legvander(zz,NQ-1); iV=np.linalg.inv(V)
        for e in range(N):
            I=slice(NQ*e,NQ*e+NQ); hh=(ed[e+1]-ed[e])/2
            def cum(f): p=np.polynomial.legendre.legint(iV@f,lbnd=-1)*hh; return np.polynomial.legendre.legval(zz,p),np.polynomial.legendre.legval(1.,p)
            c,e1=cum(R[I]); S1[I]=s1+c; s1n=s1+e1; c,e2=cum(S1[I]); S2[I]=s2+c; s1=s1n; s2+=e2
        rho=np.exp(-(1+X*X)**(2/3)/4)*(X<=34.25); zt=np.array([Sm((x-10.25)/6) for x in X]); Wt=(1+X*X)**-2.; rx=np.concatenate([np.polynomial.legendre.legval(zz,np.polynomial.legendre.legder(iV@R[NQ*e:NQ*e+NQ]))/((ed[e+1]-ed[e])/2) for e in range(N)])
        v=[(w_@(rho*S2**2))**.5,(w_@(rho*R**2))**.5,(w_@(Wt*zt**2*S1**2))**.5,(w_@(Wt*zt**2*rx**2))**.5]; best=[max(a,b) for a,b in zip(best,v)]
        k=(X>9.25)&(X<17.25); print(sl,'tc',t,'R2 Rs R1 RIs',['%.3e'%a for a in v],'local ||r|| %.3e'%((w_[k]@R[k]**2)**.5),flush=True)
    print('slab',sl,'own/pinned',['%.4f'%(b/n[q]) for b,q in zip(best,('R2','Rs','R1','RIs'))],flush=True)
if __name__=='__main__': run(int(sys.argv[1]),[float(v) for v in sys.argv[3:]],float(sys.argv[2]))
