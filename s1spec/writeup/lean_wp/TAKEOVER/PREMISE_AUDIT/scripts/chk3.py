"""Spectral group: u3, gb, q2lead by exact adjoint functions; theta by own Galerkin (B-splines deg 7, float64)."""
exec(open('chk2.py').read().split("if __name__=='__main__':")[0])
import numpy as np
from flint import arb_mat
N8=9
def Lser(v,x):  # L v at x as series (loses 4 orders)
    k,m,p,q,th=prof(x,N8); d=[v]
    for _ in range(4): d.append(D(d[-1]))
    n=d[4].prec; t=lambda s:S_([cf(s,i) for i in range(n)],n)
    k,m,p,q=map(t,(k,m,p,q)); d=[t(z) for z in d]
    return -d[4]-k**2*d[2]-(5*k*m+q/4)*d[1]+(arb(1)/4-3*m**2-k*p)*d[0]
def LT(v,x):  # rho^{-1} L^T(rho v)
    k,m,p,q,th=prof(x,N8); r=rho(x,N8); w=r*v
    def dd(s,j):
        for _ in range(j): s=D(s)
        return s
    a=dd(k**2*w,2);b=dd((5*k*m+q/4)*w,1);e=dd(w,4); return cf((-cf(e,0)-cf(a,0)+cf(b,0)+(arb(1)/4-3*m[0]**2-k[0]*p[0])*w[0])/r[0],0)
def DR(v,x):
    r=rho(x,N8); w=r*D(D(v)) if False else None
    d2=D(D(v)); r7=S_([cf(r,i) for i in range(d2.prec)],d2.prec); return cf(D(D(r7*d2)),0)/r[0]
def f1s(x): return chi(x,N8)*prof(x,N8)[2]
def f2s(x): return -chi(x,N8)*prof(x,N8)[4].sin()
if __name__=='__main__':
    # scale f3 so that nf3 matches certificate mid g33 (scale is only fixed by the script's initial data)
    n3=ipr(f3v).sqrt(); g33=ipr(g0,f3v); tgt=(arb(float(M['g33Plo']))+arb(float(M['g33Phi'])))/2; sc=(tgt/g33).mid(); print('scale',float(sc),'nf3 then',float(n3*abs(sc)))
    rec('nf3 (scale by mid g33P)',n3*abs(sc),M['nf3'])
    F0=[dj(Wser(0,4)*phi(0,4).exp(),j)*sc for j in range(4)]; cFf=(8-STIP)/arb(fmpq(2884857583980813,281474976710656)); LF=4*cFf
    aa=F0[1]*cFf; bb=cFf**3*F0[3]+cFf*F0[1]*24/16
    def eta(x,n):
        s=X(x,n)/LF
        if float(x)>=float(LF): return S_([0],n),S_([0],n)
        z=(1-s*s)**4; return 4*s*z,64*s**3*z/6
    def f3s(x):
        e1,e3=eta(x,N8); return chi(x,N8)*Fs(x,N8)*sc-aa*e1-bb*e3
    B3=sorted(HB+[LF],key=float)
    u3=lambda x: LT(f3s(x),x)-LAMT*f3s(x)[0]
    rec('EPS1 |u3|',ipr(u3,brk=B3).sqrt(),C2['EPS1']); rec('XU3 |<u3,g0>|',abs(ipr(u3,g0,brk=B3)),C2['XU3'])
    nb=lambda x:x
    print('f3 with bumps: <f1,f3>',float(ipr(f1,lambda x:f3s(x)[0],brk=B3)),'<f2,f3>',float(ipr(f2,lambda x:f3s(x)[0],brk=B3)),'g13',float(M['g13']),'g23',float(M['g23']))
    l1f=lambda x:LT(f1s(x),x); l2f=lambda x:LT(f2s(x),x); d1=lambda x:DR(f1s(x),x); d2=lambda x:DR(f2s(x),x)
    G=arb_mat([[ipr(f1),ipr(f1,f2)],[ipr(f1,f2),ipr(f2)]]); Gi=G.inv()
    fs=[l1f,l2f,d1,d2]; pr=[[ipr(f,f1),ipr(f,f2)] for f in fs]
    def gp(i,j):
        s=ipr(fs[i],fs[j])
        for a in range(2):
            for b in range(2): s-=pr[i][a]*Gi[a,b]*pr[j][b]
        return s
    K=[[gp(i,j) for j in range(4)] for i in range(4)]
    mem('gp00',K[0][0]);mem('gp01',K[0][1]);mem('gp11',K[1][1])
    # q2: Q(v)=-(y1<v,d1>+y2<v,d2>), y=Gi*(<v,l1>,<v,l2>) ; form matrix S on functionals; max eig of K^{1/2} S K^{1/2} = eig(S K)
    S=np.zeros((4,4))
    for i in range(2):
        for j in range(2): S[2+i,j]-=float(Gi[i,j])/2; S[j,2+i]-=float(Gi[i,j])/2
    ev=np.linalg.eigvals(S@np.array([[float(z) for z in r] for r in K])).real; rec('MODE2 (q2lead)',max(ev),C2['MODE2'])
    # theta Galerkin
    Xe=float(XC1); 
    for h in (0.8,0.5):
        deg=7; nk=int(round(Xe/h)); hh=Xe/nk; kn=np.arange(-deg,nk+deg+1)*hh; kn[deg+nk]=Xe
        gx,gw=np.polynomial.legendre.leggauss(10); pts=[];wt=[]
        br=sorted(set([i*hh for i in range(nk)]+[Xe,float(XC0)]))
        for a,b in zip(br,br[1:]): pts+=list((a+b)/2+(b-a)/2*gx); wt+=list((b-a)/2*gw)
        pts=np.array(pts);wt=np.array(wt); pr0=[prof(x,1) for x in pts]; k,m,p,q=[np.array([float(z[i][0]) for z in pr0]) for i in range(4)]; th=np.array([float(z[4][0]) for z in pr0])
        r=np.array([float(rho(x,1)[0]) for x in pts])
        def bsp(j,x,der,d=deg):
            if der>0: return d*(bsp(j,x,der-1,d-1)/(kn[j+d]-kn[j])-bsp(j+1,x,der-1,d-1)/(kn[j+d+1]-kn[j+1]))
            if d==0: return ((x>=kn[j])&(x<kn[j+1])).astype(float)
            return (x-kn[j])/(kn[j+d]-kn[j])*bsp(j,x,0,d-1)+(kn[j+d+1]-x)/(kn[j+d+1]-kn[j+1])*bsp(j+1,x,0,d-1)
        nb=nk+deg; BB=[]
        # reflect for evenness: basis b_j + b_{-j}; index j support [kn_j,kn_{j+8}], centre (j+4-7)h -> centre c=j-3
        for j in range(nk+deg-deg):   # supports ending <= Xe  : j+8<=nk+7 -> vanish at Xe to C^6
            c=j+4-deg
            if c<0: continue
            js=[j] if c==0 else [j]+([deg-4-c] if deg-4-c>=0 else [])
            BB.append(js)
        Bd=[np.array([sum(bsp(j,pts,d) for j in js) for js in BB]) for d in range(5)]
        Lv=-Bd[4]-k**2*Bd[2]-(5*k*m+q/4)*Bd[1]+(.25-3*m**2-k*p)*Bd[0]
        w=r*wt; Ms=(Bd[0]*w)@Bd[0].T; A=(Lv*w)@Bd[0].T; A=(A+A.T)/2; T2=(Bd[2]*w)@Bd[2].T
        ch=np.array([float(chi(x,1)[0]) for x in pts]); ff=[ch*p,-ch*np.sin(th),np.array([float(f3s(x)[0]) for x in pts])]
        dg=1/np.sqrt(np.diag(Ms)); Ms=Ms*dg*dg[:,None];A=A*dg*dg[:,None];T2=T2*dg*dg[:,None]; Cc=np.array([(Bd[0]*w)@f*dg for f in ff])
        U,s,Vt=np.linalg.svd(Cc); Z=Vt[3:].T; Mz=Z.T@Ms@Z; 
        ew,EV=np.linalg.eigh(Mz); keep=ew>1e-13*ew.max(); R=EV[:,keep]/np.sqrt(ew[keep])
        top=lambda Q:np.linalg.eigvalsh(R.T@Z.T@Q@Z@R).max()
        print('h',h,'dim',R.shape,'sup <Lv,v>/|v|^2 on perp',top(A),' sup (<Lv,v>+|v2|^2/9)/|v|^2',top(A+T2/9),'need <= -0.03125')
        rec('theta h=%s'%h,-top(A+T2/9),Fraction('0.03125'),'down')
        A0=np.linalg.eigvals(np.linalg.solve(Ms,(Lv*w@Bd[0].T).T*dg*dg[:,None])); print('spectrum L (galerkin) top',np.sort(A0.real)[-5:])
    json.dump(res,open(HERE+'/../out_chk3.json','w'),indent=1)
