"""own adjoint function: W solves  W'''' = -k^2 W'' + (k m + q/4) W' + (1/2 - lam) W   (L^T W = lam W, derived by hand from Lop;
checked symbolically below), W(0)=1, W'(0)=W'''(0)=0, W''(0)=c2, with exact rational (c2, lam) from a non-rigorous shooting at x=60.
F := W/rho is smooth, F'(0)=F'''(0)=0, so in the Lean construction f3Of S F the bump terms vanish: f3 = scale * chi * W / rho on x>=0.
Any exact choice is admissible (IsF3Def leaves F free); the enclosure of W is rigorous (Taylor with remainder)."""
import sys,os,pickle,time; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from flint import arb,arb_series,arb_poly,arb_mat,ctx,fmpq
import base
from base import S,Q,SCR,arb_series
N=60; ctx.prec=700; ctx.cap=N+4; HX=fmpq(1,16)
def coeffs(tb,i):
    """Taylor coefficients (order N+2) of a2=-k^2, a1=km+q/4 at x_i+tb (tb ball or point), piece i"""
    P=[arb_poly(S.c[i][j])(arb_poly([tb,1])) for j in (0,1,3)]
    k,m,q=[arb_series([p[j] for j in range(N+3)],N+3) for p in P]
    return -(k*k),k*m+q/4
def rec(w,a2,a1,a0,n):
    """fill Taylor coefficients of W up to n from the first four"""
    w=list(w)
    for j in range(n-3):
        s=a0*w[j]
        for i in range(j+1): s=s+a2[j-i]*w[i+2]*(i+1)*(i+2)+a1[j-i]*w[i+1]*(i+1)
        w.append(s/((j+1)*(j+2)*(j+3)*(j+4)))
    return w
def run(c2,lam,X,var=False,keep=None):
    n=int(X*16); h=arb(HX); a0=arb(1)/2-lam; I=arb(arb(h/2).mid(),arb(h/2).mid())
    V=[[arb(1),arb(0),c2/2,arb(0)]]+([[arb(0),arb(0),arb(1)/2,arb(0)],[arb(0)]*4] if var else [])
    for i in range(n):
        A2,A1=coeffs(arb(0),i); new=[]
        ws=[rec(v,A2,A1,a0,N) for v in V]
        if var:   # derivative in lam: source -W
            v=V[2]; w=list(v)
            for j in range(N-3):
                s=a0*w[j]-ws[0][j]
                for l in range(j+1): s=s+A2[j-l]*w[l+2]*(l+1)*(l+2)+A1[j-l]*w[l+1]*(l+1)
                w.append(s/((j+1)*(j+2)*(j+3)*(j+4)))
            ws[2]=w
        rem=None
        if keep is not None:
            B2,B1=coeffs(I,i); d=[ws[0][0],ws[0][1],2*ws[0][2],6*ws[0][3]]
            f=lambda u:[u[1],u[2],u[3],B2[0]*u[2]+B1[0]*u[1]+a0*u[0]]
            U=[x+I*y for x,y in zip(d,f(d))]
            for it in range(60):
                T=[x+I*y for x,y in zip(d,f(U))]
                if all(u.contains(t) for u,t in zip(U,T)): break
                U=[arb(t.mid(),t.rad()*arb('1.2')+u.rad()*arb('0.1')+arb('1e-200')) for t,u in zip(T,U)]
            else: raise RuntimeError('apriori')
            wb=rec([U[0],U[1],U[2]/2,U[3]/6],B2,B1,a0,N+1); rem=wb[N+1]; ws[0].append(rem); keep.append(ws[0])
        for w in ws:
            r=[]
            for d_ in range(4):
                s=arb(0)
                for j in range(len(w)-1,d_-1,-1):
                    b=1
                    for t in range(d_): b=b*(j-t)//(t+1)
                    s=s*h+w[j]*b if True else s
                r.append(s)
            new.append(r)
        V=new
    return V
if __name__=='__main__':
    import sympy as sp
    x=sp.Symbol('x'); k,q,W=[sp.Function(z)(x) for z in 'kqW']; m=k.diff(x); p=4*m.diff(x)
    sub=lambda e:sp.expand(e.doit().subs(q.diff(x),1+k*p).doit())
    LT=-W.diff(x,4)-(k**2*W).diff(x,2)+((5*k*m+q/4)*W).diff(x)+(sp.Rational(1,4)-3*m**2-k*p)*W
    assert sub(LT-(-W.diff(x,4)-k**2*W.diff(x,2)+(k*m+q/4)*W.diff(x)+W/2))==0; print('adjoint form checked')
    t=time.time(); c2,lam=arb(0),arb('-0.2561532224577463')      # start: slowData lamt; c2 kills W(12) at this lam
    V=run(c2,lam,26,True); c2=arb((-V[0][0]/V[1][0]).mid()); print('start c2',c2.str(12),round(time.time()-t,1),flush=True)
    for X in (26,60):
        ok=0
        for it in range(40):
            V=run(c2,lam,X,True); (a,b),(c,d),(e,f)=[(v[0],v[1]) for v in V]; D=c*f-d*e; dc=(a*f-b*e)/D; dl=(c*b-d*a)/D
            c2=arb((c2-dc).mid()); lam=arb((lam-dl).mid()); ok=ok+1 if max(abs(float(dc)),abs(float(dl)))<(1e-9 if X==26 else 1e-60) else 0
            if ok==2: break
        print(X,it,c2.str(20),lam.str(20),float(dc),float(dl),round(time.time()-t,1),flush=True)
    c2=arb(c2.str(150,radius=False)); 
    lam=arb(lam.str(150,radius=False)); keep=[]; run(c2,lam,36,keep=keep)
    ctx.prec=260
    pickle.dump(dict(c2=c2.str(150,radius=False),lam=lam.str(150,radius=False),pieces=[[(z.mid().str(60,radius=False),float(z.rad().upper())*(1+1e-9)+1e-300) for z in w] for w in keep]),open(SCR+'adj.pkl','wb'))
    print('W(20),W(32)',float(keep[320][0]),float(keep[512][0]),float(keep[512][0].rad()),time.time()-t)
