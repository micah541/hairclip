"""NumSpectral.theta: own proof of  <Lv,v>_rho + th|v''|^2 <= -om|v|^2  for v in SpecClass, v _|_ f1,f2,f3 (th = 1-1/thFM, om = thOmega).
Method (own): Riccati matrix inequality for the constrained form, no operator theory.
  With a=sqrt(rho)v, b=sqrt(rho)v', c=sqrt(rho)v'', z_i(x)=int_0^x rho v g_i (g_i a fixed basis of span f1,f2,f3):
    a'=b-(ph'/2)a, b'=c-(ph'/2)b, z_i'=sqrt(rho)g_i a;
  integration by parts (even v: v'(0)=v'''(0)=0; v=v'=v''=v'''=0 at xChi1, C^3 with bounded 4th derivative):
    -<Lv,v>-th|v''|^2-om|v|^2 = int l,  l=(1-th)c^2-2ph' b c+(ph'^2-ph''+k^2)a c+l1 a b-(c0+om)a^2.
  If symmetric W(x) (continuous, piecewise C^1) satisfies  l+d/dx(s^T W s)>=0 for all (s,c), s=(a,b,z), and W_aa(0)>=0, then
    int l >= [s^T W s](0)-[s^T W s](xChi1) = W_aa(0)a(0)^2 >= 0, because s(0)=(a(0),0,0) and s(xChi1)=0 (constraints: z(xChi1)=0).
  W: cubic Hermite interpolant (exact doubles) of a float backward Riccati solution with small slack; the 5x5 Schur complement is checked >0 in arb on every cell."""
import sys,os,json; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import f3; from f3 import *
import numpy as np
ctx.prec=200
R=Rep('theta'); TH=1-1/Q(C2.thFM); OM=Q(C2.thOmega); Rc=1-TH; cl=grid(0,xChi1,1/64); print('theta',float(TH),'omega',float(OM),'cells',len(cl),flush=True)
ddphi=D_(dphi); f3n=lambda x:chi(x)*AD(x)/rho(x)
Gr=[[sum((tint(lambda x:rho(x)*u(x)*v(x),a,b,10) for a,b in IN),arb(0)) for v in (f1,f2,f3n)] for u in (f1,f2,f3n)]
Lc=np.linalg.cholesky(np.array([[float(z) for z in r] for r in Gr])); T=np.linalg.inv(Lc)      # orthonormal basis (float combination, exact doubles)
def cof(x):
    """ph', S_a, l1, c0, sqrt(rho)f_i (series lists)"""
    K,M,P_,Q_=k(x),m(x),p(x),q(x); h=dphi(x); r=(-phi(x)/2).exp()
    return [h,(h*h-ddphi(x)+K*K)/2,(5*K*M+Q_/4)/2,arb(1)/4-3*M*M-K*P_,r*f1(x),r*f2(x),r*f3n(x)]
def rhs(W,c,d):
    h,Sa,l1,c0,*f=c; g=T@np.array(f); A=np.zeros((5,5)); A[0,0]=A[1,1]=-h/2; A[0,1]=1; A[2:,0]=g
    Q_=np.zeros((5,5)); Q_[0,0]=-c0-float(OM)-d[0]; Q_[0,1]=Q_[1,0]=l1; Q_[1,1]=-d[1]; Q_[2:,2:]=-d[2]*np.eye(3)
    s=W[1].copy(); s[0]+=Sa; s[1]-=h
    return -(Q_+A.T@W+W@A)+np.outer(s,s)/float(Rc)
def solve(NX,Nz,d,sub=8):
    W=np.diag([NX,NX,Nz,Nz,Nz]).astype(float); nod=[W]; der=[]
    for a,b in reversed(cl):
        x0=arb(((a+b)/2).mid()); c=[[float(z[j]) for j in range(9)] for z in cof(ser(x0,9))]; H=float(b-a)/sub; ev=lambda t:[np.polyval(z[::-1],t) for z in c]
        t=float(b-a)/2; k0=None
        for s in range(sub):
            c1,c2_,c3=ev(t),ev(t-H/2),ev(t-H); k1=rhs(W,c1,d); k0=k1 if k0 is None else k0
            k2=rhs(W-H/2*k1,c2_,d); k3=rhs(W-H/2*k2,c2_,d); k4=rhs(W-H*k3,c3,d); W=W-H/6*(k1+2*k2+2*k3+k4); W=(W+W.T)/2; t-=H
        der.append((k0,rhs(W,c3,d))); nod.append(W)
        if not np.isfinite(W).all() or abs(W).max()>1e9: return None,float(a)
    return nod[::-1],der[::-1]
if __name__=='__main__':
    best=None
    for d in ((3e-3,3e-3,1e-4),(3e-3,1e-3,1e-3),(1e-3,1e-3,1e-5)):
        for Nz in (10,1e2):
            r=solve(2,Nz,d); print(d,Nz,'blow-up at %.2f'%r[1] if r[0] is None else ('W_aa(0)',r[0][0][0,0],'max|W|',max(abs(w).max() for w in r[0])),round(time.time()-R.t,1),flush=True)
            if r[0] is not None and r[0][0][0,0]>0 and best is None: best=(r,d)
        if best: break
    if best is None: R.row('NumSpectral.theta',None,None,None,status='UNDECIDED',note='no float Riccati solution'); sys.exit()
    (nod,der),d=best; TQ=[[Q(Fr(float(z))) for z in r] for r in T]; F_=lambda z:Q(Fr(float(z))); ok=True; mm=1e9; bad=0; ij=[(i,j) for i in range(5) for j in range(i+1)]
    for n,(a,b) in enumerate(cl):
        w=b-a; W0,W1=nod[n],nod[n+1]; D1,D0=der[n]; P0={e:(F_(W0[e]),F_(W1[e]),F_(D0[e])*w,F_(D1[e])*w) for e in ij}
        def M(x):
            t=(x-a)/w; t2=t*t; t3=t2*t; W=[[None]*5 for _ in range(5)]; dW=[[None]*5 for _ in range(5)]
            for (i,j),(y0,y1,e0,e1) in P0.items():
                W[i][j]=W[j][i]=y0*(2*t3-3*t2+1)+y1*(3*t2-2*t3)+e0*(t3-2*t2+t)+e1*(t3-t2)
                dW[i][j]=dW[j][i]=((y1-y0)*6*(t-t2)+e0*(3*t2-4*t+1)+e1*(3*t2-2*t))/w
            h,Sa,l1,c0,*f=cof(x); g=[sum((TQ[i][j]*f[j] for j in range(3)),x*0) for i in range(3)]; Z=x*0
            A=[[-h/2,Z+1,Z,Z,Z],[Z,-h/2,Z,Z,Z]]+[[g[i],Z,Z,Z,Z] for i in range(3)]; s=[W[1][i]+(Sa if i==0 else -h if i==1 else 0) for i in range(5)]; out=[]
            for i,j in ij:
                v=dW[i][j]-s[i]*s[j]/Rc
                for l in range(5):
                    if not A[l][i] is Z: v=v+A[l][i]*W[l][j]
                    if not A[l][j] is Z: v=v+W[i][l]*A[l][j]
                if (i,j)==(0,0): v=v-c0-OM
                if (i,j)==(1,0): v=v+l1
                out.append(v)
            return out
        def test(u,v,dep):
            global bad,mm
            E=tm(M,u,v,6); X=arb_mat([[E[ij.index((max(i,j),min(i,j)))] for j in range(5)] for i in range(5)])
            if pd(X): mm=min(mm,float(X[0,0].lower())); return True
            if dep>=5: bad+=1; print('cell not certified',float(u),float(v),[[X[i,j].str(3) for j in range(5)] for i in range(5)] if bad<3 else '',flush=True); return False
            c_=arb(((u+v)/2).mid()); return test(u,c_,dep+1) and test(c_,v,dep+1)
        ok=test(a,b,0) and ok
        if n%300==0: print('cell',n,float(a),'ok' if ok else 'bad',round(time.time()-R.t,1),flush=True)
        if bad>5: break
    R.row('NumSpectral.theta',None,None,None,status='PASS' if ok and nod[0][0,0]>0 else 'UNDECIDED',note='Riccati certificate, %d cells, W_aa(0)=%.4g, slack %s, min diag %.2g; also holds for the stated form with this slack'%(len(cl),nod[0][0,0],d,mm))
