"""usage: nl0run.py f3|lin|strip|gam|rem   float samples of Cert2I.g0norm,u3n,u3g,h2c and Nl0Num (own model nl0own.py)"""
import sys; W=sys.argv[1]; exec(open('nl0own.py').read())
mc=rd('ModM/Const.lean'); mc=mc[mc.index('def modC'):]; LC={m[1]:float(m[2]) for m in re.finditer(r'^  (\w+) := (-?[\d.e+-]+)',mc,re.M)}
ec=rd('E02S/Const.lean'); ec=ec[ec.index('def e02C'):]; EC={m[1]:float(m[2]) for m in re.finditer(r'^  (\w+) := (-?[\d.e+-]+)',ec,re.M)}
def rep(n,v,l): print('%-14s val %.9g lit %.9g ratio-1 %+.2e %s'%(n,v,l,v/l-1,'***' if v>l else ''),flush=True)
w=Wt*V[:,3]; g0v=V[:,4]*P3
if W=='f3':
    rep('g0norm',float((w*g0v**2).sum())**.5,EC['N3E2']); rep('h2c',abs(float((w*V[:,4]*h2(X,0)*V[:,2]).sum())),LC['h2chi'])
    Xs,Ws=quad(0,X1_,160); u=[]
    for x in Xs:
        if LF<x<X0_ : u.append((0.,0.)); continue
        n=6; r=rhos(x,n); f=f3s(x,n)*r; k,m,p,qq=[z[0] for z in prof(x,1)]; d=list(f)+[arb(0)]*n
        v=(-d[4]*24-k*k*d[2]*2+(k*m+qq/4)*d[1]+(arb(1)/2-LT)*d[0])/r[0]; u.append((float(v),float(r[0])))
    u=np.array(u); rep('u3n',float((Ws*u[:,1]*u[:,0]**2).sum())**.5,EC['EPS1']); rep('u3g',abs(float((Ws*u[:,1]*u[:,0]*V[:,4]*P3).sum())),EC['XU3'])
# ---- H (from the block formula of HDefs.lean) and Psi_i
m00,m01,m11,c0,c1=[float((w*V[:,i]*V[:,j]).sum()) for i,j in((0,0),(0,1),(1,1),(0,2),(1,2))]; r0,r1,g33=[float((w*g0v*V[:,i]).sum()) for i in range(3)]
c0=c1=0. # <f1,f3>,<f2,f3> are 4e-15, 1e-12 in the model: noise level of the data; negligible for the sizes below
E=np.array([[m00,m01,r0],[m01,m11,r1],[c0,c1,g33]]); Hm=np.linalg.inv(E); print('H',Hm.tolist())
gor=rd('GraphOpDefs.lean'); CC={}
for m in re.finditer(r'def (c\d\d\d) \(Ji al k m p q u0 u1 : ℝ\) : ℝ :=\n  (.*)\n',gor): CC[m[1]]=compile(re.sub(r'(?<![\w.])(\d+) ?/ ?(\d+)',r'(arb(\1)/\2)',m[2]).replace('^','**'),m[1],'eval')
assert len(CC)==7
NMS=tuple(CC)
def cf(P,u0,u1,n,names=NMS):
    k,m,p,qq=P; al=1-k*u0; Ji=1/(al*al+u1*u1).sqrt(); return {z:eval(CC[z],dict(arb=arb,Ji=Ji,al=al,k=k,m=m,p=p,q=qq,u0=u0,u1=u1)) for z in names}
def tr(s,n): l=list(s)[:n]; return se(l+[arb(0)]*(n-len(l)),n)
def der(s,j,n):
    l=list(s)+[arb(0)]*(n+j+2); return se([l[i+j]*(fa(i+j)//fa(i)) for i in range(n)],n)
class P_:
    def __init__(s,x,n):   # n: length of the x-series available for the top slow jet
        s.n=n; s.x=x; s.prof=prof(x,n); s.P=[se([arb(z)/fa(i) for i,z in enumerate([float(psi3(float(x),d)[0]) for d in range(j,min(7,j+n))])]+[0]*max(0,n-max(0,7-j)),n) for j in range(5)]
        s.H=[se([arb(z)/fa(i) for i,z in enumerate([float(h2(float(x),d)[0]) for d in range(j,min(7,j+n))])]+[0]*max(0,n-max(0,7-j)),n) for j in range(5)]
        r=rhos(x,n)*chis(x,n); f=[tr(z,n) for z in fs(x,n)]; s.Psi=[tr(r*(f[0]*Hm[i][0]+f[1]*Hm[i][1]+f[2]*Hm[i][2]),n) for i in range(3)]; s.rho=float(rhos(x,1)[0])
    def a(s,al): return [s.P[j]*al+s.H[j]*al*al for j in range(5)]
def dCs(p,al):
    """d_iF at a minus at 0, i<5, as x-series.  F affine in u3,u4; u0,u1 partials by central differences h=1e-25"""
    n=p.n; h=arb(10)**-25
    def F(U,z0,z1): c=cf(p.prof,U[0]+z0,U[1]+z1,n); k,m,P,qq=p.prof; return c['c000']+c['c100']*U[2]+c['c010']*U[3]+c['c001']*U[4]+c['c110']*U[2]*U[3]+c['c200']*U[2]*U[2]+c['c300']*U[2]*U[2]*U[2]+(P+(U[0]+z0)-(U[1]+z1)*qq/(1-k*(U[0]+z0)))/4
    o=[]
    for U in (p.a(al),[se([0]*n,n)]*5):
        c=cf(p.prof,U[0],U[1],n); o.append([(F(U,h,0)-F(U,-h,0))/(2*h),(F(U,0,h)-F(U,0,-h))/(2*h),c['c100']+2*c['c200']*U[2]+3*c['c300']*U[2]*U[2]+c['c110']*U[3],c['c010']+c['c110']*U[2],c['c001']])
    return [x-y for x,y in zip(*o)]
def Lam(p,al):
    d=dCs(p,al); return [sum(((-1)**i*(tr(d[i]*ps,p.n)[i])*fa(i) for i in range(5)),arb(0)) for ps in p.Psi]
if W in('lin','strip'):
    if W=='lin': Y,Wy=quad(0,X0_,70)
    else: Y,Wy=gl(float(X0_),float(X1_),40,tuple(BR))
    h=arb(10)**-20; L1=[];M2=[];R=[]
    for x in Y:
        p=P_(arb(x),6); z=[arb(0)]*3; a,b=Lam(p,h),Lam(p,-h); L1.append([float((u-v)/(2*h)) for u,v in zip(a,b)]); R.append(p.rho); mm=[0.]*3
        if len(L1)%4==0 or W=='strip':
            for al in(-5e-4,5e-4):
                A_=arb(al); f0,f1,f2=Lam(p,A_),Lam(p,A_+h),Lam(p,A_-h); mm=[max(u,abs(float((y-2*x_+z_)/(h*h)))/2) for u,x_,y,z_ in zip(mm,f0,f1,f2)]
        M2.append(mm)
    L1,M2,R=np.array(L1),np.array(M2),np.array(R)
    if W=='lin':
        N1=np.sqrt((Wy[:,None]*L1**2/R[:,None]).sum(0)); I=np.arange(len(Y))%4==3; N2=np.sqrt(np.array([np.interp(Y,Y[I],M2[I,i]) for i in range(3)]).T**2*(Wy/R)[:,None]); N2=np.sqrt((N2**2).sum(0))
        print('N1',N1,'N2 (sampled)',N2); 
        for i in range(3): rep('mI%d'%i,N1[i]+5e-4*N2[i],LC['mI%d'%i])
        I=abs((Wy*L1[:,0]*L1[:,1]/R).sum()); rep('offab',I+5e-4*(N1[0]*N2[1]+N1[1]*N2[0])+25e-8*N2[0]*N2[1],LC['offab'])
    else:
        for i in range(3): rep('sl%d'%i,(Wy*abs(L1[:,i])).sum()+5e-4*(Wy*M2[:,i]).sum(),LC['sl%d'%i])
# ---- QR literal (terms of Rr linear in z and not seen by the second derivatives are left out)
HZ=arb(10)**-20
def QRf(p,al):
    U=p.a(al); n=p.n; cache={}
    def c4(z0,z1): 
        K=(str(z0),str(z1)); 
        if K not in cache: cache[K]=cf(p.prof,U[0]+z0,U[1]+z1,n)
        return cache[K]
    b=c4(arb(0),arb(0)); 
    def YD4(z0,z1): d=c4(z0,z1)['c001']-b['c001']; return [tr(d*ps,n) for ps in p.Psi]
    def D3(z0,z1,z2): c=c4(z0,z1); return c['c010']+c['c110']*(U[2]+z2)-b['c010']-b['c110']*U[2]
    dd=lambda a,b_:[(u-v)/(2*HZ) for u,v in zip(a,b_)]
    def Th(z0,z1,z2):
        d=D3(z0,z1,z2); y=YD4(z0,z1); y0=dd(YD4(z0+HZ,z1),YD4(z0-HZ,z1)); y1=dd(YD4(z0,z1+HZ),YD4(z0,z1-HZ)); return [tr(ps*d-der(y[i],1,n)-y0[i]*z1-y1[i]*z2,n) for i,ps in enumerate(p.Psi)]
    def Pq(z0,z1,z2): a,b_=Th(z0,z1,arb(0)),Th(z0,z1,arb(1)); return [u*z2+(v-u)*z2*z2/2 for u,v in zip(a,b_)]
    def QR(z0,z1,z2):
        c=c4(z0,z1); u2=U[2]+z2; k,m,P,qq=p.prof; F=c['c000']+c['c100']*u2+c['c010']*U[3]+c['c001']*U[4]+c['c110']*u2*U[3]+c['c200']*u2*u2+c['c300']*u2*u2*u2-(U[1]+z1)*qq/(4*(1-k*(U[0]+z0)))
        q0=Pq(z0,z1,z2); d0=dd(Pq(z0+HZ,z1,z2),Pq(z0-HZ,z1,z2)); d1=dd(Pq(z0,z1+HZ,z2),Pq(z0,z1-HZ,z2)); return [mid((F*ps)[0]-q0[i][1]-d0[i][0]*z1-d1[i][0]*z2) for i,ps in enumerate(p.Psi)]
    return QR
K_=arb(10)**-9
def Qk(QR,l):  # Q0,Q1,Q2 as functions of z0,z1
    if l==0: return lambda a,b:QR(a,b,arb(0))
    if l==1: return lambda a,b:[(u-v)/(2*K_) for u,v in zip(QR(a,b,K_),QR(a,b,-K_))]
    return lambda a,b:[(u-2*o+v)/(2*K_*K_) for u,o,v in zip(QR(a,b,K_),QR(a,b,arb(0)),QR(a,b,-K_))]
STN={0:{0:1.},1:{-1:-.5,1:.5},2:{-1:1.,0:-2.,1:1.},3:{-2:-.5,-1:1.,1:-1.,2:.5}}
def pd(f,i,j,z0,z1):
    s=[arb(0)]*3
    for a,ca in STN[i].items():
        for b,cb in STN[j].items(): s=[u+arb(ca*cb)*v for u,v in zip(s,f(z0+a*K_,z1+b*K_))]
    return [float(u/K_**(i+j)) for u in s]
if W in('gam','rem'):
    part=sys.argv[2]; ok={}; zz=arb(1)/50; z=arb(0); N=int(sys.argv[3])
    Y=np.concatenate([np.linspace(1e-6,float(X0_)-1e-9,N)]) if part=='core' else None
    if part=='strip': Y,Wy=gl(float(X0_),float(X1_),N,())
    S={}
    for iy,x in enumerate(Y):
        p=P_(arb(x),4); r=p.rho if part=='core' else 1.; mx={}
        for al in(-5e-4,5e-4):
            QR=QRf(p,arb(al)); q0,q1,q2=Qk(QR,0),Qk(QR,1),Qk(QR,2)
            if W=='gam':
                G={'00':[v/2 for v in pd(q0,2,0,z,z)],'01':pd(q0,1,1,z,z),'11':[v/2 for v in pd(q0,0,2,z,z)],'02':pd(q1,1,0,z,z),'12':pd(q1,0,1,z,z),'22':pd(q2,0,0,z,z)}
                for g,v in G.items():
                    for i in range(3): kk=('gq' if part=='core' else 'sg')+'%d_%s'%(i,g)+('' if part=='core' else '@%g'%al); mx[kk]=max(mx.get(kk,0),abs(v[i])/r)
            else:
                for (s0,s1) in ((1,1),(1,-1),(-1,1),(-1,-1)):
                    for M,f,tot in((3,q0,3),(2,q1,2),(1,q2,1)):
                        for s in range(tot+1):
                            v=pd(f,tot-s,s,zz*s0,zz*s1)
                            for i in range(3): kk=('Mc' if part=='core' else 'sM')+'%d_%d'%(i,M); mx[kk]=max(mx.get(kk,0),abs(v[i])/r)
        for kk,v in mx.items(): S[kk]=max(S.get(kk,0),v) if part=='core' else S.get(kk,0)+v*Wy[iy]
    for kk,v in sorted(S.items()): rep(kk,v,LC[kk.split('@')[0]])
