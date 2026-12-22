"""Falsification test (float) of the closure term lists: for random wave packets e on the true base (tc=0) compute the ACTUAL pairings
 E2 = eps<chi(..),D_rho u>, I0, I2 for the linear operator (x = 0) and for N+Q (x1,x2,theta at their box with adverse signs), and E0 for N+Q, against closure43/4c terms
 evaluated at the measured (A,B,D4,V0,V2,V4,W1,W3,V1,V3). A ratio > 1 (nonlinear) or actual > bound (linear) falsifies."""
import sys; sys.dont_write_bytecode=True
exec(open('r6_resid.py').read().split("for sl in map")[0]); exec(open('r9_forms.py').read().split("R=lambda s=1")[0].split("ctx.prec=900")[1].join(["import random,math;NT=4;h=arb(1)#",""]).replace("random.seed(7)","random.seed(11)"))
from flint import arb_series
import random,math,json
C7=json.load(open(S+'t7/constants.json')); NL=json.load(open(S+'p2/v43/out/nl_terms43.json'))['intervals']; LIN=json.load(open(S+'p2/v43/out/lin43.json'))['per_slab']; W7=C7['meta']['weight_consts']
MU,EPS,EI=.036,1e-5,3e-5; rng=np.random.default_rng(5); sl=int(sys.argv[1]); NF=int(sys.argv[2]); ctx.prec=300
B=SlabBase(sl,poldir=S+'t1/polished_v2'); B.mesh.xtip=np.load('xtip_fit.npy'); B._mesh_tms(); B._scalars(); tc=arb(0); CU=Cur(B,tc); ctx.prec=300
c=float(CU.c.mid()); bb=float(CU.b.mid())
def base(x):
    e=CU.loc(x); h_=CU.k[e+1]-CU.k[e]; s=(x-CU.k[e])*2/h_-1; p=CU.p[e]; o=[]
    for j in range(8): o.append(arb((p(s)*(2/h_)**j).mid())); p=p.derivative()
    return o
Sm=np.polynomial.Polynomial([0,0,0,0,35,-84,70,-20]); Ds=[Sm.deriv(m) if m else Sm for m in range(5)]
def cutj(x,a,w,sgn=1):
    u=(x-a)/w; return np.array([(1. if m==0 else 0.) if u>=1 else 0. if u<=0 else Ds[m](u)/w**m for m in range(5)])
def lei(a,b,m): return sum(math.comb(m,i)*a[i]*b[m-i] for i in range(m+1))
XE=32+2.2490776511; T=C7['slabs'][str(sl)]; terms=[r for r in NL if r['slabs'][0]<=sl<=r['slabs'][1]][0]; tb=terms.get('xbar') 
xb=float(max(r['M']['xNL_box'] for r in NL))+T['C3']['Cx_full']*1.7e-12+max(r['M']['xr'] for r in NL); thb=xb/T['C3']['nV_min']
Qc=None; worst={k:(0,None) for k in ('E0','E2','I0','I2')}; wl={}
grid={}
def bdat(x):
    if x not in grid:
        k=base(arb(x)); e=CU.loc(arb(x)); th,_=CU.theta(e,arb(x)); W=CU.W(arb(x)); z=(I*th).exp().conjugate()*W; grid[x]=(k,float(z.real.mid()),float(z.imag.mid()),float(th.cos().mid()),float(th.sin().mid()))
    return grid[x]
Qk=None
xs=np.arange(4,75,.25)+.013
Qv={}; qq=0
import bisect
# Q = int_0^x k'^2
gx=np.linspace(0,76,6001); kk=np.array([float(base(arb(float(t)+1e-9))[1].mid()) for t in gx]); Qi=np.concatenate([[0],np.cumsum((kk[1:]**2+kk[:-1]**2)/2*np.diff(gx))])
for it in range(NF):
    m=rng.uniform(8,48); w=rng.uniform(.8,4); kf=rng.uniform(0,3)/1; ph=rng.uniform(0,6.28); X=xs[(xs>m-7*w)&(xs<m+7*w)]; hx=.25
    rows=[]
    for x in X:
        t=arb_series([arb(float(x-m)),1],prec=7); g=((-t*t/(2*w*w)).exp())*((t*kf+ph).cos()); e=[g[i]*math.factorial(i) for i in range(7)]; rows.append((x,e))
    J=np.array([[float(v.mid()) for v in e] for _,e in rows]); ch=np.array([[ (1. if q==0 else 0)-v for q,v in enumerate(cutj(x,XE-3,3))] for x in X]); ze=np.array([cutj(x,10.25,6) for x in X]); rh=np.exp(-(1+X*X)**(2/3)/4)
    p1=X*(1+X*X)**(-1/3)/3; W=(1+X*X)**-2.; W1=-4*X/(1+X*X); W2=(20*X*X-4)/(1+X*X)**2
    u=np.array([[lei(ch[i],J[i],q) for q in range(5)] for i in range(len(X))]).T; v=np.array([[lei(ze[i],J[i][1:],q) for q in range(5)] for i in range(len(X))]).T
    n=lambda f,wt:math.sqrt((hx*wt*f*f).sum())
    # D_rho u = rho^-1 (rho u'')''
    pp=(1+X*X)**(-1/3)/3-2*X*X/9*(1+X*X)**(-4/3); DR=u[4]-2*p1*u[3]+(p1*p1-pp)*u[2]
    a=dict(A=n(u[0],rh),W1=n(u[1],rh),B=n(u[2],rh),W3=n(u[3],rh),D4=n(u[4],rh),V0=n(v[0],W),V1=n(v[1],W),V2=n(v[2],W),V3=n(v[3],W),V4=n(v[4],W))
    L=math.sqrt(a['A']**2+EPS*a['B']**2+MU*(a['V0']**2+EI*a['V2']**2)); sc=1.7e-12/L; a={k:y*sc for k,y in a.items()}; J=J*sc; u=u*sc; v=v*sc; DR=DR*sc
    adj=W*(v[4]+2*W1*v[3]+W2*v[2])
    # linear operator and derivative
    KJ=np.array([[float(q.mid()) for q in bdat(float(x))[0]] for x in X]).T; Qx=np.interp(X,gx,Qi)
    k0,k1,k2,k3,k4=KJ[:5]; e=J.T; b1=-6*k0*k1+Qx-c*X; b1p=-6*k1**2-6*k0*k2+k1**2-c; c0=-3*k1**2-4*k0*k2; c0p=-10*k1*k2-4*k0*k3
    # sign check of DK: F_lin = -e4-k^2 e2-5kk' e1+c0_e e with c0_e=-3k'^2-4kk''... DK = +c0_e e
    Le=-e[4]-k0**2*e[2]+b1*e[1]+(c0+c)*e[0]; Lp=-e[5]-k0**2*e[3]-2*k0*k1*e[2]+b1*e[2]+b1p*e[1]+(c0+c)*e[1]+c0p*e[0]
    st=T['strip']; g2=T['E2']; rp=T['ramp']; Ps=W7['Psi1']; cW=W7['c1W']; l=LIN[str(sl)]; D_=a['D4']+2*1.083*a['W3']+1.3*a['B']; Th=a['V4']+2*Ps*a['V3']+2*cW*a['V2']
    lin=dict(E2=((hx*rh*ch[:,0]*Le*DR).sum(), -.5*a['D4']**2+g2['G22']*a['B']**2+g2['G12']*a['W1']*a['B']+g2['G02']*a['A']*a['B']+D_*(st['d3']*a['V2']+st['d2']*a['V1']+st['d1']*a['V0'])+l['G1']*1.7e-12*D_),
      I0=((hx*W*v[0]*ze[:,0]*Lp).sum(), -T['E_I']['mu1']*a['V0']**2-.5*a['V2']**2+rp['a_f']*a['W1']**2+rp['b_f']*a['B']**2),
      I2=((hx*adj*ze[:,0]*Lp).sum(), -.5*a['V4']**2-T['E_I']['mu2']*a['V2']**2+Th*(rp['c3']*a['D4']+rp['c2']*a['W3']+rp['c1']*a['B']+rp['c0']*a['W1'])+l['cc']*a['V1']*a['V2']+l['c0pp']*a['V0']*a['V2']))
    for q,(x_,y_) in lin.items():
        scl=dict(E2=a['D4']**2+a['B']**2,I0=a['V2']**2+a['V0']**2,I2=a['V4']**2+a['V2']**2)[q]; g=(x_-y_)/scl
        if q not in wl or g>wl[q][0]: wl[q]=(g,(round(m,1),round(w,1),round(kf,1)),x_/scl,y_/scl)
    # nonlinear
    NQ=[];NQp=[]
    s1,s2,s3=rng.choice([-1,1],3); th=s3*thb; x1=s1*xb; x2=s2*xb
    for i,x in enumerate(X):
        k,q,p,t1,nn=bdat(float(x)); nn=-nn; ee=[z_*arb(sc) for z_ in rows[i][1]]; dl=arb(10)**-30; Z=[arb(0)]*6; rr=[arb(0)]*4
        f0=Fser(Z,k,rr,1); fp=Fser([dl*y for y in ee],k,rr,1); fm=Fser([-dl*y for y in ee],k,rr,1); f=Fser(ee,k,rr,1); N=[float((A_-B_-(P_-M_)/(2*dl)).mid()) for A_,B_,P_,M_ in zip(f,f0,fp,fm)]
        K=[float(y.mid()) for y in k]; E=[float(y.mid()) for y in ee]; c0=-3*K[1]**2-4*K[0]*K[2]; al=1-K[0]*E[0]; alp=-K[1]*E[0]-K[0]*E[1]
        U=(x1+th*c)*q+(x2+th*bb)*t1; Up=(x1+th*c)*(1+K[0]*p)+(x2+th*bb)*K[0]*nn; P_=K[3]*E[0]*E[1]/al; Pp=K[4]*E[0]*E[1]/al+K[3]*(E[1]**2+E[0]*E[2])/al-K[3]*E[0]*E[1]*alp/al**2
        g_=U/al+5*th*K[0]*K[1]; gp=Up/al-U*alp/al**2+5*th*(K[1]**2+K[0]*K[2])
        NQ.append((1-th)*N[0]+th*(E[4]+K[0]**2*E[2]-c0*E[0]+P_)+g_*E[1]-(th*c+x1)*E[0])
        NQp.append((1-th)*N[1]+th*(E[5]+K[0]**2*E[3]+2*K[0]*K[1]*E[2]-c0*E[1]+(10*K[1]*K[2]+4*K[0]*K[3])*E[0]+Pp)+g_*E[2]+gp*E[1]-(th*c+x1)*E[1])
    NQ=np.array(NQ);NQp=np.array(NQp)
    act=dict(E0=(hx*rh*ch[:,0]*NQ*u[0]).sum(),E2=EPS*(hx*rh*ch[:,0]*NQ*DR).sum(),I0=MU*(hx*W*v[0]*ze[:,0]*NQp).sum(),I2=MU*EI*(hx*adj*ze[:,0]*NQp).sum())
    for q in act:
        bd=sum(float(K_)*a[x_]*a[y_] for K_,x_,y_ in terms['part_terms'][q]); r_=act[q]/bd
        if r_>worst[q][0]: worst[q]=(r_,(round(m,1),round(w,1),round(kf,1)))
print('slab',sl,'packets',NF); print(' linear: max of (actual - bound)/scale (must be <= 0):'); [print('   ',q,'%.4f at %s actual %.4f bound %.4f'%z) for q,z in wl.items()]; print(' nonlinear: max actual/bound (must be <= 1):',{q:('%.2e'%z[0],z[1]) for q,z in worst.items()})
