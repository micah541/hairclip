"""[float; base coefficients in 300-digit arb, evaluation in double] TimeM (P2W2/TimeM.lean) written again from the Lean text and evaluated at single times.
Base: P2K/{Base,Spline}.lean (own Hermite basis from `ej_zero_eq`), stored numbers only through lean_link.lean_data; time derivatives by central differences 1e-60.
usage: timem.py slab s ..."""
import sys,json,re,os
from fractions import Fraction as Fr
T='/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/'; sys.path.insert(0,T+'P2CERT/scripts'); A_=sys.argv[1:]; sys.argv=['x']
import numpy as np, common, lean_link
from flint import arb,arb_poly,fmpq,ctx
from math import comb,factorial
i=int(A_[0]); ctx.prec=128; D=lean_link.lean_data(common.base(i)); ctx.prec=1000
Q=lambda a,b=1:arb(fmpq(a,b))
def pq(c): return arb_poly([arb(fmpq(Fr(v).numerator,Fr(v).denominator)) for v in c])
def pm(a,b):
    r=[Fr(0)]*(len(a)+len(b)-1)
    for n,x in enumerate(a):
        for m,y in enumerate(b): r[n+m]+=x*y
    return r
def pp(a,n):
    r=[Fr(1)]
    for _ in range(n): r=pm(r,a)
    return r
def comp1m(a):
    r=[Fr(0)]
    for n,c in enumerate(a):
        t=[c*x for x in pp([Fr(1),Fr(-1)],n)]; r=[(r[k] if k<len(r) else 0)+(t[k] if k<len(t) else 0) for k in range(max(len(r),len(t)))]
    return r
HLq=[pm(pm([Fr(0)]*m+[Fr(1,factorial(m))],pp([Fr(1),Fr(-1)],5)),[Fr(comb(4+k,k)) for k in range(5-m)]) for m in range(5)]
HL=[pq(p) for p in HLq]; HR=[pq([(-1)**m*c for c in comp1m(p)]) for m,p in enumerate(HLq)]; BB=pm([Fr(0)]*5+[Fr(1)],pp([Fr(1),Fr(-1)],5)); B0=pq(BB); B1=pq([Fr(0)]+BB)
pol=lambda a,s:sum((arb(a(r).mid())*s**r for r in range(9)),arb(0)); n=40+D.nC
def static(s):
    l=pol(D.lc,s); x=[D.tk(j) if j<=40 else (40*(1+D.C(j-41)*l**3)**Q(1,3) if j<=n else l) for j in range(n+2)]; h=[x[e+1]-x[e] for e in range(n+1)]
    H=lambda j:h[0] if j==0 else (h[n] if j==n+1 else (h[j-1]*h[j]).sqrt())
    v=lambda j,m: arb(0) if j in(0,n+1) and m in(1,3) else (D.K0 if j==0 and m==0 else pol(D.nd(j)(m),s)/H(j)**m)
    P=[sum((HL[m]*(h[e]**m*v(e,m))+HR[m]*(h[e]**m*v(e+1,m)) for m in range(5)),arb_poly([0]))+B0*pol(D.bb(e)(0),s)+B1*pol(D.bb(e)(1),s) for e in range(n+1)]
    d4=P[0]
    for _ in range(4): d4=d4.derivative()
    d2=P[0].derivative().derivative(); c=-(d4(arb(0))/h[0]**4+D.K0**2*d2(arb(0))/h[0]**2)/D.K0
    the=sum((P[e].integral()(arb(1))*h[e] for e in range(n+1)),arb(0)); return l,x,h,P,c,the
ROW=None
txt=open('/mnt/c/Users/micahw/hairclip/lean/CWFlow/Hairclip/P2W2/RowData.lean').read(); fld=re.findall(r'^  (\w+) := \(\(v\.getD (\d+) 0 : ℕ\) : ℚ\) / 10 \^ (\d+)',txt,re.M); rl=[g for g in re.findall(r'\[([\d, ]{200,})\]',txt)]; assert len(rl)==179
r={f:float(Fr(int(rl[i-2].split(',')[int(k)]),10**int(e))) for f,k,e in fld}
A=[11e-13,4123281e-17,739593/5e14,310477/625e10,14e-7]; CU=[None,1.95*A[1]**2+2*A[1]*A[2],2.63*A[2]**2+2*A[2]*A[3],2.92*A[3]**2+2*A[3]*A[4]]; slk=[11e-4,2.5,7000.]; nW=5e-5
def Hw(x): g=lambda a:np.maximum(x-a,0); return 9/40*x-g(2)/5+3/40*g(4)-3/20*g(6)+3/40*g(8)-g(10)/24-21/160*g(13)
ND=[0,2,4,6,8,10,13,16]; CI=[0.]
for a,b in zip(ND,ND[1:]): CI.append(CI[-1]+(Hw(np.float64(a))+Hw(np.float64(b)))*(b-a)/2)
def IH(x):
    x=np.asarray(x,float); o=np.empty_like(x); k=np.clip(np.searchsorted(ND,x,side='right')-1,0,7)
    for j in range(8):
        m=k==j; a=ND[j]; o[m]=CI[j]+((Hw(x[m])+Hw(np.float64(a)))*(x[m]-a)/2 if j<7 else 2.5*np.log(x[m]/16))
    return o
w=lambda x:np.exp(-IH(x)); phW=lambda x:-Hw(np.minimum(x,16))*16/np.maximum(x,16); sg=lambda x:1+x*x/64
def sst(z): z=np.clip(z,0,1); return z**3*(10-15*z+6*z*z),30*z*z*(1-z)**2
cz=lambda l,x:1-sst((x/l-1.02)/.88)[0]; cz1=lambda l,x:-sst((x/l-1.02)/.88)[1]/.88/l
GX,GW=np.polynomial.legendre.leggauss(10); GX=(GX+1)/2; GW=GW/2
def run(sv):
    s=Q(982986695892350,2**50) if sv=='TCA' else arb(sv); ep=arb(10)**-60; l,x,h,P,c,the=static(s); up,dn=static(s+ep),static(s-ep); ddt=lambda a,b:(a-b)/(2*ep)*2/Q(5404319552844595,2**55)
    lT=ddt(up[0],dn[0]); theT=ddt(up[5],dn[5]); C=[]; q0=arb(0); th0=arb(0); S0=arb(0); dth=arb(0)
    for e in range(n+1):
        he=h[e]; K=[P[e]]
        for _ in range(7): K.append(K[-1].derivative())
        K=[p*(1/he**j) for j,p in enumerate(K)]; xt=ddt(up[1][e],dn[1][e]); ht=ddt(up[2][e],dn[2][e]); u=arb_poly([0,1]); y=arb_poly([x[e],he]); vel=arb_poly([xt,ht])        # dy/dtau at fixed u
        Pt=(up[3][e]-dn[3][e])*(1/(2*ep)*2/Q(5404319552844595,2**55)); kT=Pt-K[1]*vel; kT1=kT.derivative()*(1/he); Qf=(K[1]*K[1]).integral()*he+q0; th=K[0].integral()*he+th0; thT=kT.integral()*he+dth
        rho=thT-(-K[3]-y*K[0]*c-K[0]*K[0]*K[1]+K[0]*Qf); r2=kT1-(-K[5]+(Qf-y*c)*K[2]+(K[1]*K[1]-c)*K[1]*2+K[1]*K[2]*K[0]*2-(K[0]*K[0]*K[3]+K[0]*K[1]*K[2]*6+K[1]*K[1]*K[1]*2)); S=rho.integral()*he+S0
        one=arb(1); q0=Qf(one); th0=th(one); dth=thT(one); S0=S(one); C.append([K[0],K[1],K[2],K[3],K[4],Qf,th,S,r2])
    DDv=lT-c*l+q0; print(f'== slab {i} s={sv} l={float(l):.9g} c={float(c):.6g} DD={float(DDv):.3e} theT={float(theT):.3e} the+pi={float(the+arb.pi()):.3e} check theT-(int kT + k(l) lT)={float(theT-dth-P[n](one)*lT):.1e}')
    lf=float(l); X=np.array([float(v) for v in x]); Hh=np.array([float(v) for v in h]); cf=[[np.array([float(v) for v in p.coeffs()]) for p in E] for E in C]
    # cells of [0,l]: subdivide elements, add nodes, 0.1 l, 0.98 l
    cuts=set()
    for e in range(n+1):
        for m in range(NS): cuts.add(X[e]+Hh[e]*m/NS)
    cuts|={2.,4.,6.,8.,10.,13.,16.,.1*lf,.98*lf,lf}; cuts=np.array(sorted(cuts)); keep=np.concatenate([[True],np.diff(cuts)>1e-9*np.maximum(cuts[1:],1)]); cuts=cuts[keep]; cuts[-1]=lf
    a,b=cuts[:-1],cuts[1:]; el=np.clip(np.searchsorted(X,(a+b)/2,side='right')-1,0,n)
    def ev(y,j):      # y array shape (cells, pts) in [0,l]
        o=np.empty_like(y)
        for e in np.unique(el): m=el==e; o[m]=np.polynomial.polynomial.polyval((y[m]-X[e])/Hh[e],cf[e][j]) if len(cf[e][j]) else 0.
        return o
    Yq=a[:,None]+(b-a)[:,None]*GX; pts=np.linspace(0,1,9); Ys=a[:,None]+(b-a)[:,None]*pts
    q=[ev(Yq,j) for j in range(9)]; sp=[ev(Ys,j) for j in range(9)]; thl=float(the); DDf=float(DDv); tT=float(theT); cc=float(c); Ql=float(q0)
    # refl. cells: X' = 2l - y, y in [.1 l, l], reversed order
    z=np.where(a>=.1*lf*(1-1e-12))[0][::-1]; core=np.arange(len(a)); R={}
    x0=np.concatenate([a,2*lf-b[z]]); x1=np.concatenate([b,2*lf-a[z]]); src=np.concatenate([core,z]); refl=np.concatenate([np.zeros(len(a),bool),np.ones(len(z),bool)])
    n1=np.searchsorted(x0,1.02*lf*(1-1e-10)); assert abs(x0[n1]-1.02*lf)<1e-6*lf, (x0[n1],1.02*lf); N=len(x0); ln=x1-x0; W1=w(x1); W0=w(x0)
    sgn=np.where(refl[:,None],-1.,1.)
    def fam(q,Y):
        y=np.where(refl[:,None],2*lf-Y[src],Y[src]); K=[np.abs(q[j][src])*np.sign(q[j][src])*(sgn**(j+1)) for j in range(5)]      # th (m+1) y = (-1)^(m)..: signs (-1)^j for k_j up to a common sign
        S=np.where(refl[:,None],q[7][src]+2*(lf-Y[src])*tT-2*(thl-q[6][src])*DDf,q[7][src]); r2=q[8][src]+np.where(refl[:,None],2*DDf*q[2][src],0); return y,K,S,r2
    y,K,S,r2=fam(q,Yq); ys,Ks,_,_=fam(sp,Ys); I=lambda f,m=slice(None):float((( f*GW).sum(1)*ln)[m].sum()); w_=w(y); zn=slice(n1,None); cr=slice(0,n1); cz_=cz(lf,y); tF4=sg(y)**2*cz_**4
    out={}
    def rq(nm,val,bound,sense=1): out[nm]=(val,bound,(bound/val if sense>0 else val/bound) if val else np.inf,(val<=bound) if sense>0 else (val>=bound))
    rq('l0',lf,r['l0'],-1); rq('l1',lf,r['l1'])
    sq=np.sqrt
    rq('kz',sq(I(w_*K[0]**2,zn)),r['kz']); rq('K3',sq(I(K[3]**2/w_,cr)),r['K3']); rq('K3z',sq(I(K[3]**2/w_,zn)),r['K3z']); rq('gk',sq(I(w_*(y*K[0])**2)),r['gk']); rq('kwn',sq(I(w_*K[0]**2)),r['kw'])
    yr=2*lf-y; fe=w_*cz_*(1-cz_)*y*K[0]; rq('e1',sq(I((fe**2/w(np.maximum(yr,0))),zn)),r['e1'])
    rq('km',np.abs(Ks[0]).max(),5.61); Z=cz(lf,ys); Z1=cz1(lf,ys); rq('Ak',np.abs(Ks[0]**2*Z1**2+Z*Z1*(phW(ys)*Ks[0]**2+2*Ks[0]*Ks[1]))[zn].max(),r['Ak'])
    rq('s1',sq(I(w_*S**2)),r['s1']); rq('s2',sq(I(w_*(phW(y)*S)**2)),r['s2'])
    m=(Ys>=.1*lf*(1-1e-12))&(Ys<=.98*lf*(1+1e-12)); br=Ys*Ql/lf-sp[5]+(2*lf-Ys)*DDf/lf; rq('br',float(br[m].max()),-.01,-1)
    # window sup of |k_m|, kap
    fy=Ys.ravel(); fk=[np.abs(sp[j]).ravel() for j in range(3)]; kap=18.9/r['l1']; wl=float(w(np.array([lf]))[0]); hc=np.zeros((3,N)); kwm=np.zeros((3,N))
    for j in range(n1,N):
        lo,hi=2*lf-x1[j]-2*nW*lf,2*lf-x0[j]+2*nW*lf; p,q_=np.searchsorted(fy,lo)-1,np.searchsorted(fy,hi)+1
        for mm in range(3): kwm[mm,j]=fk[mm][max(p,0):q_].max(); hc[mm,j]=(2*(kwm[mm,j]+slk[mm]/lf**(mm+1))/kap+(.002 if mm==0 else 0))/sq(wl)
    nl=fy>=lf*(1-nW)*(1-1e-9); near=(np.abs(sp[0]).ravel()[nl]).min(); rq('kap',float(near),kap+r['uk'],-1)
    for mm in range(3): rq(f'H{mm}',float(sq((W0*hc[mm]**2*ln)[zn].sum())),r[f'H{mm}'])
    v1=((np.abs(fe)*GW).sum(1)*ln); rq('e2',float((hc[0]*v1)[zn].sum()),r['e2'])
    U=[None]+[sq(CU[t]/(W1*sg(x0)**t*sq(sg(x0)))) for t in(1,2,3)]
    for t in(1,2):
        ya,yb=2*lf-x1,2*lf-x0; ur=np.zeros(N); ur[zn]=sq(CU[t]/(w(np.maximum(yb,0))*sg(ya)**t*sq(sg(ya))))[zn]; U[t]=np.where(np.arange(N)>=n1,np.maximum(U[t],ur+hc[t]*r['Lb']),U[t])
    u1,u2,u3=[v[:,None] for v in U[1:]]; k=[np.abs(v) for v in Ks]; g=sg(ys)
    rq('m',U[1].max(),r['m']); v=(2*k[1]*u2+u2**2).max(1); rq('dX',v.max(),r['dX']); rq('rm',float((v*ln).sum()),r['rm']); S2=np.cumsum(U[2]**2*ln); vw=((w_*K[0]**2*GW).sum(1)*ln); rq('f',float(sq((S2**2*vw).sum())),r['f']); rq('j2',float(sq((U[2]**2/W1*ln).sum())),r['j2'])
    rq('kk2',sq(I(w_*(tF4*K[2])**2)),r['kk2']); rq('gx',sq(I(w_*(tF4*(y*K[4]+4*K[3]))**2)),r['gx']); rq('R2',sq(I(w_*tF4**2*r2**2)),r['R2']); rq('j1',sq(I(w_*(2*K[1]/w_)**2)),r['j1'])
    rq('g4',(g*(k[0]+u1)**2).max(),r['g4']); rq('g3',(g**1.5*(4*k[0]+6*u1)*(k[1]+u2)).max(),r['g3']); rq('g2',(g**2*(np.abs(2*Ks[1]**2+4*Ks[0]*Ks[2])+4*k[1]*u2+2*u2**2+6*u1*k[2])).max(),r['g2'])
    rq('g1',(g**2*(np.abs(4*Ks[1]*Ks[2]+2*Ks[0]*Ks[3])+2*k[1]*u3+2*u2*k[2]+2*u2*u3+u1*k[3])).max(),r['g1']); rq('a2',(g**2.5*2*(k[1]+u2)*(k[2]+u3)).max(),r['a2'])
    Af=phW(ys)*g+ys/8; Qv=sp[5][src]; base=3.5*(Ks[1]**2-cc)*g**2+.18*g**2-.45; dI=base-.5*(Qv-cc*ys)*Af*g; dO=base+.5*cc*ys*Af*g; mI=(ys<=16)&~refl[:,None]; mO=ys>=16
    out['dI']=(float(dI[mI].max()),0.,None,dI[mI].max()<=0); out['dO']=(float(dO[mO].max()),0.,None,dO[mO].max()<=0)
    mm_=(ys>=16)&(ys<=XT16); out['dO_16_to_knot']=(float(dO[mm_].max()),0.,None,dO[mm_].max()<=0)
    out['br']=(float(br[m].max()),-.01,None,br[m].max()<=-.01)
    for nm,(v,bd,ra,ok) in out.items(): print(f'  {nm:14s} value {v:.7e}  row {bd:.7e}  '+(f'room {ra:.6f}' if ra is not None else '')+('' if ok else '   <<< FAIL'))
    return {nm:(float(v),float(bd),None if ra is None else float(ra),bool(ok)) for nm,(v,bd,ra,ok) in out.items()}
NS=int(os.environ.get('NS','24')); XT16=16.524517784656755; res={}
for sv in A_[1:]: res[sv]=run(sv)
json.dump(dict(label='float',slab=i,NS=NS,res=res),open(T+f'R_WITN2/out/timem_{i:03d}_NS{NS}.json','w'),indent=0)
