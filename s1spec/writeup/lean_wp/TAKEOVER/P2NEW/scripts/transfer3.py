# [float] part (c): bound of the change of every hand-off quantity caused by u, from the norms N0..N4 of closure.py (first-order partials by
# differences, safety factor 1.1), at the END of base slab 180 (tau=27.15). Imports HANDOFF_TEST/handoff.py read-only.
import sys,os; H=os.path.dirname(os.path.abspath(__file__)); sys.dont_write_bytecode=True; sys.path.insert(0,H); sys.path.insert(0,H+'/../../HANDOFF_TEST')
import io,contextlib
with contextlib.redirect_stdout(io.StringIO()):
  import closure as CL; from closure import wt,sup_,close,chain
import numpy as np, handoff as HO
from handoff import *
W0=wt
RES=float(sys.argv[1]) if len(sys.argv)>1 else 1.
Y,N4=1.1e-12*RES,1.5e-6*RES; SL=[float(v) for v in os.environ.get('SLOPES','.93,.72,.51').split(',')]   # version 2: N_0,N_4 only, no level 3
N=[Y,N4,N4,N4,N4]
for _ in range(500):
  for a in (1,2,3): b=SL[a-1]*N[a-1]; N[a]=min(N[a],(b+np.sqrt(b*b+4*N[a-1]*N[a+1]))/2)
print('factor',RES,'slopes',SL,'norms',['%.2e'%v for v in N])
gx=np.r_[np.linspace(0,60,2401),np.geomspace(60.1,4.4e5,3000)]; iw=np.sqrt(np.r_[0,np.cumsum((1/W0(gx)[0][1:]+1/W0(gx)[0][:-1])/2*np.diff(gx))])
disp=lambda x: Y*np.interp(np.abs(x),gx,iw)                                   # |Gamma-Gamma~|(x) <= int|u|
nod=np.r_[.25,.5,1,1.5,2,3,4,5,6,8,10,13,16,20,25,30,40,50,60,80,100,150,200,300,500,700,1e3,2e3,5e3,1e4,3e4,1e5,3.6e5,4.4e5]
PT=[np.log([sup_(j,N,x) for x in nod]) for j in range(4)]
p=lambda j,x: np.exp(np.interp(np.log(np.maximum(np.abs(x),.25)),np.log(nod),PT[j]))*1.05
c4=float(sys.argv[2]) if len(sys.argv)>2 else 1.
def du4L2(x0,x1): x=np.linspace(max(x0,0),x1,50); return N[4]/np.sqrt(np.min(W0(x)[0]*(1+(x/8)**2)**4))
def partial(f,a,da):                                                            # sum |df/da_i| da_i  (arrays)
  b=f(*a); out=[np.zeros_like(v) for v in b]
  for i,d in enumerate(da):
    h=np.maximum(np.abs(a[i])*1e-6,1e-9); q=list(a); q[i]=a[i]+h; r=list(a); r[i]=a[i]-h
    for o,s_,t_ in zip(out,f(*q),f(*r)): o+=np.abs((s_-t_)/(2*h))*d
  return [1.1*o for o in out]
B=Base(f'{HO.OUT}/base_180_+1.npz'); (xc,L,al),_=solve_frame(B); sc=np.exp(B.lnlam)
print('frame',xc,L,al,'lam',sc*L)
# 1. tip chart: jets of u as function of (t,K0,K1,K2,u); K in the L-scaled frame
def ujets(x):
  s=S.st(x); kk,m,pp=s['k'],s['m'],s['p']
  def f(t,K0,K1,K2,u):
    a=1-kk*u;q=np.sqrt(1+t*t);u1=a*t;g=a*q;d1=K0*g-kk;t1=(1+t*t)*d1;a1=-(m*u+kk*u1);u2=a1*t+a*t1;a2=-(pp/4*u+2*m*u1+kk*u2);g1=a1*q+a*t*t1/q
    d2=K1*g*g+K0*g1-m; t2=2*t*t1*d1+(1+t*t)*d2; return [u+0*t,u1,u2,a2*t+2*a1*t1+a*t2]
  return f,s
def dchart(x):
  f,s=ujets(x); l,u,u1,u2,u3,r=chart_u(B,xc,L,x); G,T,k=B.full(l); t=np.tan(np.angle(T/s['T'])); K=[L*k[0],L**2*k[1],L**3*k[2]]; k3=k[3]
  ds=disp(np.abs(l)); q=np.sqrt(1+t*t); dl=ds*q
  da=[(1+t*t)*(p(0,l)+np.abs(k[0])*dl),L*(p(1,l)+np.abs(k[1])*dl),L**2*(p(2,l)+np.abs(k[2])*dl),L**3*(p(3,l)+np.abs(k3)*dl),ds*q/L]
  return partial(f,[t]+K+[u],da)
dU=dchart(Xq)
dc=[float(np.sum(Wq*rhoq*np.abs(chq*dU[0]*f)*inr)) for f in (f1,f2,f3)]
def F(v): l,u,*_=chart_u(B,v[0],v[1],Xq); return np.array([ip(chq*(u-v[2]*psi3(Xq)-v[2]**2*h2(Xq)),f) for f in (f1,f2,f3)])
v0=np.array([xc,L,al]); J=np.array([(F(v0+1e-6*e)-F(v0-1e-6*e))/2e-6 for e in np.eye(3)]).T; Ji=np.abs(np.linalg.inv(J)); dF=1.1*Ji@np.array(dc)
print('constraint defect',dc,'|J^-1|',np.round(Ji,2).tolist(),'frame shift (xc,L,al)',dF)
def frameD(fun):                                                               # |d fun/d frame| dF, fun returns list of arrays
  tot=None
  for i in range(3):
    e=np.eye(3)[i]*1e-6; a=fun(*(v0+e)); b=fun(*(v0-e)); o=[np.abs(x-y)/2e-6*dF[i] for x,y in zip(a,b)]; tot=o if tot is None else [x+y for x,y in zip(tot,o)]
  return tot
rows=[]
def row(n,base,d,thr): rows.append((n,base,d,thr)); print('%-28s base %.4e  change<= %.2e  sum %.4e  thr %.3e  room x%.3g'%(n,base,d,base+d,thr,thr/(base+d)))
KKd=8*1.89*Y*26.8; row('lam',sc*L,sc*L*(dF[1]/L+KKd),6.75e-5); row('|alpha|',abs(al),dF[2],1.5e-4)
wj=lambda x_,L_,a_: wjets(chart_u(B,x_,L_,Xq)[1:5],a_,Xq); fr=frameD(wj); dw=[a+b for a,b in zip(dU,fr)]; print('sup dw jets on [0,60]',['%.1e'%v.max() for v in dw])
w=wj(xc,L,al); E=energies(w)[3]**.5
wt2=np.abs(HO.chi2(S,Xq)*dw[0])+2*np.abs(HO.chi1(S,Xq)*dw[1])+chq*dw[2]; z0,z1,z2=zeta(Xq),zeta1(Xq),zeta2(Xq); v2=np.abs(z2)*dw[1]+2*np.abs(z1)*dw[2]+z0*dw[3]; r=Xq>=10.25
dE=np.sqrt(ip(chq*dw[0],chq*dw[0])+1e-5*ip(wt2,wt2)+.08*(np.sum((Wq*Wx*(z0*dw[1])**2)[r])+3e-5*np.sum((Wq*Wx*v2**2)[r]))); row('sqrt Lambda',E,dE,5e-8)
print('GS: change of sup|ku| <=%.1e, sup|u_x| <=%.1e'%(np.max(np.abs(sq['k'])*dw[0]),dw[1].max()))
# 2. ray chart: slope jets f,y f_y,.. of (t,K0,K1,K2)
def dray(y,no3=False):
  l,h,f,ang,_=chart_h(B,xc,L,y); G,T,k=B.full(l); t=np.tan(ang); K=[L*k[0],L**2*k[1],L**3*k[2]]
  def fj(t,K0,K1,K2):
    q=np.sqrt(1+t*t); g1=K0*q**3; g2=K1*q**4+3*K0*t*g1*q; g3=K2*q**5+4*K1*q*q*t*g1+3*(K1*q*q*t*g1+K0*g1*g1*q+K0*t*g2*q+K0*t*t*g1*g1/q); return sD([t,g1,g2,g3],y)
  dl=disp(l)*np.sqrt(1+t*t); da=[(1+t*t)*(p(0,l)+np.abs(k[0])*dl),L*(p(1,l)+np.abs(k[1])*dl),L**2*(p(2,l)+np.abs(k[2])*dl),L**3*(p(3,l)*(not no3)+np.abs(k[3])*dl)]
  o=partial(fj,[t]+K,da); fr=frameD(lambda a,b,c:[u_-v_ for u_,v_ in zip(sD(chart_h(B,a,b,y)[2],y),U1D(c,y))])
  return [a-b for a,b in zip(sD(f,y),U1D(al,y))],[a+b for a,b in zip(o,fr)]
cert={'h2':3.66e-10,'h2f':3.137e-7}
def sh(n,a,b,j,thr,nn=24):
  # u_3 enters only j=3 and is taken in L2: int (28/y)(y^3 q^5 L^3 u_3)^2 dy/y <= 28 sup(y^4 q^10 L^6/omega_3) N3^2
  y,ww=geo(a,b,nn); v,d=dray(y,True); e=shellE(v[j],y,ww); dd=shellE(d[j],y,ww)
  if j==3: q=np.sqrt(1+np.tan(.1282)**2); dd=(np.sqrt(dd)+np.sqrt(28*np.max(y**4*q**11/(W0(y+3)[0]*(1+(y/8)**2)**3)))*N[3]*1.05)**2
  return e,2*np.sqrt(e*dd)+dd
for j,t in enumerate((1e-8,1e-6,1e-3)): row('H2 j=%d'%j,*sh('',14,60,j,t),t)
for j,t in enumerate((1e-6,5e-6,1e-5)): row('H2f j=%d'%j,*sh('',60,700,j,t,40),t)
for j,t in enumerate((2e-7,1e-5,1e-5,1e-5)):
  z=[sh('',a,1.5*a,j,t,4) for a in np.linspace(50,253.125,12)]; row('H3 j=%d'%j,max(a for a,_ in z),max(b for _,b in z),t)
# 3. cylinders: graph jets in the member frame (centre and direction move with the curve: translation-free, direction error p0(lc)+k dl)
def cy(lc,LL,X):
  sc_=sc; Lp=LL*L; G0,T0,_=B.full(np.array([lc])); x,ww=gl(np.linspace(-X,X,25),8); e=-T0[0]; l=lc-x*Lp
  for _ in range(40):
    G,T,k=B.full(l); xi=((G-G0[0])*np.conj(e)).real/Lp; dl=-(x-xi)/((-T*np.conj(e)).real/Lp); l=l+dl
  G,T,k=B.full(l); t=np.tan(np.angle(-T*np.conj(e))); K=[Lp*(-1)**d*k[d]*Lp**d*(-1) for d in range(4)]
  lab=np.abs(l); lab=np.where(lab>B.ell,2*B.ell-lab,lab); a0,a1=lab.min(),lab.max(); xs_=np.linspace(a0,a1,60)
  M0=2*p(0,xs_).max(); dl=2*M0*(2*X*Lp)                                        # local displacement about the centre
  da=[(1+t*t)*(M0+np.abs(k[0])*dl)]+[Lp**(i+1)*(p(i+1,lab)+np.abs(k[i+1])*dl) for i in range(3)]
  f=lambda *a:[J_(*a)*np.ones_like(t) for J_ in JET]; h=f(t,*K); d=partial(f,[t]+K+[],da+[0*t]); q=(1+t*t)
  h5=np.sqrt(np.sum(ww*h[4]**2)); d5=np.sqrt(np.sum(ww*d[4]**2))+1.1*q.max()**3*Lp**4*(du4L2(a0,a1)/np.sqrt(Lp)+0)   # u_4 in L2 only
  return [np.abs(v).max() for v in h[:4]],[v.max() for v in d[:4]],h5,d5,np.sqrt(np.sum(ww*h[2]**2)),np.sqrt(np.sum(ww*d[2]**2))
def fam(n,ls,LL,X,M,s0,m2,n3):
  z=[cy(a,LL,X) for a in ls]; g=lambda i,j:(max(q[i][j] for q in z),max(q[i+1][j] for q in z))
  row(n+' slope',*g(0,0),s0); row(n+" h''",*g(0,1),m2)
  for j in (2,3): row(n+' h^(%d)'%(j+1),*g(0,j),M)
  row(n+' |h5|_L2',max(q[2] for q in z),max(q[3] for q in z),M); row(n+" |h'''|_L2",max(q[4] for q in z),max(q[5] for q in z),n3)
l200=chart_h(B,xc,L,np.array([200.]))[0][0]; z=cy(l200,50,3); row('K4 centre 200',z[0][3],z[1][3],.06)
fam('cone',chart_h(B,xc,L,np.linspace(300,380,9))[0],50,3,.12,.08,.03,.004)
l49=chart_h(B,xc,L,np.array([490.]))[0][0]; fam('far',np.r_[np.geomspace(l49,B.ell,40),B.ell-np.linspace(0,300,4)],113,2,.15,.08,.04,.004)
