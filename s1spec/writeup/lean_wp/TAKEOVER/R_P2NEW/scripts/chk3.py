# [float quadrature on 192-bit midpoints] own residual of the stored base in the theta equation; own evaluator (no TM engine). Slabs 2, 90, 180.
import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__))); sys.path.insert(0,'/home/claude/s1spec/step4/t6')
from chk1 import *
from base import sbasis, radau_nodes, K0
from flint import arb, arb_poly, ctx
GN=10; g_,gw_=np.polynomial.legendre.leggauss(GN); P=np.polynomial.legendre
IMa=np.array([[P.legval(a,P.legint(np.eye(GN)[j],lbnd=-1)) for j in range(GN)] for a in g_])@np.linalg.inv(P.legvander(g_,GN-1))
def go(i,tcs):
  SP,d=load_slab(S4+'/t1/polished_v2/slab_%03d.pkl'%i); R=SP.R; R.mesh.xtip=XT; m=R.mesh; ctx.prec=192; n=R.n; nd=[arb(v) for v in radau_nodes(d['cfg']['s'],SP.RD)]; dt=arb(float(d['dt']))
  Ns,nrm=sbasis(d['cfg']['P']); Nd=[Ns]
  for _ in range(4): Nd.append([p.derivative() for p in Nd[-1]])
  Y=[[v.mid() for v in r] for r in SP.Yn]
  def at(nu):                                             # all coefficients at relative time nu
    L=[]
    for j in range(len(nd)):
      p=arb(1)
      for k in range(len(nd)):
        if k!=j: p*=(nu-nd[k])/(nd[j]-nd[k])
      L.append(p)
    y=[sum((L[j]*Y[j][q] for j in range(len(nd))),arb(0)).mid() for q in range(len(Y[0]))]
    ell=y[n]; xs=[arb(float(v)) for v in m.xtip]+[arb(m.XT)*(1+arb(float(Cj))*ell**3)**(arb(1)/3) for Cj in m.C]+[ell]
    N=len(xs)-1; h=[xs[e+1]-xs[e] for e in range(N)]; H=[h[0]]+[(h[e-1]*h[e]).sqrt() for e in range(1,N)]+[h[-1]]
    dd=[]
    for e in range(N):
      r=[]
      for q in range(R.P+1):
        g=R.L[e,q]; v=y[g] if g>=0 else arb(float(R.fixval[e,q]))
        if q<5: v=v*(h[e]/H[e])**q
        elif q<10: v=v*(h[e]/H[e+1])**(q-5)
        r.append(v)
      dd.append(r)
    return dict(y=y,ell=ell,xs=xs,h=h,dd=dd,N=N)
  def kap(s,e,x,o): z=2*(x-s['xs'][e])/s['h'][e]-1; f=(2/s['h'][e])**o; return sum((a*p(z) for a,p in zip(s['dd'][e],Nd[o])),arb(0))*f
  out=[]
  for tc in tcs:
    nu=arb(tc); de=arb(2)**-60; s=at(nu); sp=at(nu+de); sm=at(nu-de); K0a=arb(K0)
    c=-(kap(s,0,arb(0),4)+K0a**2*kap(s,0,arb(0),2))/K0a; lnl=(sp['y'][n+1]-sm['y'][n+1])/(2*de*dt); cst=s['y'][n+2]
    elld=(sp['ell']-sm['ell'])/(2*de*dt)
    X=[];W=[];RH=[];RK=[]; thk=arb(0);Q=arb(0); 
    IA=[[arb(float(v)) for v in r] for r in IMa]
    ga=[arb(float(v)) for v in g_]; wa=[arb(float(v)) for v in gw_]
    for e in range(s['N']):
      hh=s['h'][e]/2; xx=[(s['xs'][e]+hh*(1+a)).mid() for a in ga]
      J=[[kap(s,e,x,o) for x in xx] for o in range(5)]; kt=[(kap(sp,e,x,0)-kap(sm,e,x,0))/(2*de*dt) for x in xx]
      q2=[v*v for v in J[1]]
      for a in range(GN):
        th=thk+hh*sum((IA[a][b]*kt[b] for b in range(GN)),arb(0)); Qx=Q+hh*sum((IA[a][b]*q2[b] for b in range(GN)),arb(0)); k,k1,k2,k3,k4=[J[o][a] for o in range(5)]
        RH.append(float((th+k3+c*xx[a]*k+k*k*k1-k*Qx).mid())); RK.append(float((kt[a]+k4+c*k+c*xx[a]*k1+2*k*k1*k1+k*k*k2-k1*Qx-k*k1*k1).mid()))
        X.append(float(xx[a].mid())); W.append(float((hh*wa[a]).mid()))
      thk+=hh*sum((wa[b]*kt[b] for b in range(GN)),arb(0)); Q+=hh*sum((wa[b]*q2[b] for b in range(GN)),arb(0))
    X,W,RH,RK=map(np.array,(X,W,RH,RK)); H=(W/np.tile(gw_,s['N']))
    F=RH.reshape(-1,GN); Hh=H.reshape(-1,GN)[:,:1]; S1=(F@IMa.T*Hh+np.r_[0,np.cumsum((F*Hh*gw_).sum(1))[:-1]][:,None]).ravel()
    w=np.exp(-phi(X)); sg=1+(X/8)**2
    print('slab',i,'nu',tc,'|S1|_w %.4e |phi S1|_w %.4e |rho_x|_W3 %.4e  te_tau %.1e  D=l_t-cl+Q %.1e  (ln lam)_t+c_tip %.1e  c_stored-c_tip %.1e'%(np.sqrt((W*w*S1**2).sum()),np.sqrt((W*w*(phi1(X)*S1)**2).sum()),np.sqrt((W*w*sg**3*RK**2).sum()),float(thk.mid()),float((elld-c*s['ell']+Q).mid()),float((lnl+c).mid()),float((cst-c).mid())),flush=True)
def joints():
  mx=0
  for i in range(2,180):
    f,l,r,d=slab(i,8); f2,l2,r2,d2=slab(i+1,0); x=np.r_[np.linspace(0,30,200),np.geomspace(31,l,150)]
    e=[np.abs(f(x,m)-f2(x,m)).max() for m in (0,3)]; mx=max(mx,e[0]); 
    if e[0]>1e-12 or abs(l-l2)>1e-12*l or i in (2,90,179): print('joint',i,'d kappa %.1e d kappa3 %.1e'%tuple(e),'dl',l-l2,'dlnlam',r[0]-r2[0],'tau',d2['tau0']-d['tau0']-d['dt'])
  print('max joint diff kappa',mx)
if __name__=='__main__':
  for i in (2,90,180): go(i,(0.37,0.8,0.965))
  joints()
