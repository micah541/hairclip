# [192-bit midpoints] (a) are the stored slab joints exact? (b) switch: P1 centre minus base, and the norm of the P1End ball with ITS cut-offs
import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__))); sys.path.insert(0,'/home/claude/s1spec/step4/t6')
from chk1 import *
from chk2 import hz
from base import sbasis, radau_nodes, K0
from flint import arb, acb, ctx
def st(i,row=None,nu=None):
  SP,d=load_slab(S4+'/t1/polished_v2/slab_%03d.pkl'%i); R=SP.R; m=R.mesh; m.xtip=XT; ctx.prec=192; n=R.n
  if row is None:
    nd=[arb(v) for v in radau_nodes(d['cfg']['s'],SP.RD)]; L=[]
    for j in range(len(nd)):
      p=arb(1)
      for k in range(len(nd)):
        if k!=j: p*=(nu-nd[k])/(nd[j]-nd[k])
      L.append(p)
    y=[sum((L[j]*SP.Yn[j][q].mid() for j in range(len(nd))),arb(0)).mid() for q in range(len(SP.Yn[0]))]
  else: y=[v.mid() for v in SP.Yn[row]]
  ell=y[n]; xs=[arb(float(v)) for v in m.xtip]+[arb(m.XT)*(1+arb(float(C))*ell**3)**(arb(1)/3) for C in m.C]+[ell]; N=len(xs)-1; h=[xs[e+1]-xs[e] for e in range(N)]; H=[h[0]]+[(h[e-1]*h[e]).sqrt() for e in range(1,N)]+[h[-1]]
  Ns,_=sbasis(d['cfg']['P']); Nd=[Ns]
  for _ in range(4): Nd.append([p.derivative() for p in Nd[-1]])
  def dd(e):
    r=[]
    for q in range(R.P+1):
      g=R.L[e,q]; v=y[g] if g>=0 else arb(float(R.fixval[e,q])); r.append(v*(h[e]/H[e])**q if q<5 else v*(h[e]/H[e+1])**(q-5) if q<10 else v)
    return r
  c={}
  def kap(x,o):
    e=max(j for j in range(N) if float((x-xs[j]).mid())>=0); c.setdefault(e,None) or c.__setitem__(e,dd(e)); z=2*(x-xs[e])/h[e]-1
    return sum((a*p(z) for a,p in zip(c[e],Nd[o])),arb(0))*(2/h[e])**o
  return kap,y,n,d,xs
prev=None; ins=[]; mx=0
for i in range(2,181):
  SP,d=load_slab(S4+'/t1/polished_v2/slab_%03d.pkl'%i); ctx.prec=192; a=[v.mid() for v in SP.Yn[0]]; b=[v.mid() for v in SP.Yn[-1]]
  if prev is not None:
    if len(prev)==len(a): mx=max([mx]+[abs(float((p-q).mid())) for p,q in zip(prev,a)])
    else: ins.append(i)
  prev=b
print('joints without insertion: max |difference of stored coefficients|',mx,'; insertion at slabs',ins)
for i in ins[:3]+ins[-1:]:
  f,y,n,d,xs=st(i-1,8); g,y2,n2,d2,xs2=st(i,0); pts=[xs2[j]+(xs2[j+1]-xs2[j])*arb('0.37') for j in range(0,len(xs2)-1,3)]
  print('  insertion',i,'max jump k %.1e k3 %.1e k4 %.1e dl %.1e'%(*[max(abs(float((f(p,o)-g(p,o)).mid())) for p in pts) for o in (0,3,4)],float((y[n]-y2[n2]).mid())))
# (b)
r=json.load(open(S4+'/t3/p1/ckpt/slab_00096.json')); j2=lambda v: arb(int(v[0]))*arb(2)**int(v[1]); d=load_slab(S4+'/t1/polished_v2/slab_002.pkl')[1]
_,y0,n,_,_=st(2,0); tc=arb(982986695892350)/arb(2)**50; g,y,n,d,xs=st(2,None,(1+tc)/2); u=[arb(0)]+[j2(v) for v in r['xbar']]; Lc=j2(r['L'][:2]); lam=y[n+1].exp(); ell=y[n]; s=2*arb.pi()*lam/Lc
print('tau_a (label)',d['tau0']+float(((1+tc)/2).mid())*d['dt'],'ell',float(ell.mid()),'2 pi/s/2 - ell',float((arb.pi()/s-ell).mid()),'modes',len(u))
W=[]
for x in (0.7,3.1,7.3,15.,60.,300.,455.):
  x=arb(x); al=arb.pi()-s*x; o=[]
  for j in range(1,5):
    cs=[al.cos_pi()]if 0 else None
    z=acb(al.cos(),al.sin()); p=acb(1); acc=acb(0)
    for m in range(1,len(u)): p*=z; acc+=p*(u[m]*arb(m)**j)
    v={1:acc.real,2:-acc.imag,3:-acc.real,4:acc.imag}[j]; t=(-s)**j*(v+(1 if j==1 else 0)); o.append(float((t-g(x,j-1)).mid()))
  print('  x=%5.1f  u_1..u_4 centre-base '%float(x),['%.1e'%v for v in o])
e96=[4.5754046918e-15,4.6775304378e-13,6.8620782601e-11,1.2812898986e-8,2.9634409772e-6]; sf=float(s.mid()); l=float(ell.mid())
X=np.unique(np.r_[np.linspace(0,40,4001),np.linspace(40,1.9*l,20001)]); w=np.exp(-phi(X)); sg=1+l*l/64*hz(X/l)[0]; T=lambda F:np.sum((F[1:]+F[:-1])/2*np.diff(X))
print('  ball norms with cut-off [0,1.9l],[0,1.4l]: ',['%.2e'%(e96[j]*sf**j*np.sqrt(T(w*sg**j*(step(X/l,1.02,1.9 if j==0 else 1.4)[0])**2))) for j in range(5)])
