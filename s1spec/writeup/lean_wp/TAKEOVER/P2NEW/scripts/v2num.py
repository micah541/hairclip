# [float] every base constant of PROOF_v2 (level 0 zone terms, level 4 coefficients) on [0,1.9 l~], reflected base; sup over a dense grid.
# usage: v2num.py slab... ; rows 0 and 8 of each slab.  Output one JSON line per (slab,row) in out/v2num.jsonl
import sys,os,json,numpy as np
sys.dont_write_bytecode=True; sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','..','R_P2NEW','scripts'))
from chk1 import slab,quad,cum,w3,phi1
ZA,ZB=1.02,1.9
def st(z):                       # quintic step 1 -> 0 on [ZA,ZB]: value, d/dz, d2/dz2
  t=np.clip((z-ZA)/(ZB-ZA),0,1); return 1-t**3*(10-15*t+6*t*t),-30*t*t*(1-t)**2/(ZB-ZA),-(60*t-180*t*t+120*t**3)/(ZB-ZA)**2
def st3(z): t=np.clip((z-ZA)/(ZB-ZA),0,1); return -(60-360*t+360*t*t)/(ZB-ZA)**3*(t>0)*(t<1)
def one(i,row,KP=8.1):
  f,l,sc,d=slab(i,row)
  br0=np.unique(np.r_[np.arange(0,16,.2),np.geomspace(16,l-20,160),np.linspace(l-20,l,60)]); yz=2*l-br0[br0>=.1*l]
  br=np.unique(np.r_[br0,yz,1.02*l]); br=br[br<=1.9*l+1e-9]; x,q=quad(br); inn=x<l; y=np.where(inn,x,2*l-x); zone=x>ZA*l
  k=[f(y,m)*np.where(inn,1,(-1)**m) for m in range(5)]; k0=f(np.array([0.]),0)[0]; c=-(f(np.array([0.]),4)[0]+k0**2*f(np.array([0.]),2)[0])/k0
  Q=cum(k[1][:,None]**2,br)[:,0]; Ql=np.interp(l,x,Q); w,w1,w2=w3(x); wy=w3(y)[0]; z,z1,z2=st(x/l); z1=z1/l; z2=z2/l**2; z3=st3(x/l)/l**3
  I=lambda F:float(np.sum(q*F)); r=dict(slab=i,row=row,l=float(l),c=float(c),lam=float(np.exp(sc[0])))
  # C1
  b=(x*Ql/l-Q)[zone]; r['bracket']=float(b.min()); r['bracket_rel']=float((b/x[zone]).min())
  km=abs(f(np.array([l]),0)[0]); r['km_l']=float(km*l)
  # local sup of |k|,|k'|,|k''| near y (window 2e-3 l) in the zone
  xs=np.unique(np.r_[np.linspace(0,60,3001),np.geomspace(60,l,4000),np.linspace(max(l-60,0),l,3001)]); from numpy.lib.stride_tricks import sliding_window_view
  def star(m):
    v=np.abs(f(xs,m)); o=np.zeros(len(x)); yy=y[zone]; h=2e-3*l
    lo=np.searchsorted(xs,yy-h); hi=np.minimum(np.searchsorted(xs,yy+h),len(xs)); o[zone]=[v[a:max(b_,a+1)].max() for a,b_ in zip(lo,hi)]; return o
  ks=[star(m)/km for m in range(3)]                       # k*/km
  # level 0: A = q1 u'^2 + q0 u^2
  q1=6*(z*z1*w1+w*z1**2); q3=z2*(w2*z+2*w1*z1+w*z2)
  # q0 = q3 - q2'/2; q2 = 2 z z1 w2+4 w1 z1^2+4 w z1 z2+2 w1 z z2 + (2 z z1 w1+2 w z1^2)' ; use tail w=C x^-5/2 (zone has x>16)
  p=2.5; W=lambda n: w*np.prod([-(p+j) for j in range(n)])/x**n
  w3_=W(3); w2_=W(2); w1_=W(1); 
  import sympy as sp
  global Q0F
  if 'Q0F' not in globals():
    s=sp.Symbol('s'); wf,zf=sp.Function('wf')(s),sp.Function('zf')(s); D=lambda e,n=1:sp.diff(e,s,n)
    q2=2*zf*D(zf)*D(wf,2)+4*D(wf)*D(zf)**2+4*wf*D(zf)*D(zf,2)+2*D(wf)*zf*D(zf,2)+D(2*zf*D(zf)*D(wf)+2*wf*D(zf)**2)
    e=D(zf,2)*(D(wf,2)*zf+2*D(wf)*D(zf)+wf*D(zf,2))-D(q2)/2
    a=sp.symbols('W0:4'); b_=sp.symbols('Z0:4'); e=sp.expand(e)
    for n in (3,2,1): e=e.subs(D(wf,n),a[n]).subs(D(zf,n),b_[n])
    e=e.subs(wf,a[0]).subs(zf,b_[0]); Q0F=sp.lambdify(a+b_,e,'numpy')
  q0=np.where(zone,Q0F(w,w1_,w2_,w3_,z,z1,z2,z3),0.); q0p=np.maximum(q0,0)
  zz=zone
  r['a1']=float(2*(q1/wy)[zz].max()); r['a1h']=2*I(q1*(2*ks[1])**2); r['a0']=float(2*(q0p/wy)[zz].max()); r['a0h']=2*I(q0p*(2*ks[0])**2)
  r['UZh']=np.sqrt(2*I(zone*w*(2*ks[0])**2)); r['Z_w']=np.sqrt(I(zone*w)); r['kz']=np.sqrt(I(zone*w*k[0]**2)); r['kpz']=float((np.abs(k[0]*k[1]*z1)*z)[zz].max())
  r['k3n']=np.sqrt(I((~zone)*k[3]**2/w)); r['k3z']=np.sqrt(I(zone*k[3]**2/w))
  e_=w*z*(1-z)*x*np.abs(k[0]); r['e1']=np.sqrt(I(e_**2/wy)); r['e2']=I(e_*2*ks[0]); r['e3']=I(e_*2)
  r['wl']=float(w3(np.array([l]))[0][0]); r['M2h']=np.sqrt(2*I(zone*w*(2*ks[2])**2)); r['M1h']=np.sqrt(2*I(zone*w*(2*ks[1])**2))
  r['xk']=np.sqrt(I(w*(x*k[0])**2)); r['dk']=np.sqrt(I(k[1]**2/w)); r['kw']=np.sqrt(I(w*k[0]**2))
  # level 4
  sg=1+x*x/64; S=np.sqrt(sg); eta,e1,e2=z,z1,z2; Wl=-phi1(x)+x/8/sg
  for j in range(5): r['K%d'%j]=float((np.abs(k[j])*S**(j+1)).max())
  from math import comb
  for n in range(4): r['KK%d'%n]=float((np.abs(sum(comb(n,a)*k[a]*k[n-a] for a in range(n+1)))*S**(n+2)).max())
  r['sa']=[float(np.abs((w1/w+(a-2)*x/32/sg)*S*eta+(2*a-4)*e1*S).max()) for a in (3,4,5)]
  r['sn']=[float(np.abs((w1/w+a*x/32/sg)*S*eta+2*a*e1*S).max()) for a in (1,2,3)]
  Wpp=(w2/w+2*(w1/w)*(x/8/sg)+ (4*(1/32/sg)-4*(x/32/sg)**2+16*(x/32/sg)**2))   # (w s^4)''/(w s^4)
  o2=(Wpp*eta**2+16*Wl*eta*e1+56*e1**2+8*eta*e2)*sg
  r['o1']=float(np.abs((Wl*eta+8*e1)*S).max()); r['o2p']=float(o2.max()); r['o2']=float(np.abs(o2).max()); r['o2in']=float(np.abs(o2[~zone]).max())
  dd=-3.5*c+3.5*k[1]**2+.5*(c*x-Q)*Wl; r['dfar']=float(dd[x>40].max()); r['Dd']=float((np.maximum(dd+.1875,0)*sg**2).max())
  om=w*sg**4*eta**8; r['qR']=np.sqrt(I(om*k[2]**2)); r['qF']=np.sqrt(I(om*(x*k[4]+4*k[3])**2)); r['c2']=float((1/(w*sg**2)).max())
  return {a:(float(b_) if isinstance(b_,np.floating) else b_) for a,b_ in r.items()}
if __name__=='__main__':
  H=os.path.dirname(os.path.abspath(__file__))+'/../out/v2num.jsonl'; done=set()
  if os.path.exists(H): done={(j['slab'],j['row']) for j in map(json.loads,open(H))}
  for i in (int(v) for v in sys.argv[1:]):
    for row in (0,8):
      if (i,row) not in done: open(H,'a').write(json.dumps(one(i,row))+'\n')
