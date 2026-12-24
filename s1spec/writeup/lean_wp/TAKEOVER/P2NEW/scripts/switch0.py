# [arb midpoints, quadrature float] initial error u0 = theta_true(t96, lam*x) - theta~(tau_a, x): P1 centre against base slab 2 at t_ca, NO modulation.
import sys, os, json, numpy as np
S4='/home/claude/s1spec/step4'
for p in ('t1','t6','p2/t6c'): sys.path.insert(0,S4+'/'+p)
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import rep
XT=[float.fromhex(v) for v in json.load(open(S4+'/p2/out_v42/tip_knots.json'))['xtip']]
_i=rep.Mesh.__init__
def ini(s,*a,**k): _i(s,*a,**k); s.xtip=np.array(XT)
rep.Mesh.__init__=ini
import slabc as SC, tp as T
from flint import arb, acb, acb_poly, ctx
from base import SlabBase
from fe import Wt
wt=Wt([0,2,4,6,8,10,13,16],[0,.45,.5,.7,.6,.65,.6,5/32])
r=json.load(open(S4+'/t3/p1/ckpt/slab_00096.json')); j2=lambda v: arb(int(v[0]))*arb(2)**int(v[1])
B=SlabBase(2,D=20,poldir=S4+'/t1/polished_v2'); ctx.prec=256; tc=arb(982986695892350)/arb(2)**50
u=[arb(0)]+[j2(v) for v in r['xbar']]; Lc=j2(r['L'][:2]); 
pol=[acb_poly([acb(c*arb(n)**j) for n,c in enumerate(u)]) for j in range(5)]
lam=B.Y[B.n+1](tc).exp(); ell=B.ell(tc); s=2*arb.pi()/Lc*arb(lam.mid()); lP=None
z0=acb(-1); th1=pol[1](z0).real; ktip=-(2*arb.pi()/Lc)*(1+th1); print('lam~',lam.str(20),'lamP=K0/ktip',(arb(rep.K0)/ktip).str(20),'ell~',ell.str(15),'ell true',(Lc/2/lam).str(15),'clock t~-t96',(B.Y[B.n+3](tc)-j2(r['t'][:2])).str(5))
g,wg=np.polynomial.legendre.leggauss(8); Z=T.tconst(arb(0)); st=dict(Qe=Z,rte=Z,the=T.tconst(-arb.pi()/2)); X=[];Wq=[];U=[]
for e in range(B.N):
  A=SC.std_element(B,e,st); xe=B.x[e](tc); h=B.h[e](tc)
  for gg,w in zip(g,wg):
    x=xe+h*(1+arb(gg))/2; al=arb.pi()-s*x; z=acb(al.cos(),al.sin()); P=[p(z) for p in pol]
    th=[P[0].imag,P[1].real,-P[2].imag,-P[3].real,P[4].imag]
    tr=[al+th[0]-3*arb.pi()/2,-s*(1+th[1]),s**2*th[2],-s**3*th[3],s**4*th[4]]
    ba=[A[n].at(arb(gg))(tc) for n in ('th','kap','kx','kxx','kxxx')]
    U.append([float((a-b).mid()) for a,b in zip(tr,ba)]); X.append(float(x.mid())); Wq.append(float((h/2).mid())*w)
  st=dict(Qe=A['Q'].at(arb(1)),rte=A['rt'].at(arb(1)),the=A['th'].at(arb(1)))
X=np.array(X);Wq=np.array(Wq);U=np.array(U); np.savez('/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/P2NEW/out/data/u0.npz',X=X,U=U,Wq=Wq)
w=wt(X)[0]; sg=1+(X/8)**2
for lab,m in (('all',X>0),('x<40',X<40),('x>40',X>40)): print(lab,'|u0^(j)|_{W_j}, j=0..4:',['%.2e'%np.sqrt(np.sum((Wq*w*sg**j*U[:,j]**2)[m])) for j in range(5)],'sup',['%.1e'%abs(U[m,j]).max() for j in range(5)])
sa=float(s.mid()); e=[4.5754046918e-15,4.6775304378e-13,6.8620782601e-11,1.2812898986e-8,2.9634409772e-6]
print('ball in x-units',[ej*sa**j for j,ej in enumerate(e)],'norms |ball|_{W_j} on [0,l]:',['%.2e'%(ej*sa**j*np.sqrt(np.sum(Wq*w*sg**j))) for j,ej in enumerate(e)])
