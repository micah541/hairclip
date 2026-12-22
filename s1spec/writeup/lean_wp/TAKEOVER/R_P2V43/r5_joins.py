"""Continuity of the v2 base across slab joins: right end of slab i vs left end of slab i+1: ell, lnlam, c, t and kappa at sample points (arb)."""
import sys; sys.dont_write_bytecode=True
S='/home/claude/s1spec/step4/'; sys.path[:0]=[S+'t6',S+'t1']
import json
from base import SlabBase
from flint import arb
m=json.load(open(S+'t1/polished_v2/manifest.json')); want=[i for i in range(1,180) if m[i]['n_el']!=m[i+1]['n_el'] or i in (2,90,179)]
def ev(B,tc,x):
    k=[b(tc) for b in B.x]; e=max(j for j in range(B.N) if float(k[j].mid())<=x); h=k[e+1]-k[e]; s=(arb(x)-k[e])*2/h-1
    d,_=B.local_coeffs(e); out=[]
    from flint import arb_poly
    p=sum((B.Ns[q]*dq(tc) for q,dq in enumerate(d)),arb_poly([0]))
    for j in range(5): out.append(p(s)*(2/h)**j); p=p.derivative()
    return out
worst=[0]*5; ws=0; tm=0
for i in want:
    a=SlabBase(i,poldir=S+'t1/polished_v2'); b=SlabBase(i+1,poldir=S+'t1/polished_v2'); n1,n2=a.n,b.n; P,M=arb(1),arb(-1)
    ws=max([ws]+[float(abs(a.Y[n1+j](P)-b.Y[n2+j](M)).upper()) for j in range(4)]); L=float(a.ell(P).mid())
    tm=max(tm,abs(a.tau0+a.d['dt']-b.tau0))
    for f in (1e-3,.003,.01,.02,.05,.1,.2,.35,.5,.61,.7,.77,.85,.93,.99): 
        for j,(u,v) in enumerate(zip(ev(a,P,f*L),ev(b,M,f*L))): worst[j]=max(worst[j],float(abs(u-v).upper()))
print('joins checked',len(want),want,'\nmax |ell,lnlam,c,t jump|',ws,' max |k^(j) jump|',worst,'tau mismatch',tm)
