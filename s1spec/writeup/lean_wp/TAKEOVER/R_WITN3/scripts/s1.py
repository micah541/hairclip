"""Own reader of S1FINE/data/prof_A.pkl (Taylor pieces of width 1/16 of k,m,p,q)."""
import sys; sys.path.insert(0,__file__.rsplit("/",1)[0])
from lb import *
import pickle
d=pickle.load(open(T+'S1FINE/data/prof_A.pkl','rb')); ctx.prec=300
PC=[[arb_poly([arb(m,r) for m,r in v]) for v in piece] for piece in d['pieces']]; sig=arb(*d['sig']); thinf=arb(*d['thinf']); h16=Q(1,16)
TH=[arb(0)]
for p in PC: TH.append(TH[-1]+p[0].integral()(h16))
ctx.prec=192
def pc(x): i=max(0,min(int(float(x)*16),len(PC)-1)); return i,arb(x)-Q(i,16)
def S1(x):
    """k,m,p,q,theta at x"""
    i,t=pc(x); c=PC[i]; return c[0](t),c[1](t),c[2](t),c[3](t),TH[i]+c[0].integral()(t)
beta=thinf-arb.pi()/2                 # T = -i e^{i theta}; ray direction = lim T
if __name__=='__main__':
    import json
    o=dict(pieces=len(PC),sig=sig.str(25),thinf=thinf.str(25),k0=PC[0][0](arb(0)).str(25),p0=PC[0][2](arb(0)).str(25)); r=[0.]*4; j=0.; rad=0.; rr=0.
    for i,c in enumerate(PC):
        for t in (Q(1,100),Q(1,32),Q(3,50)):
            k,m,p,q=[v(t) for v in c]; D=[v.derivative()(t) for v in c]; res=(D[0]-m,D[1]-p/4,D[2]+k*q,D[3]-1-k*p)
            for a,v in enumerate(res): r[a]=max(r[a],float(abs(v).upper()))
            rad=max(rad,*[float(v.rad()) for v in (k,m,p,q)]); rr=max(rr,float((k.rad()/abs(k)).upper()) if i>400 else 0.)
        if i+1<len(PC): j=max(j,max(float(abs(a(h16)-b(arb(0))).upper()) for a,b in zip(c,PC[i+1])))
    k,m,p,q,_=S1(arb(0)); o.update(ode_res_sup=r,joint=j,max_rad=rad,rel_rad_k_far=rr,m0=m.str(5),q0=q.str(5),k60=S1(arb(60))[0].str(8),k75=S1(arb(75))[0].str(8),sig_minus_q64=(S1(arb(64))[3]-64-sig).str(5),thinf_minus=(S1(arb(79))[4]-thinf).str(5)); print(json.dumps(o,indent=0))
