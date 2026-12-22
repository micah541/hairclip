"""axis position of the frame: X_tip(slab 96 of P1) + int -k_ss nu dt, dt=lam^4 dtau (data: kappa''(0), ln lam, all base slabs)"""
import sys,os,json,glob; sys.path.insert(0,'/home/claude/s1spec/step4/t6')
from base import SlabBase
from flint import arb,arb_poly
import math
POL='/home/claude/s1spec/step4/t1/polished_v2'; tot=0; tt=0; rows=[]
for s in range(1,181):
    if not os.path.exists(f'{POL}/slab_{s:03d}.pkl'): print('no slab',s); continue
    SB=SlabBase(s,poldir=POL); v=[];n=SB.n; r=[]
    for tc in (-1,-.5,0,.5,1):
        t=arb(tc); d,_=SB.local_coeffs(0); p=arb_poly([0])
        for q,dq in enumerate(d): p=p+SB.Ns[q]*dq(t)
        h=SB.x[1](t)-SB.x[0](t); k2=float((p.derivative().derivative()(arb(-1))*4/h/h).mid()); L=math.exp(float(SB.Y[n+1](t).mid()))
        v.append(-k2*L); r.append(L**4)
    b=(7,32,12,32,7); dt=float(SB.dt.mid()); tot+=dt/90*sum(x*y for x,y in zip(b,v)); tt+=dt/90*sum(x*y for x,y in zip(b,r)); rows.append((s,dt,k2,L,tot,tt))
    if s in(1,2,90,180): print(s,'dtau',dt,'k2(0)',k2,'lam',L,'sum dX',tot,'sum dt',tt,flush=True)
json.dump(rows,open('out/xi.json','w'))
