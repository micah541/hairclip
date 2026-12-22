import json,math
S='/home/claude/s1spec/step4/'
g=json.load(open(S+'t2/gamma0_final.json')); print({k:str(v)[:80] for k,v in g.items() if k!='b_hex'})
b=[float.fromhex(x) for x in g['b_hex']]; L0=float.fromhex(g['L0_hex'])
def rep(u,L,lab):
    c=2*math.pi/L
    k0=c*(1+sum((n+1)*v for n,v in enumerate(u))); kp=c*(1+sum((n+1)*v*(-1)**(n+1) for n,v in enumerate(u)))
    print(lab,'L',L,'k(alpha=0)',k0,'k(alpha=pi)',kp,'M',len(u))
rep(b,L0,'Gamma0')
for s in (1,10,40,60,80,90,95,96):
    d=json.load(open(S+f't3/p1/ckpt/slab_{s:05d}.json')); f=lambda v:int(v[0])*2.0**int(v[1])
    u=[f(v) for v in d['xbar']]; L=f(d['L']); rep(u,L,f'slab{s} t={f(d["t"]):.6g} X0={f(d["X0"]):.5g}')
import numpy as np
n=np.arange(1,len(u)+1);N=20001
al=np.linspace(0,math.pi,N);th=np.zeros(N)
for i,v in zip(n,u):
    if v: th+=v*np.sin(i*al)
z=np.exp(1j*(-math.pi/2+al+th));h=al[1]-al[0]
X=f(d['X0'])+L/2/math.pi*np.concatenate([[0],np.cumsum((z[1:]+z[:-1])/2*h)])
print('X(0)',X[0],'X(pi)',X[-1],'re range',X.real.min(),X.real.max())
dt=np.gradient(al+th,al)*2*math.pi/L; j=np.argmax(abs(dt)); print('max|k| at alpha',al[j],dt[j])
