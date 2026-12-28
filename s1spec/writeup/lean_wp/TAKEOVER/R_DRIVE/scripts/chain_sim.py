"""[float] worst-case error chain on the pilot's time grid: injection .1 (first 3 slabs) or .03 times max(allow,A) per slab, growth = c x (rates.json optimum) integrated finely.
s4 = sqrt(2) Lam^4.5 A with Lam=L at the end (L=1646 [cert, gate 95])."""
import json,re,numpy as np
L=json.load(open('../R_P1X/out/rates.json')); L=L['rates'] if isinstance(L,dict) else L
t=np.array([r['tau'] for r in L]); mu=np.array([r['mu'] for r in L])
ck='/home/claude/s1spec/step4/t3/p1/ckpt/slab_00096.json'; tau=np.concatenate([[0],np.cumsum([h['h'] for h in json.load(open(ck))['history']])]); t=np.array([tau[r['i']] for r in L])
# G via log-linear mu between the checkpoints used (47 points)
seg=np.diff(t)*np.where(abs(np.log(mu[1:]/mu[:-1]))>1e-9,(mu[1:]-mu[:-1])/np.log(mu[1:]/mu[:-1]),mu[1:]); G=np.concatenate([[0],np.cumsum(seg)]); print('optimum exponent',G[-1])
fo=json.load(open('../P1X/out/fore.json')); Gs=[x[1] for x in fo]; Gv=[x[4] for x in fo]; al=lambda s:3e-21*np.exp(-1.06*(Gv[-1]-np.interp(s,Gs,Gv)))
s=[l.split('s=')[1].split() for l in open('out/margins_pilot.txt') if ' s=' in l]; s=np.array([float(x[0]) for x in s]+[t[-1]])
for c in (1.12,1.25,1.4):
    for split in (1,2):
        g=np.interp(np.linspace(0,len(s)-1,split*(len(s)-1)+1),range(len(s)),s); A=0.; m=0
        for i in range(len(g)-1):
            A=(A+(.1 if i<3 else .03)*max(al(g[i]),A))*np.exp(c*(np.interp(g[i+1],t,G)-np.interp(g[i],t,G))); m=max(m,A/al(g[i+1]))
        print(f'growth {c*G[-1]:.1f} slabs {len(g)-1}: A_end={A:.2e} max A/allow={m:.2e} s4={2**.5*1646**4.5*A:.2e} vs 2.9634e-06')
