"""[float] own simulation of the error recursion over graded short slabs + 96 stored slabs, structure Arith per slab.
A1=e^{(mu+eta)h}(A0+r0 h); Q1=max(Q0+jump5, L^5 A1, 2 r3/L^2); Lam=(Q1/A1)^(1/5); s_j=sqrt2 Lam^(j+1/2) A1."""
import json,math,re,numpy as np
R=json.load(open('../out/rates.json')); P='/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/P1X/out/fore_t.log'
f=[l.split() for l in open(P) if re.match(r'^\d+ [\d.]',l)]; fi=[float(a[1]) for a in f]; fm=[float(a[3])*float(a[2])**4 for a in f]
ck=json.load(open('/home/claude/s1spec/step4/t3/p1/ckpt/slab_00096.json')); hs=[q['h'] for q in ck['history']]; tau=np.concatenate([[0],np.cumsum(hs)])
ti=[r['tau'] for r in R]; ii=[r['i'] for r in R]; lin=lambda v:np.interp(np.arange(97),ii,np.log(v))
opt=np.exp(lin([r['mu'] for r in R])); fidx=[int(a[0]) for a in f]; cer=np.exp(np.interp(np.arange(97),fidx,np.log(fm))); L0=np.exp(lin([r['L'] for r in R])); T=[np.exp(lin([r['T'][q] for r in R])) for q in range(5)]
e96=[4.5754046918e-15,4.6775304378e-13,6.8620782601e-11,1.2812898986e-8,2.9634409772e-6]; dist=[2.3e-23,6.5e-20,1.86e-16,5.3e-13,1.516e-9]
lm=lambda a,b:(b-a)/math.log(b/a) if abs(b/a-1)>1e-9 else a
def run(mu,rh,Lf=1.,Tf=1.,show=()):
    A=2e-55; Q=4.4e-36; mn=None; out=[]
    grid=[(0,1e-13)]; a=1e-13
    while a<hs[0]: b=min(2*a,hs[0]); grid.append((a,b)); a=b
    S=[(mu[0]+(mu[1]-mu[0])*(b/hs[0]),b-a,0) for a,b in grid[1:]]+[(lm(mu[i],mu[i+1]),hs[i],i) for i in range(1,96)]
    for m,h,i in S:
        A=math.exp(m*h)*(A+rh(i)); L=max(L0[i],L0[i+1])*Lf; Q=max(Q*(1+1e-6),L**5*A); lam=(Q/A)**.2; s=[2**.5*lam**(j+.5)*A for j in range(5)]
        t=[max(T[q][i],T[q][i+1])*Tf for q in range(5)]; eta=((t[0]+s[1])*s[1]+2*t[1]*s[0])**2*512*h; small=math.pi*t[0]*s[0]*2048
        if i in show and (not out or out[-1][0]!=i): out.append((i,'%.1e'%A,'%.1e'%Q,'eta h %.0e'%eta,'small %.0e'%small))
    return A,Q,[(e-d)/x for e,d,x in zip(e96,dist,s)],out
G=lambda mu:sum(lm(mu[i],mu[i+1])*hs[i] for i in range(96)); print('exponent: optimum %.1f certificate %.1f'%(G(opt),G(cer)))
allowed=lambda mu,Aend:[Aend*math.exp(-sum(lm(mu[q],mu[q+1])*hs[q] for q in range(i,96))) for i in range(97)]
al=allowed(cer,5e-21)
sh=(0,1,2,5,10,20,47,72,88,92,95)
print('allowed r0h budget if ONE slab took it all:',{i:'%.0e'%al[i] for i in (0,1,2,4,8,16,32,48,64,72,80,88,90,92,94,95)})
worst2=lambda mu:2*mu-opt      # slack doubled
for name,mu,Lf,Tf,k in (('base, r0h=allowed/100',cer,1,1,100),('r0h=allowed/10',cer,1,1,10),('r0h=allowed/100, r0 x2',cer,1,1,50),('T x2 (L x2)',cer,2,2,100),('slack doubled',worst2(cer),1,1,100),('mu x1.05',cer*1.05,1,1,100),('mu x1.1',cer*1.1,1,1,100),('mu x2',cer*2,1,1,100),('optimum rate',opt,1,1,100)):
    A,Q,m,o=run(mu,lambda i:al[i]/k,Lf,Tf,sh if 'base' in name else ()); print('%-26s exponent %.1f A_end %.1e Q %.1e margins e96/s_j'%(name,G(mu),A,Q),['%.2g'%x for x in m]); [print('   ',x) for x in o]
for name,mu,Lf in (('cert',cer,1),('L x2',cer,2),('slack doubled',worst2(cer),1),('mu x2',2*cer,1)):
    L=L0[96]*Lf; Am=(e96[4]-dist[4])/(2**.5*L**4.5); a=allowed(mu,Am); print('largest A_end',name,'%.1e'%Am,'-> A allowed at slab 1: %.0e, 48: %.0e, 88: %.0e, 95: %.0e'%(a[1],a[48],a[88],a[95]))
