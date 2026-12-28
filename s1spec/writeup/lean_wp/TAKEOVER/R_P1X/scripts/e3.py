"""[cert] E3: P1Data.beta_mem, close, slope, start0, start5, len of first slab data: own code; Gamma0 modes parsed from the Lean file"""
import sys; sys.path.insert(0,'/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/R_P1X/scripts')
from own import *; import re,json
from fractions import Fraction as Q
ctx.prec=560; LE='/mnt/c/Users/micahw/hairclip/lean/CWFlow/Hairclip/C1/Gamma0Data.lean'; txt=open(LE).read()
b2q=[Q(re.search(r'def '+n+r' : ℚ := (\S+)',txt).group(1)) for n in ('b2_lo_q','b2_hi_q')]
body=txt[txt.index('private def gamma0Modes_0'):]; md=[tuple(map(int,m)) for m in re.findall(r'\((\d+), (-?\d+), (-?\d+)\)',body)]
print('modes',len(md),'distinct',len({m[0] for m in md}),'n=2 present',any(m[0]==2 for m in md),'max',max(m[0] for m in md))
j=json.load(open(O+'b2.json')); bq=Q(int(j['b2'][0]))*Q(2)**j['b2'][1]; print('beta in box',b2q[0]<bq<b2q[1],'distances %.2e %.2e'%(float(bq-b2q[0]),float(b2q[1]-bq)))
M=max(m[0] for m in md); c=[arb(0)]*M
for n,m,e in md: c[n-1]+=arb(m)*two(e)
beta=arb(int(j['b2'][0]))*two(j['b2'][1]); c[1]+=beta
N=2**17; th=vals(c,0,N); C=S=arb(0); dx=2*arb.pi()/N
for q in range(N//2+1):
    wt=arb(1)/2 if q in (0,N//2) else arb(1); p=dx*q+th[q]; C+=wt*p.cos(); S+=wt*p.sin()*(2*dx*q).sin()
a=arb(1)/128; G=(a+sum((abs(y)*(a*n).sinh() for n,y in enumerate(c,1)),arb(0))).cosh()*(2*a).cosh(); err=2*arb.pi()*G/((a*N).exp()-1)
C=dx*C+arb(0,up(err)); S=dx*S+arb(0,up(err)); print('closureInt(beta)',C.str(4),'I0 sin sin',S.str(12),'quad err %.1e'%up(err)); e=C.abs_upper()
h,D=loadC(-1); K=len(D)-1; M2=len(D[0]); st=[sum((D[k][n]*(-1)**k for k in range(K+1)),arb(0)) for n in range(M2)]
def nm(p): return (arb.pi()/2*sum((((c[n] if n<M else 0)-st[n])**2*arb(n+1)**(2*p) for n in range(M2)),arb(0))).sqrt()
A=nm(0)+2*e; B=nm(5)+64*e; g=json.load(open(O+'gate_-1.json')); print('start0 lhs',A.str(5),'start5 lhs',B.str(5),'theirs',g['jump'],'end',g['close']['A'],g['close']['Q'])
