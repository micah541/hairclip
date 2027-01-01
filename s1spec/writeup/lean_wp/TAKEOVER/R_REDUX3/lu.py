"""own recomputation of the Lemma-U clauses without comparison value: C3Tab (18), qD, int_W_em2s, the four sweep lists, and the four tail clauses.
Formulas typed from Lean (Defs2Far 168-182, NumUHairBasis 28-40, KerMisc 109, LaunchDefs 38-48). c3,qD,intW: arb. sweeps: float64, sup over Y exact through the single maximum of W, dense y grid + largest neighbour step."""
import re,sys,math,time
import numpy as np
from flint import arb,ctx
ctx.prec=120
L='/mnt/c/Users/micahw/hairclip/lean/CWFlow/Hairclip/'
T=''.join(open(L+f).read() for f in ('LemmaU/NumUHair.lean','LemmaU/QHLink.lean','Redux2/NumUFin.lean'))
def lit(n):
    m=re.findall(r'\b'+n+r' (?:≤|:=) \(?(-?[\d.]+(?:e-?\d+)?)\)?',T.replace('Q.',''))
    assert m and len(set(float(z) for z in m))==1,(n,m); return m[0]
ell=(arb(3)/2).log(); E=(-arb(6)/5).exp(); B=(-4*ell-arb(6)/5).exp(); g=361147; K=arb(1)/1000
W=lambda z:1/(E/z**4+1+B*z**4); zs=(E/B)**(arb(1)/8)
ok=True
cells=re.findall(r'(c3_\w+) : C3Tab \(([^)]*)\) \(([^)]*)\)',T); assert len(cells)==18
from fractions import Fraction as F
q=lambda s:F(s.replace(' ',''))
prev=F(56)
for n,a,b in cells:
    a,b=q(a),q(b); assert a==prev; prev=b; s=arb(0)
    for k in range(5):
        y=50*F(3,2)**k; lo=y/b; hi=F(3,2)*y/a; A=lambda r:arb(r.numerator)/r.denominator
        v=W(zs) if (A(lo)<=zs and zs<=A(hi)) else max(W(A(lo)),W(A(hi)),key=lambda t:float(t))
        s+=v*A(F(3,2)*y/28)*(1+g/A(y)**4)*(K/A(y)).exp()
    l=arb(lit(n)); r=bool(s<=l); ok&=r; print(n,a,b,float(s),float(l),'room %.2e'%float((l-s)/l),r)
print('last',prev)
s=sum((W(arb(350)/56*(arb(3)/2)**i) for i in range(80)),arb(0))+(arb(6)/5).exp()*(arb(56)/350*3/2)**4*(arb(16)/81)**80/(1-arb(16)/81)
v=(1+g/arb(350)**4)*(K/350).exp()*s/(arb(73492)/100000); print('qD',float(v),lit('qD'),'room %.2e'%float(1-v/arb(lit('qD'))))
# int_W: R=12, midpoint rule with |f''| bound replaced by Euler-type two-sided check: trapezoid at two steps + analytic tails (float)
def I(n):
    x=np.linspace(-12,12,n+1); l=math.log(1.5); f=np.exp(-2*x)/(np.exp(-4*(x+.3))+1+np.exp(4*(x-l-.3))); return (f.sum()-(f[0]+f[-1])/2)*24/n
i1,i2=I(20000),I(40000); tl=math.exp(1.2-24)/2+math.exp(4*math.log(1.5)+1.2-72)/6; print('int_W',i1+tl,i2+tl,lit('int_W_em2s'))
# sweeps
S=open(L+'LemmaU/NumUHairSweeps.lean').read()
def lst(n): m=re.search(r'def '+n+r' : List ℝ := \[([^\]]*)\]',S); return [float(z) for z in m.group(1).split(',')]
G=np.array(lst('uGrid')); print('grid',len(G),G[0],G[-1],bool((np.diff(G)>0).all()))
N=int(sys.argv[1]) if len(sys.argv)>1 else 200001; y=np.linspace(28,56,N); ab=2.140390000000001e-7
t=np.log(y/28)/math.log(2); S0=10*t**3-15*t**4+6*t**5; S1=30*t**2*(1-t)**2; D=1+g/y**4; ph=np.exp(1e-3/y)
fs=dict(inn=np.abs(2*S0*S1)/math.log(2)*D*ph*y/28,E=(28/y)**3*D*ph,X=D*ph*y/28,rs=y**-4*np.maximum(0,3.4276835e5*D-(1-4*ab)*g)*S0**2*ph*y/28)
En,Bn,zn=float(E),float(B),float(zs)
for nm,f in fs.items():
    l=np.array(lst('SWlist_'+nm)); assert len(l)+1==len(G); worst=-1; t0=time.time()
    for i in range(len(l)):
        lo,hi=y/G[i+1],y/G[i]
        if lo[0]>zn: z=lo
        elif hi[-1]<zn: z=hi
        else: z=np.clip(zn,lo,hi)
        z4=z**4; h=f/(En/z4+1+Bn*z4); j=int(h.argmax()); m=h[j]; st=np.abs(np.diff(h[max(0,j-2000):j+2001])).max()
        r=(m+st)/l[i]; 
        if r>worst: worst,wi=r,i
    tail=re.search(r'ST_'+nm+r' .*?≤ ([\d.e-]+) \* uYN',T).group(1); tv=(f*y**4).max()*math.exp(1.2)/(float(tail)*6.14115e4**4)
    print('sweep',nm,len(l),'worst ratio %.9f'%worst,'at',wi,'tail ratio %.9f'%tv,round(time.time()-t0),'s',flush=True)
