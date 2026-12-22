"""ClosureSigns: evaluate Lean's closureInt at the two Lean endpoints from Gamma0Data.lean (acb DFT + trapezoid; quadrature aliasing estimated by doubling, not bounded). Also compares modes / interval with step 4's gamma0 JSON."""
import re,json
from fractions import Fraction as Fr
from flint import arb,acb,ctx,fmpq
ctx.prec=160
t=open('/mnt/c/Users/micahw/hairclip/lean/CWFlow/Hairclip/C1/Gamma0Data.lean').read()
q=lambda n:re.search(r'def %s : ℚ :=\s*([^\n]+(?:\n\s+[^\n]+)?)'%n,t)[1]
print('lo',q('b2_lo_q')[:120]); print('hi',q('b2_hi_q')[:120])
def par(s):
    s=re.sub(r'/-.*?-/','',s).replace('(','').replace(')','').strip(); s=s.split('\n')[0]
    return Fr(eval(re.sub(r'(\d[\d_.]*(?:e-?\d+)?)',r'Fr("\1")',s.replace('^','**')))) if '/' in s or '*' in s else Fr(s)
lo,hi=par(q('b2_lo_q')),par(q('b2_hi_q')); print('width',float(hi-lo))
ms=[(int(a),int(b),int(c)) for a,b,c in re.findall(r'\((\d+), (-?\d+), (-?\d+)\)',t)]; print(len(ms),'modes; sum|b_n| tail n>3000: ',sum(abs(b)*2.**c for a,b,c in ms if a>3000))
F=lambda f:arb(fmpq(f.numerator,f.denominator))
def C(b2,N):
    v=[acb(0)]*N
    for n,m,e in ms+[(2,None,None)]:
        c=F(b2) if m is None else arb(m)*arb(2)**e
        v[n]=v[n]+acb(0,-c/2); v[N-n]=v[N-n]+acb(0,c/2)
    y=acb.dft(v,inverse=True); s=arb(0); pi=arb.pi()
    for j in range(N): s+=(2*pi*j/N+(y[j]*N).real).cos()
    return s*pi/N
for N in (16384,32768):
    a,b=C(lo,N),C(hi,N); print(N,'C(lo)',a.str(8),'C(hi)',b.str(8),'slope',((b-a)/F(hi-lo)).str(8),flush=True)
