"""literal NumSliver G0..G3 (sDer i of 1/zeta(.+c) at log sigma minus delta_i0), Lean junk 0^-1=0 for i=0; mp float, sampled."""
from mpmath import mp,mpf,taylor,binomial,factorial
mp.dps=40
def S7(t):
    t=max(mpf(0),min(mpf(1),t)); return 35*t**4-84*t**5+70*t**6-20*t**7
import re
def zeta(x): return S7((x-mpf('10.25'))/6)*(1-S7((x-57)/3))
eR=mpf('4.388123301592984e-10'); X0=mpf('2.2490776505')
lit=[1.9538373523638e-14,1.1862371793419e-9,5.4012672378048e-5,1.6394134304207]
def jets(x):  # derivatives of 1/zeta at x<16.25 by exact polynomial taylor
    t=(x-mpf('10.25'))/6
    p=lambda s:35*s**4-84*s**5+70*s**6-20*s**7
    a=taylor(p,t,3); a=[a[i]/mpf(6)**i for i in range(4)]
    b=[1/a[0]]
    for n in range(1,4): b.append(-sum(a[k]*b[n-k] for k in range(1,n+1))/a[0])
    return [b[i]*factorial(i) for i in range(4)]
def D(s,c):
    x=s+c
    if x>=mpf('16.25') and x<=57: return [0,0,0,0]
    d=jets(x); return [d[0]-1,s*d[1],s*d[1]+s*s*d[2],s*d[1]+3*s*s*d[2]+s**3*d[3]]
M=[0]*4
s0=14-eR; s1=mpf('16.25')-X0
for i in range(41):
    s=s0+(s1-s0)*i/40
    for j in range(41):
        c=X0+(mpf('16.25')-s-X0)*j/40+0
        if c<X0: continue
        M=[max(m,abs(v)) for m,v in zip(M,D(s,c))]
print('sampled sup, c in [X0lo, 16.25-sigma]:',[mp.nstr(m,14) for m in M]); print('ratio to literal:',[mp.nstr(m/l,12) for m,l in zip(M,lit)])
for c in (26,42,43,44,45,46,60):
    x=mpf(14)+c; z=zeta(x); print('c',c,'x',x,'G0 lhs',mp.nstr(abs((1/z if z else 0)-1),6))
