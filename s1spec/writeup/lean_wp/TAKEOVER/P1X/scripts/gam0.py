# [cert] Gamma_0 modes from the Lean data; b2 to 80 digits; the two closure numbers
import sys; sys.path.insert(0,'/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/P1X/scripts')
from base import *
import re
from flint import acb
from fractions import Fraction
LE='/mnt/c/Users/micahw/hairclip/lean/CWFlow/Hairclip/C1/Gamma0Data.lean'
def modes():
    out=[]
    for m in re.finditer(r'\((\d+),\s*(-?\d+),\s*(-?\d+)\)',open(LE).read()): out.append(tuple(map(int,m.groups())))
    return out
def dft_vals(co,N):
    """values at 2 pi j/N of sum co[n-1] sin(n x) (co arb), via acb.dft"""
    X=[acb(0)]*N
    for n,c in enumerate(co,1): X[n]=acb(0,1)*c        # sum i c e^{-i n x} -> real part = c sin
    return [z.real for z in acb.dft(X)]
def closure(b2,md,N):
    M=max(n for n,_,_ in md); co=[arb(0)]*M
    for n,m,e in md: co[n-1]=arb(m)*arb(2)**e
    co[1]=co[1]+b2
    v=dft_vals(co,N); tp=2*arb.pi()/N; C=C1=arb(0)
    for j in range(N//2+1):
        wt=arb(1)/2 if j in(0,N//2) else arb(1); ph=tp*j+v[j]
        C+=wt*ph.cos(); C1-=wt*ph.sin()*(2*tp*j).sin()
    a=arb(1)/100; s=sum((abs(c)*(a*n).sinh() for n,c in enumerate(co,1)),arb(0)); G=(a+s).cosh()*(2*a).cosh()
    err=2*arb.pi()*G/((a*N).exp()-1); r=arb(0,ub(err))
    return tp*C+r,tp*C1+r,co
