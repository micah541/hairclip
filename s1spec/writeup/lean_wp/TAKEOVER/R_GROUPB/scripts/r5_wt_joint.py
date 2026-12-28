"""(1) exact Arith0 + FullNum on all slabs from printed numbers, Lean formulas (P2/Fixed0.lean, Time4.lean, Slab0.LamNum)
(2) |the + pi| at s = -1, 1 on all slabs, |ln lam jump|, l jump   (3) WtN s1,s2,s3 at (1.61, 2.29, 5.4) on slab 180, s = 1 by interval cells
(4) jumps of th0, th4 (L2 norms) at three joints"""
import json,sys
H='/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/'; sys.path.insert(0,H+'R_GROUPB/scripts'); sys.argv=['x','2']
from fractions import Fraction as F
import r2_norms as N
from flint import arb,fmpq,ctx
o=N.S(180,1); l=o.l[0]; ctx.prec=80
def cells(l,rho_n=4000,xn=64000):
    X1=float((l*N.Q(19,10)).upper()); 
    for k in range(16*64): yield arb((k+.5)/64,1/128),None,min(7,max(p for p in range(8) if N.ND[p]<=k/64))
    x=16.
    while x<1.02*float(l.lower())*.999: y=x*1.005; yield arb((x+y)/2,(y-x)/2*(1+1e-12)),None,7; x=y
    yield arb((x+1.0200001*float(l.upper()))/2,(1.0200001*float(l.upper())-x)/2*(1+1e-9)),None,7
    n=6000
    for k in range(n): t=(N.Q(2*k+1,2*n)+arb(0,1)*N.Q(1,2*n)); yield None,t,7
worst=[0.,0.,0.]; okk=True; lim=[arb('1.61'),arb('2.29'),arb('5.4')]
for x,rho,pc in cells(l):
    if x is None: x=(N.Q(51,50)+N.Q(22,25)*rho)*l
    ph=-N.Hw(x) if pc<7 else -arb(2.5)/x
    if pc<7:
        h=[N.Hf(a) for a in N.ND]; a=N.ND[pc]; ph=-(N.f2a(h[pc])+(x-a)*N.f2a((h[pc+1]-h[pc])/(N.ND[pc+1]-a)))
    sg=1+x*x/64
    if rho is None: ze,z1=arb(1),arb(0)
    else:
        t=rho; rho=N.Q(51,50)+N.Q(22,25)*t; x=rho*l; om=1-t; ze=om**3*(1+3*t+6*t*t); z1=-30*t**2*om**2/N.Q(22,25)
    # divide by sqrt(sg): u=ph sqrt(sg), v = x/(32 sqrt sg), sqrt(sg)*z1/l
    rs=sg.sqrt(); A=ph*rs; Bv=x/(32*rs); Cc=(1/rho**2/l**2+arb(1)/64).sqrt()*rho*z1 if rho is not None else arb(0)
    if pc==7: A=-arb(2.5)*(1/x**2+arb(1)/64).sqrt(); Bv=1/(32*(1/x**2+arb(1)/64).sqrt())
    e=[(A+j*Bv)*ze+q*Cc for j,q in ((1,4),(2,6),(3,7))]
    for j in range(2):
        v=abs(e[j]).upper(); worst[j]=max(worst[j],float(v)); okk&=bool(v<=lim[j])
    # s3: e^2 <= s3^2 ze.  With om=1-t, ze=om^3 g, z1=-(30/.88) t^2 om^2: e = om^2 E1
    if rho is not None:
        g=1+3*t+6*t*t; E1=(A+3*Bv)*om*g+7*(1/rho**2/l**2+arb(1)/64).sqrt()*rho*(-30*t*t/N.Q(22,25)); v=(om.abs_upper().sqrt()*abs(E1)/g.sqrt()).upper()     # |e|/sqrt(ze) = om^{1/2}|E1|/sqrt g
    else: v=abs(e[2]).upper()
    worst[2]=max(worst[2],float(v)); okk&=bool(v<=lim[2])
    if not (bool(v<=lim[2]) and all(bool(abs(e[j]).upper()<=lim[j]) for j in (0,1))): print('cell',x,rho,pc,[u.str(5) for u in e],v)
print('WtN s1,s2,s3 slab 180: ok',okk,'worst upper bounds',worst,flush=True); ctx.prec=160
_o=N.ser
N.ser=lambda c,s:_o([arb(v.mid()) for v in c],s)      # the base = midpoints of the stored balls, as in c1j
for i in (2,50,100,179):
    a=N.S(i,1); b=N.S(i+1,-1); lm=a.l[0].max(b.l[0]); 
    Xb=[v[0] for v in b.x]
    def loc(o,m):      # element of o containing the real point m
        X=[v[0] for v in o.x]; return next(f for f in range(o.n+1) if m>=X[f].lower() and m<=X[f+1].upper())
    pts=sorted([v[0] for v in a.x]+Xb+[arb(v) for v in N.ND[1:]],key=lambda v:float(v.mid())); cut=[pts[0]]
    for v in pts[1:]:
        if v-cut[-1]>arb(10)**-20: cut.append(v)
    s0=s4=arb(0); w1=arb(0); k3=k0=t0=arb(0); f4=arb(0)
    for p_,q_ in zip(cut,cut[1:]):
        m=(p_+q_)/2; ea,eb=loc(a,m),loc(b,m); L_=arb([0,1][1])*0
        # difference as polynomials in v in [0,1], y = p_+v(q_-p_); coefficient sums = sup over the cell
        from flint import arb_poly
        lin=lambda o,e:arb_poly([(p_-o.x[e][0])/o.h[e][0],(q_-p_)/o.h[e][0]])
        cs=lambda P:sum((c.abs_upper() for c in P.coeffs()),arb(0)).upper()
        d3=cs(a.k[ea][3](lin(a,ea))-b.k[eb][3](lin(b,eb))); dt=cs(a.th[ea](lin(a,ea))-b.th[eb](lin(b,eb))); k3=k3.max(d3); t0=t0.max(dt)
        for lo,hi in ((p_,q_),(2*lm-q_,2*lm-p_)):        # base cell and its mirror image; w <= w(lo), sg <= sg(hi)
            mm=(lo+hi)/2; pc=7 if mm>16 else next(p for p in range(7) if mm>N.ND[p] and mm<N.ND[p+1]); wl=abs(N.w(N.acb(lo),pc)).upper(); s4+=(wl*N.sg(hi)**4*d3**2*(hi-lo)).upper(); s0+=(wl*(dt+(2*abs(a.the-b.the)+dt))**2*(hi-lo)).upper()
    print('joint',i,a.n,b.n,'cells',len(cut)-1,'sup th0 diff',t0.str(3),'sup k3 diff',k3.str(3),'d0<=',s0.upper().sqrt().str(3),'d4<=',s4.upper().sqrt().str(3),flush=True)
