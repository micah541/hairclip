"""whole-curve reader on a tc-ball t=t0+s: kappa on element e as sum_{m<=M} s^m p_m(u) (Taylor in s, p_M ball), outer knots XT(1+C ell^3)^(1/3)."""
from mybase import *
import numpy as np
from flint import arb_mat,arb_series
MT=3
def pad(c,n): return (c+[arb(0)]*n)[:n]
class Whole:
    def __init__(s,sl):
        d=pickle.load(open(S4+'t1/polished_v2/slab_%03d.pkl'%sl,'rb')); s.Y=d['Yn']; s.P=d['cfg']['P']; s.C=[arb(float(v)) for v in d['C']]; s.N=d['N']; s.n=d['n']; s.dt=arb(float(d['dt'])); s.L=lagr(); s.cache={}; assert s.N==40+len(s.C)+1 and d['cfg']['XT']==40.
        s.nb=s.P-9; s.idx={}; k=0
        for j in range(s.N+1):
            for m in range(5):
                if (j,m) not in ((0,0),(0,1),(0,3),(s.N,1),(s.N,3)): s.idx[j,m]=k;k+=1
            if j<s.N:
                for i in range(s.nb): s.idx[j,'b',i]=k;k+=1
        assert k==s.n
        s.PB=[AP(bub(i)) for i in range(s.nb)]; s.NB=[q(Fr(nrm(bub(i)))) for i in range(s.nb)]; s.NLa=[q(Fr(v)) for v in NL]
        s.ell=s.yk(s.n); s.lnlam=s.yk(s.n+1); s.tip=Tip(sl,1)
    def yk(s,k):
        if k not in s.cache: s.cache[k]=sum((s.L[j]*dec(s.Y[j][k]) for j in range(9)),arb_poly([0]))
        return s.cache[k]
    def _cf(s,t):
        """time-series (cap MT+1) of local coefficients, knots"""
        ctx.cap=MT+1; S=lambda p:arb_series(pad(p(arb_poly([t,1])).coeffs(),MT+1),MT+1); K=lambda a:arb_series([a],MT+1)
        l=S(s.ell); l3=l*l*l; x=[K(v) for v in XT]+[((1+C*l3).log()*(arb(1)/3)).exp()*40 for C in s.C]+[l]; h=[]
        for e in range(s.N):
            if e<40: h.append(x[e+1]-x[e])
            elif e==s.N-1: b=x[e]; h.append(((1-64000*s.C[-1])*l3-64000)/(l*l+l*b+b*b))
            else: a,b=x[e+1],x[e]; Cb=s.C[e-41] if e>40 else arb(0); h.append((s.C[e-40]-Cb)*64000*l3/(a*a+a*b+b*b))
        rat=[K((h[e+1].coeffs()[0]/h[e].coeffs()[0]).sqrt()) if e<39 else (h[e+1]/h[e]).sqrt() for e in range(s.N-1)]; cf=[]
        for e in range(s.N):
            o=[]
            for sd,j in ((0,e),(1,e+1)):
                f=(K(arb(1)) if e==0 else rat[e-1]) if sd==0 else (K(arb(1)) if e==s.N-1 else 1/rat[e]); fp=K(arb(1))
                for m in range(5): o.append((S(s.yk(s.idx[j,m]))*(1/s.NLa[m]) if (j,m) in s.idx else K(K0 if (j,m)==(0,0) else arb(0)))*fp); fp=fp*f
            for i in range(s.nb): o.append(S(s.yk(s.idx[e,'b',i]))*(1/s.NB[i]))
            cf.append([pad(v.coeffs(),MT+1) for v in o])
        return cf,x,h
    def at(s,t):
        t0=t.mid(); r=t-t0; sh=arb_poly([t0,1])
        def comb(a,b): return [a[m] if m<MT else b[m] for m in range(MT+1)]
        def val(c):
            v=arb(0)
            for z in c[::-1]: v=v*r+z
            return v
        ev=lambda p:(lambda c:val(c[:MT]+[arb_poly(c[MT:])(r)] if len(c)>MT else pad(c,MT+1)))(p(sh).coeffs())
        B=type('B',(),{})(); B.ell=ev(s.ell); B.c=ev(s.tip.c); B.b=ev(s.tip.b); B.ellt=ev(s.ell.derivative())*2/s.dt; B.lam=ev(s.lnlam).exp(); B.r=r
        ctx.cap=MT+1; dl=lambda t:(lambda l:pad((l.derivative()*(1/arb_series(pad(l.coeffs(),MT),MT))).coeffs(),MT))(arb_series(pad(s.ell(arb_poly([t,1])).coeffs(),MT+1),MT+1))
        a_,b_=dl(t0),dl(t); B.dlnl=(a_[0]+(a_[1]+b_[2]*r)*r)*2/s.dt
        c0,x0,h0=s._cf(t0); c1,x1,h1=s._cf(t); g=lambda a,b:val(comb(pad(a.coeffs(),MT+1),pad(b.coeffs(),MT+1))); B.els=[]; Qe=[arb(0)]*(MT+1); Qv=arb(0)
        rp=[arb(1)]; [rp.append(rp[-1]*r) for _ in range(2*MT)]
        for e in range(s.N):
            E=El(); E.x=XT[e] if e<=40 else g(x0[e],x1[e]); E.h=g(h0[e],h1[e]); E.PB=s.PB; E.M=arb_mat([comb(a,b) for a,b in zip(c0[e],c1[e])]); E.sp=rp[:MT+1]; E.Q=None
            if e<40:
                kp=[sum((p*E.M[i,m] for i,p in enumerate(PHL+PHR+s.PB)),arb_poly([0])).derivative() for m in range(MT+1)]; ih=1/E.h; E.Q=[]
                for m in range(MT+1):
                    v=arb_poly([0])
                    for i in range(MT+1):
                        for j in range(MT+1):
                            if i+j==m or m==MT and i+j>m: v=v+kp[i]*kp[j]*(rp[i+j-m] if m==MT else 1)
                    E.Q.append(v.integral()*ih+Qe[m])
                Qe=[p(arb(1)) for p in E.Q]; Qc=val(Qe)
            else:
                sup=max(float(abs(E.ser((i+.5)/8,.5/8,1,2)[1]).upper()) for i in range(8)); d=arb(sup)**2/E.h*arb(.5,.5); E.V=Qc+Qv+d; Qv=Qv+d
            B.els.append(E)
        return B
_BC={}
class El:
    def Qat(s,um):
        if s.Q is None: return s.V
        v=arb(0)
        for p,z in zip(s.Q,s.sp): v=v+p(arb(um))*z
        return v
    def ser(s,um,r,ball,n):
        """Taylor coefficients in u at um (ball: on the cell) of kappa"""
        key=(um,len(s.PB))
        if key not in _BC:
            if len(_BC)>20000: _BC.clear()
            sh=arb_poly([arb(um),1]); o=[]
            for p in PHL+PHR+s.PB: o.append(pad(p(sh).coeffs(),12))
            _BC[key]=arb_mat(o).transpose()
        if not hasattr(s,'cc') or s.cc[0]!=um:
            M=_BC[key]*s.M; s.cc=(um,[sum((M[i,m]*s.sp[m] for m in range(MT+1)),arb(0)) for i in range(12)])
        c=s.cc[1]
        if ball: c=arb_poly(c)(arb_poly([arb(0,1)*arb(r),1])).coeffs()
        return pad(c[:],n)
