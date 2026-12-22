"""Independent check of the (SE)-corrected base and of its residual r (enters every forcing). At time tc: theta by exact piecewise antiderivative of kappa,
W = -DS1 + int e^{i theta} by 40-pt Gauss-Legendre per element, a1, a2 by own Newton from the closing conditions; V~ = Im(conj T dW/dtau|_x) by a 4-point
time difference; r = V~ - (-k'' + c p + b n).  Compared with the t6c jets hull of r and with a1, a2.  Only the stored polynomial data are shared."""
import sys; sys.dont_write_bytecode=True
S='/home/claude/s1spec/step4/'; sys.path[:0]=[S+'t6',S+'t1']
import json,numpy as np
from base import SlabBase
from flint import arb,acb,arb_poly,ctx
ctx.prec=160; NG=40; GL=[arb.legendre_p_root(NG,k,weight=True) for k in range(NG)]; I=acb(0,1); PI=arb.pi()
psi=arb_poly([0,1])**6*arb_poly([1,-1])**6; ip=psi.integral()
def BB(u):
    t=5*u-3
    if t<=0: return arb(0),arb(0),arb(0)
    if t>=1: return arb(1),arb(0),arb(0)
    return 12012*ip(t),60060*psi(t),60060*5*psi.derivative()(t)
class Cur:
    def __init__(s,B,tc):
        s.k=[x(tc) for x in B.x]; s.el=B.ell(tc); s.c=B.c(tc); s.b=B.b(tc); s.p=[]; s.th=[-PI/2]; ctx.prec=160
        for e in range(B.N):
            d,_=B.local_coeffs(e); p=sum((B.Ns[q]*dq(tc) for q,dq in enumerate(d)),arb_poly([0])); s.p.append(p); P=p.integral(); h=s.k[e+1]-s.k[e]
            s.th.append(s.th[-1]+(P(arb(1))-P(arb(-1)))*h/2)
        s.a1=-(s.th[-1]+3*PI/2); s.a2=arb(0); s.cuts=[]
        for e in range(B.N):
            c=[s.k[e]]+[u*s.el for u in (arb(3)/5,arb(4)/5) if s.k[e]<u*s.el<s.k[e+1]]+[s.k[e+1]]
            s.cuts.append(c)
        for _ in range(4):
            F=s.W(None).imag; s.a2+=arb(1,0)*0
            a=s.a2; J=arb(0)
            for e in range(B.N):
                if s.k[e+1]>s.el*arb('0.6') and s.k[e]<s.el*arb('0.8'): J+=s.seg(e,None,lambda th,u:th.cos()*BB(u)[1]/s.el)
            s.a2=arb((a-F/J).mid())
        s.F=s.W(None).imag
    def theta(s,e,x):
        h=s.k[e+1]-s.k[e]; P=s.p[e].integral(); t=(x-s.k[e])*2/h-1; u=x/s.el; b=BB(u); return s.th[e]+(P(t)-P(arb(-1)))*h/2+s.a1*b[0]+s.a2/s.el*b[1],u
    def seg(s,e,xe,f):
        c=[v for v in s.cuts[e] if xe is None or v<xe]+([xe] if xe is not None else []); tot=arb(0)
        for a,b in zip(c,c[1:]):
            for z,w in GL:
                x=(a+b)/2+z*(b-a)/2; th,u=s.theta(e,x); tot=tot+f(th,u)*w*(b-a)/2
        return tot
    def W(s,x):
        if not hasattr(s,'cum') or x is None:
            s.cum=[acb(-arb(2.500806276619802))]
            for e in range(len(s.p)): s.cum.append(s.cum[-1]+acb(s.seg(e,None,lambda t,u:t.cos()),s.seg(e,None,lambda t,u:t.sin())))
            if x is None: return s.cum[-1]
        e=s.loc(x); return s.cum[e]+acb(s.seg(e,x,lambda t,u:t.cos()),s.seg(e,x,lambda t,u:t.sin()))
    def loc(s,x): return max(j for j in range(len(s.p)) if s.k[j]<x)
    def kpp(s,x):
        e=s.loc(x); h=s.k[e+1]-s.k[e]; t=(x-s.k[e])*2/h-1; v=s.p[e].derivative().derivative()(t)*4/h**2; u=x/s.el
        q=5*u-3
        if 0<q<1:
            p=psi
            D=[60060*5**j for j in range(4)]; der=[psi]
            for j in range(3): der.append(der[-1].derivative())
            v+=s.a1/s.el**3*D[2]*der[2](q)+s.a2/s.el**4*D[3]*der[3](q)
        return v
for sl in map(int,[a for a in sys.argv[1:] if a!='--fit']):
    B=SlabBase(sl,poldir=S+'t1/polished_v2')
    if '--fit' in sys.argv: B.mesh.xtip=np.load('xtip_fit.npy'); B._mesh_tms(); B._scalars()
    tc=arb('0.3'); dl=arb(2)**-20; C0=Cur(B,tc); CC=[(Cur(B,tc+j*dl),w) for j,w in ((-2,1),(-1,-8),(1,8),(2,-1))]
    sc=json.load(open(S+'p2/t6c/residuals.json'))['per_slab'][sl-2]; assert sc['slab']==sl; se=str(sc['se_direct'][0]['sharp'] if isinstance(sc['se_direct'],list) else sc['se_direct'])
    print('slab',sl,'a1 %.4e a2 %.4e closing err %.1e | cert sup'%(float(C0.a1.mid()),float(C0.a2.mid()),float(abs(C0.F).mid())),se[:150])
    J=np.load(S+f'p2/t6c/jets/jets_{sl:03d}.npz'); X=J['x'].reshape(-1,2); R=J['r'].reshape(-1,2); V=J['V'].reshape(-1,2)
    for x in [arb(v) for v in (0.11,1.3,4.7,9.1,14.3,22.2,31.7,60.4)]+[C0.el*arb(f) for f in ('0.2','0.45','0.63','0.7','0.77','0.9')]:
        Wt=sum((c.W(x)*w for c,w in CC),acb(0))/(12*dl)*2/B.dt; e=C0.loc(x); th,_=C0.theta(e,x); T=(I*th).exp(); W0=C0.W(x)
        p=(T.conjugate()*W0).imag; Vt=(T.conjugate()*Wt).imag; r=Vt-(-C0.kpp(x)+C0.c*p-C0.b*T.imag); fx=float(x.mid()); m=[i for i in range(len(X)) if X[i][0]<=fx<=X[i][1]]; lo=min(R[i][0] for i in m); hi=max(R[i][1] for i in m); vl=min(V[i][0] for i in m); vh=max(V[i][1] for i in m); rf=float(r.mid())
        print('  x %.2f r own %.3e (rad %.0e) hull [%.3e,%.3e] %s; V in hull %s'%(fx,rf,float(r.rad()),lo,hi,'IN' if lo<=rf<=hi else 'OUT',vl<=float(Vt.mid())<=vh),flush=True)
