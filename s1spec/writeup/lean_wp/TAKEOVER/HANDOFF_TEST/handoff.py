"""Evaluate every HandOffWith / HandOffFar / Step4HandOff clause on the stored step-4 curve, tip parameter pi. All numbers [float]."""
import sys, json
from lib import *
import sympy as sp
S=S1(); np.seterr(all='ignore')
# ---- f3 = even ext of chi F - a eta1 - b eta3 (F3Def/Def.lean); F tabulated from the raw S1 adjoint profile boxes (midpoints)
def load_F():
    X,Fv=[],[]
    for l in open('/home/claude/s1spec/step3/outA5.txt'):
        w=l.split()
        if w[0] not in('MB','MC'): continue
        v=np.array(w[1:],float); t=v[:2].mean(); h=v[2:].reshape(-1,2).mean(1); X.append(None); 
        X[-1]=(32-t-S.sig) if w[0]=='MB' else ((8-S.sig)/(2884857583980813/2**48)*(2884857583980813/2**48-t)); Fv.append((h[5] if w[0]=='MB' else h[9]))
    X=np.array(X); Fv=np.array(Fv); i=np.argsort(X); return X[i],Fv[i]
FX,FV=load_F()
from scipy.interpolate import CubicSpline, make_smoothing_spline
def f3w(x):  # the stored ws0 is F itself (e^phi w*): checked by rho-orthogonality to p and Re nu (run_f3.py)
    return np.interp(x,FX,FV)
def gl(br,n=20):
    g,w=np.polynomial.legendre.leggauss(n); X=[];Wt=[]
    for a,b in zip(br,br[1:]): X.append((a+b)/2+(b-a)/2*g); Wt.append((b-a)/2*w)
    return np.concatenate(X),np.concatenate(Wt)
xchi0,xchi1=29-S.sig,32-S.sig
BRK=np.unique(np.concatenate([BR,np.arange(0,60.1,1.),[10.25,16.25,57,60,xchi0,xchi1,30.25,38.25]]))
Xq,Wq=gl(BRK[BRK<=60]); inr=Xq<xchi1                         # rho integrals on [0,32-sigma_tip]; xchi1 is a node
sq=S.st(Xq); rhoq=rho(Xq); Wx=W(Xq); chq=chi(S,Xq)
f1=chq*sq['p']; f2=chq*(1j*sq['T']).real; f3=chq*f3w(Xq); f3[~inr]=0   # <1,nu>=Re nu
ip=lambda f,g: np.sum((Wq*rhoq*f*g)[inr])
def chart_u(B,xc,L,x,alt=1):
    """solve c(theta(x)) = Gamma(x)+u nu(x), c=(B-xc)/L; returns signed arclength l(x), u,u',u'',u''' """
    s=S.st(x); nu=1j*s['T']*alt; l=x.copy(); u=np.zeros_like(x)
    for _ in range(12):
        G,T,k=B.full(l); c=(G-xc)/L; r=c-s['G']-u*nu            # r = T dl/L*(-) + nu du
        # solve  T/L*dl - nu*du = -r
        a11,a12,a21,a22=(T/L).real,(-nu).real,(T/L).imag,(-nu).imag; det=a11*a22-a12*a21
        dl=(-r.real*a22+r.imag*a12)/det; du=(-a11*r.imag+a21*r.real)/det; l=l+dl; u=u+du
        if np.max(np.abs(dl))<1e-13*np.max(1+np.abs(l)): break
    G,T,k=B.full(l); r=(G-xc)/L-s['G']-u*nu; K=[L*k[0],L**2*k[1],L**3*k[2]]
    kk,m,p=s['k'],s['m'],s['p']; t=np.tan(np.angle(T/s['T'])); a=1-kk*u; u1=a*t; g=a*np.sqrt(1+t*t); d1=K[0]*g-kk; t1=(1+t*t)*d1
    a1=-(m*u+kk*u1); u2=a1*t+a*t1; a2=-(p/4*u+2*m*u1+kk*u2); g1=a1*np.sqrt(1+t*t)+a*t*t1/np.sqrt(1+t*t)
    d2=K[1]*g*g+K[0]*g1-m; t2=2*t*t1*d1+(1+t*t)*d2; u3=a2*t+2*a1*t1+a*t2
    return l,u,u1,u2,u3,np.max(np.abs(r))
def wjets(U,al,x):
    p=[psi3(x,d) for d in range(4)]; h=[h2(x,d) for d in range(4)]
    return [U[d]-al*p[d]-al*al*h[d] for d in range(4)]
def solve_frame(B,sgn=1):
    xc,L,al=0.,1.,0.
    def F(v):
        l,u,*_=chart_u(B,v[0],v[1],Xq); w=u-v[2]*psi3(Xq)-v[2]**2*h2(Xq); wt=chq*w; return np.array([ip(wt,f1),ip(wt,f2),ip(wt,f3)])
    v=np.array([0.,1.,0.])
    for _ in range(8):
        f=F(v); J=np.array([(F(v+1e-6*np.eye(3)[i])-F(v-1e-6*np.eye(3)[i]))/2e-6 for i in range(3)]).T; d=np.linalg.solve(J,-f); v=v+d
        if np.max(abs(d))<1e-15: break
    return v,F(v)
def energies(w):
    w0,w1,w2,w3=w; c0,c1,c2=chq,chi1(S,Xq),chi2(S,Xq); wt=c0*w0; wt2=c2*w0+2*c1*w1+c0*w2
    E=ip(wt,wt)+1e-5*ip(wt2,wt2); z0,z1,z2=zeta(Xq),zeta1(Xq),zeta2(Xq); v=z0*w1; v2=z2*w1+2*z1*w2+z0*w3; r=(Xq>=10.25)
    V=lambda f: np.sum((Wq*Wx*f*f)[r]); return E,V(v),V(v2),E+.08*(V(v)+3e-5*V(v2))
# ---- ray chart: c(vth y) = rayDir (y + i h)
def chart_h(B,xc,L,y,ray=None):
    ray=S.ray if ray is None else ray; l=y-S.sig+0.
    for _ in range(30):
        G,T,k=B.full(l); z=np.conj(ray)*(G-xc)/L; dl=(y-z.real)*L/(np.conj(ray)*T).real; dl=np.clip(dl,-.2*y,.2*y); l=l+dl
        if np.max(np.abs(dl/y))<1e-14: break
    G,T,k=B.full(l); z=np.conj(ray)*(G-xc)/L; t=np.tan(np.angle(np.conj(ray)*T)); q=np.sqrt(1+t*t); K=[L*k[0],L**2*k[1],L**3*k[2]]
    f0=t; g1=K[0]*q**3; g2=K[1]*q**4+3*K[0]*t*g1*q; g3=K[2]*q**5+4*K[1]*q*q*t*g1+3*(K[1]*q*q*t*g1+K[0]*g1*g1*q+K[0]*t*g2*q+K[0]*t*t*g1*g1/q)
    return l,z.imag,[f0,g1,g2,g3],np.angle(np.conj(ray)*T),z.real
def sD(f,y): return [f[0],y*f[1],y*f[1]+y*y*f[2],y*f[1]+3*y*y*f[2]+y**3*f[3]]
def U1D(al,y): e=1.0246; return [1.3056*al*y**e*e**j for j in range(4)]
def shellE(v_j,y,wt): return np.sum(wt/y*28/y*v_j**2)       # ds = dy/y
def geo(a,b,n=24): br=np.exp(np.linspace(np.log(a),np.log(b),n+1)); return gl(br,16)
# ---- Lemma O graph jets d^j h/dx^j, j=1..5, x=xi/L
_t,_k0,_k1,_k2,_k3=sp.symbols('t k0:4')
def _dx(e): q=sp.sqrt(1+_t**2); return q*(sp.diff(e,_t)*(1+_t**2)*_k0+sp.diff(e,_k0)*_k1+sp.diff(e,_k1)*_k2+sp.diff(e,_k2)*_k3)
_J=[_t]
for _ in range(4): _J.append(_dx(_J[-1]))
JET=[sp.lambdify((_t,_k0,_k1,_k2,_k3),e,'numpy') for e in _J]
def cyl(B,xc,L1,lc,LL,X,scale):
    """cylinder at the curve point of signed arclength lc; literal direction = increasing lift parameter = DEcreasing l.
    physical units: z = scale*(...) ; cylinder radius LL (in units lambda1)*lambda1. returns sup of |h_x|..|h_xxxx|, int h5^2, int h3^2, monotone?, l-range"""
    lam=scale*L1; Lp=LL*lam; G0,T0,_=B.full(np.array([lc])); z0,e=G0[0]*scale,-T0[0]
    x,w=gl(np.linspace(-X,X,49),12); l=lc-x*Lp/scale
    for _ in range(40):
        G,T,k=B.full(l); xi=((G*scale-z0)*np.conj(e)).real/Lp; dxi=((-T*np.conj(e)).real)*scale/Lp; dl=-(x-xi)/dxi; l=l+dl
        if np.max(np.abs(dl))<1e-12*np.max(np.abs(l)+1): break
    G,T,k=B.full(l); cs=(-T*np.conj(e)).real; mono=cs.min()>0; t=np.tan(np.angle(-T*np.conj(e)))
    kk=[Lp*(-1)**(d+0)*k[d]*(Lp/scale)**d/scale*(-1) for d in range(4)]  # curvature and derivatives along the reversed direction
    h=[f(t,*kk)*np.ones_like(t) for f in JET]; eta0=((G*scale-z0)*np.conj(e)).imag/Lp
    return dict(sup=[float(np.max(np.abs(v))) for v in h[:4]],I5=float(np.sum(w*h[4]**2)),I3=float(np.sum(w*h[2]**2)),mono=bool(mono),lr=(float(l.min()),float(l.max())),eta=float(np.max(np.abs(eta0))))
