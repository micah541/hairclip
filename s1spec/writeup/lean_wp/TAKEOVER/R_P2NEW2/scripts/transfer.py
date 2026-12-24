# [float] own evaluation at the end of slab 180: (1) far family h^(5) in L2 and slope, h''; (2) (H3) j=3; formulas T3 re-derived symbolically here
from lib import *
import sympy as sp
T,k0,k1,k2,k3=sp.symbols('t k0:4'); q=sp.sqrt(1+T*T)
Dx=lambda e:q*(sp.diff(e,T)*q**2*k0+sp.diff(e,k0)*k1+sp.diff(e,k1)*k2+sp.diff(e,k2)*k3)
J=[T]; 
for _ in range(4): J.append(Dx(J[-1]))
h5=q**6*(k3+15*k0*k2*T+10*k1**2*T+19*k0**2*k1*q**2+86*k0**2*k1*T**2+60*k0**4*T**3+45*k0**4*T*q**2)
print('T3: h5 formula - derivation =',sp.simplify(J[4]-h5),'; h4:',sp.simplify(J[3]-q**5*(k2+10*k0*k1*T+12*k0**3*T**2+3*k0**3*q**2)))
F=[sp.lambdify((T,k0,k1,k2,k3),e,'numpy') for e in J]
f,l,s=slab(180,8); n=[1.1e-12,4.14e-11,1.49e-9,4.96e-8,1.5e-6]
sig=lambda x:1+x*x/64
def far(xc,Lc,X):
  br=np.linspace(xc-2.2*Lc,xc+2.2*Lc,121); br=br[br<1.9*l]; x,w=quad(br); th=lambda x:np.where(x<l,f(np.minimum(x,l),0)*0,0)
  k=kref(f,l,x); psi=cum(k[0][:,None],br)[:,0]; i=np.argmin(abs(x-xc)); psi-=np.interp(xc,x,psi); xi=cum(np.cos(psi)[:,None],br)[:,0]; xi=(xi-np.interp(xc,x,xi))/Lc; m=abs(xi)<=X
  h=[g(np.tan(psi),*[k[j]*Lc**(j+1) for j in range(4)])*np.ones_like(x) for g in F]; dxi=w*np.cos(psi)/Lc
  lo=x[m].min(); hi=min(x[m].max(),l); om=min((lw(v)[0]*sig(v)**4 for v in np.array([[lo],[hi]])),key=lambda a:a[0])[0]
  pert=(1/np.cos(psi[m]).min())**6*Lc**4*Lc**-.5*2**.5*n[4]/np.sqrt(om)
  return np.sqrt((dxi*h[4]**2)[m].sum()),pert,[abs(h[j][m]).max() for j in (0,1,3)],lo
R=[(xc,)+far(xc,113.,2.) for xc in np.r_[492.,520,560,620,700,900,1500,4000,2e4,1e5,l-300,l-50,l]]
for r in R[:4]+R[-3:]: print('far centre x=%.6g: |h5|_L2 base %.4g + transfer %.3g (limit .15); sup slope, h2, h4 %s; x_min %.1f'%(r[0],r[1],r[2],np.round(r[3],5),r[4]))
r=max(R,key=lambda r:r[1]+r[2]); print('worst',r[0],r[1]+r[2])
# (H3) j=3
al=-1.13e-4; e=1.0246; ysh=2.2496
for yw in (50.,150.,253.125):
  br=np.linspace(yw,1.5*yw,41); y,w=quad(br); x=y+ysh; k=[f(x,m) for m in range(4)]; sgn=np.sign(k[0][0])*np.sign(al); U=1.3056*al*y**e
  psi=cum((sgn*k[0])[:,None],br)[:,0]; psi+=np.average(np.arctan(U)-psi,weights=w); t=np.tan(psi); g=[F[j](t,sgn*k[0],sgn*k[1],sgn*k[2],sgn*k[3]) for j in range(4)]
  D3=y*g[1]+3*y*y*g[2]+y**3*g[3]-e**3*U; Eb=np.sum(w*28/y**2*D3**2); W=lw(x)[0]
  parts=[3*np.sqrt(28*(y**2*(1/W/sig(x)**2)).max())*n[2],np.sqrt(28*(y**4/(W*sig(x)**3)).max())*n[3]*(1+t.max()**2)**2.5,np.sqrt(28*(1/W/sig(x)).max())*n[1]]
  print('H3 j=3 window %g: base %.3g, transfer sqrtE parts (u2,u3,u1) %s -> total %.3g (limit 1e-5)'%(yw,Eb,['%.2g'%p for p in parts],(np.sqrt(Eb)+sum(parts))**2))
