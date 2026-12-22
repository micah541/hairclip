import sys;sys.path.insert(0,'.')
import numpy as np,math,frame as F
from numpy.polynomial import legendre as Le, chebyshev as Ch
F3=F.f3fun(); C=F.Curve(F.SCR+"M2_snap%s.npz"%sys.argv[1]); (la,de,al),_,_=F.solve_frame(C,F3)
def f(y):
    s=(y+2.25)*la
    for _ in range(50):
        zc,th,kc=C.at(s); yy=((zc-de)/la*np.exp(-1j*F.THI)).real; d=(y-yy)*la/np.cos(th-F.THI); s=s+d
        if abs(d).max()<1e-13*abs(s).max(): break
    return np.tan(C.at(s)[1]-F.THI)
# spectral differentiation in s=ln y of v=f-U on short panels (derivative route independent of curvature formulas)
def shells(a,b,n):
    E=np.zeros(4); P=np.linspace(math.log(a),math.log(b),n+1)
    for l,r in zip(P[:-1],P[1:]):
        t=np.cos(np.pi*(np.arange(16)+.5)/16); y=np.exp((l+r)/2+(r-l)/2*t); v=f(y)-1.3056*al*y**1.0246; c=Ch.chebfit(t,v,11); g,w=Le.leggauss(12); 
        for j in range(4): E[j]+=((r-l)/2*w*28/np.exp((l+r)/2+(r-l)/2*g)*(Ch.chebval(g,Ch.chebder(c,j) if j else c)*(2/(r-l))**j)**2).sum()
    return E
print('lam',la*C.s0,'alpha',al); print('[14,60]',shells(14,60,6)); print('[60,700]',shells(60,700,8)); print('[50,75]',shells(50,75,2)); print('[253.1,379.7]',shells(253.125,379.6875,2))
