"""Gamma_0 parsed from the Lean files. [float]"""
import re, numpy as np
from fractions import Fraction
LEAN='/mnt/c/Users/micahw/hairclip/lean/CWFlow/Hairclip/C1/Gamma0Data.lean'
def load():
    s=open(LEAN).read()
    q=lambda n: Fraction(*map(int,re.search(r'def %s : ℚ := (-?\d+) / (\d+)'%n,s).groups()))
    L0=q('L0_q'); X0=q('X0_re_q')
    d=lambda n: Fraction(re.search(r'def %s : ℚ := (-?[\d.]+)'%n,s).group(1))
    b2lo,b2hi=d('b2_lo_q'),d('b2_hi_q')
    body=s[s.index('private def gamma0Modes_0'):]
    T=re.findall(r'\((\d+), (-?\d+), (-?\d+)\)',body)
    assert len(T)==3761
    ns=[int(a) for a,_,_ in T]; assert sorted(ns+[2])==list(range(1,3763))
    b=np.zeros(3763)
    for a,m,e in T: b[int(a)]=float(Fraction(int(m))*Fraction(2)**int(e))
    b[2]=float((b2lo+b2hi)/2)
    return float(L0),float(X0),b
def phi_k(alpha,L0,b,nd=0):
    """phi0(alpha) and curvature derivatives d^j k/ds^j, j<=nd"""
    n=np.arange(1,len(b)); c=2*np.pi/L0; al=np.atleast_1d(alpha)
    ph=np.empty(len(al)); K=np.zeros((nd+1,len(al)))
    for i in range(0,len(al),400):
        a=al[i:i+400]; A=np.outer(a,n); S=np.sin(A); C=np.cos(A)
        ph[i:i+400]=a+S@b[1:]
        for j in range(nd+1):
            co=b[1:]*n.astype(float)**(j+1)*c**(j+1)
            v=[C,-S,-C,S][j%4]@co
            K[j,i:i+400]=v+(c if j==0 else 0)
    return ph,K
if __name__=='__main__':
    L0,X0,b=load(); print('L0',L0,'X0',X0,'half',L0/2)
    print('tail coeffs',[float(abs(b[n])) for n in (10,100,300,600,1000,1500,2000,3000,3762)])
    ph,K=phi_k(np.array([0,np.pi]),L0,b,4); print('phi ends',ph,'k derivs at alpha=0,pi\n',K)
    N=6000; x,w=np.polynomial.legendre.leggauss(10); e=np.linspace(0,np.pi,1201); h=e[1]-e[0]
    a=(e[:-1,None]+h*(x+1)/2).ravel(); W=np.tile(w*h/2,1200)
    ph,K=phi_k(a,L0,b,0); print('closure',W@np.cos(ph),'xfar-x0',L0/2/np.pi*(W@np.sin(ph)))
    k=K[0]; s=a*L0/2/np.pi
    i=np.argsort(-abs(k))[:1]; print('max|k|',k[i],s[i]); 
    sg=np.where(np.diff(np.sign(k)))[0]; print('sign changes s',s[sg])
    for t in np.linspace(0,51.7,40): j=np.argmin(abs(s-t)); print(round(s[j],2),round(k[j],4),end=' | ')
