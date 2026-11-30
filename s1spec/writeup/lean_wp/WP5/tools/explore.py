from fractions import Fraction as F
import mpmath as mp, sympy as sp
mp.mp.dps=60
def M_(x): return mp.mpf(x.numerator)/x.denominator
def up(x,d=9): return F(int(mp.ceil(x*10**d)),10**d)
def lo(x,d=9): return F(int(mp.floor(x*10**d)),10**d)
S1=F(15,8); r=F(16,17)**3; amin=F(16,17)**2
CC1,CC2,CC3,CC4=F(7,2)*r,F(5,2)*r,F(19),F(27,2)
u=sp.symbols('u')
def atoms(X,M,K2,K3,w):
    wE=X-1-2*w; Z=S1/wE
    lamu=up(mp.sqrt(2*M_(X))); lml=lo(mp.sqrt(2*M_(X)))
    assert lml*M>=K3
    kappa=2*K3
    sku=up(mp.sqrt(M_(kappa)))
    Z2u=10/lo(mp.sqrt(3))/wE**2
    q=12*Z**2+4*Z2u
    s3u=up(mp.sqrt(3*M_(Z)*M_(kappa)))
    s4u=up(mp.sqrt(M_(sku)))
    nu0=M+CC1*K2*(lamu*M)+2*CC2*lamu*M**2+CC3*K2**2*(lamu*M+kappa)+lamu*CC4*K2**4
    return dict(wE=wE,Z=Z,lamu=lamu,kappa=kappa,sku=sku,Z2u=Z2u,q=q,s3u=s3u,s4u=s4u,nu0=nu0)
def fbar(a,K2):
    Z,q,k,sk,s3,s4,n0=[sp.Rational(a[x].numerator,a[x].denominator) for x in ('Z','q','kappa','sku','s3u','s4u','nu0')]
    K2=sp.Rational(K2.numerator,K2.denominator)
    c1=sp.Rational((CC1).numerator,CC1.denominator);c2=sp.Rational(CC2.numerator,CC2.denominator)
    am=sp.Rational(amin.numerator,amin.denominator)
    Yb=2*Z*k+sk*u**2; om=k*sk*(s3+s4*u); nub=n0+c1*K2*Yb+2*c2*om
    return sp.expand(-am*u**8+(8*Z*Yb+q*k)*u**4+(u**4+8*Z*Yb+q*k)*nub)
if __name__=='__main__':
    for name,(X,M,K2,K3,w) in {'cone':(F(3),F(3,25),F(9,50),F(9,50),F(271,1000)),'far':(F(2),F(3,20),F(3,10),F(3,10),F(17,125))}.items():
        a=atoms(X,M,K2,K3,w); f=fbar(a,K2)
        print(name,{k:float(v) for k,v in a.items()})
        P=sp.Poly(f,u); print(P.all_coeffs()[::-1][:9])
        g=sp.lambdify(u,f,'mpmath'); 
        us=mp.findroot(lambda x: mp.diff(g,x),1.5 if name=='cone' else 3)
        print('argmax',us,'2max',2*g(us))
    for name,(X,M,K2,K3,w) in {'cone':(F(3),F(3,25),F(9,50),F(9,50),F(271,1000)),'far':(F(2),F(3,20),F(3,10),F(3,10),F(17,125))}.items():
        a=atoms(X,M,K2,K3,w); f=fbar(a,K2); g=sp.lambdify(u,f,'mpmath')
        best=max(((g(mp.mpf(i)/100),i/100) for i in range(0,3000)))
        print(name,best, 2*best[0])
        us=mp.findroot(lambda x: mp.diff(g,x),best[1]); print(us,2*g(us))
