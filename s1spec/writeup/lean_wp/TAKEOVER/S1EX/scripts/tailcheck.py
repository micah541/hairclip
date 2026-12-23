# checks of the tail lemma: (1) exact residual identity, (2) projected (a,z) equations against the y-system at random points, (3) the claimed ball |z|<=zeta s0/s, |r|<=varrho against a high-order reference
import random,cmath,math,json
from fractions import Fraction as F
import sys; sys.path.insert(0,'.')
from explore import ansatz; import tailgate
N=18; A=ansatz(N)
for n in range(N):
    a,x=A[n],A[n+1]; b=[(F(j,4)-n-F(1,4))*a[j] for j in range(3)]; assert (x[0]+x[1],x[1]+x[2],x[2]-x[0])==tuple(b)
b=[(F(j,4)-N-F(1,4))*A[N][j] for j in range(3)]; assert b[0]-b[1]+b[2]==0; print('recursion exact, u-component of the top residual 0')
la=0.5-1j*math.sqrt(3)/2; w=[1,la,la*la]; pr=lambda y:((y[0]-y[1]+y[2])/3,sum(y[j]*w[j].conjugate() for j in range(3))/3)
c1=2*la*la-la; c2=la.conjugate()**2+2*la.conjugate()**4; print('|c1|,|c2|/sqrt3',abs(c1)/3**.5,abs(c2)/3**.5,'1+lambda',1+la)
bad=0
for _ in range(1000):
    y=[random.uniform(-1,1) for _ in range(3)]; s=random.uniform(28,60); g=random.uniform(-.1,.1)
    rhsy=[y[0]/(4*s)*1+y[0]+y[1], y[1]+y[2]-y[1]/(4*s)+y[1]/(4*s), y[2]-y[0]-g*y[0]-y[2]/(2*s)+y[2]/(4*s)]  # eta' = (C+1)eta - D/(4s) eta + eta/(4s) - g eta0 e3
    a,z=pr(y); da,dz=pr(rhsy)
    ea=-(1/(6*s))*(c1*z).real-g*y[0]/3; ez=(1+la)*z-(1/(4*s))*(c1.conjugate()*a/3+c2*z.conjugate()/3)-la.conjugate()**2/3*g*y[0]
    bad=max(bad,abs(da-ea),abs(dz-ez))
print('projected equations: max error',bad)
A2=ansatz(34)
for s0m in (1,1.2,1.7,2.5):
    s0=3*F(7,4)**4; s=s0*F(s0m); d=[float(sum((A2[n][j] - (A[n][j] if n<=N else 0))/s**n for n in range(35))) for j in range(3)]; z=abs(pr(d)[1]); zb=float(tailgate.data(N)[3])
    print('s/s0',s0m,'reference |z|/bound',z/(2/3*zb*1.02*float(s0/s)))
