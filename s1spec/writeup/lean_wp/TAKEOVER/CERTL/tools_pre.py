from fractions import Fraction as F
from mpmath import mp, mpf, quad, exp, log
import math
mp.dps=50
c=F(137,4); c2=c*c; v0=1+c2
assert v0==F(18785,16)
x0=F(121,4); x1=F(153,4)
n=18; N=16
def binom(a,k):
    r=F(1)
    for i in range(k): r*= (a-i)/F(i+1)
    return r
Sc=[binom(F(-1,3),k) for k in range(N)]
# poly arithmetic in y: lists
def pmul(a,b):
    r=[F(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,z in enumerate(b): r[i+j]+=x*z
    return r
S3=pmul(pmul(Sc,Sc),Sc)
P=pmul([F(1),F(1)],S3)   # (1+y)S^3
assert all(P[k]==(1 if k==0 else 0) for k in range(N)), [P[k] for k in range(N)]
d=P[N:]   # coefficients from y^N
Dtot=sum(abs(dk)*F(1,4)**(N+i) for i,dk in enumerate(d))
print('Dtot',float(Dtot), 'len', len(d))
e=F(8,3)*Dtot*F(101,100)
# round e up to simple rational
import math
eden=10**14
e=F(math.ceil(e*eden),eden)
print('e',float(e))
# q
qv= mpf(v0.numerator)/v0.denominator
qq=int((qv**(-mpf(1)/3))*10**14)
q=F(qq,10**14)
assert q**3*v0<=1
print('q',float(q), float(1-q**3*v0))
# poly in u
def yfun(u): 
    x=x0+8*u; return (x*x-c2)/v0
import itertools
# build polynomials in u as lists of Fractions
U=[F(0),F(1)]
X=[x0,F(8)]
def padd(a,b):
    m=max(len(a),len(b)); return [(a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0) for i in range(m)]
def pscale(a,k): return [k*t for t in a]
def ppow(a,k):
    r=[F(1)]
    for _ in range(k): r=pmul(r,a)
    return r
Xsq=pmul(X,X)
Y=pscale(padd(Xsq,[-c2]),1/v0)
def peval(p,y,start=0):
    r=F(0)
    for i,t in enumerate(reversed(p)): r=r*y+t
    return r
def compose(p,Yp):
    r=[F(0)]; pw=[F(1)]
    for t in p:
        r=padd(r,pscale(pw,t)); pw=pmul(pw,Yp)
    return r
alt=[F((-1)**k) for k in range(n)]
PA=pmul(pscale(X,F(4)/v0), compose(alt,Y))
T=list(Sc); T[0]-=e
PPHI=pmul(pscale(X,q/3), compose(T,Y))
S7=[F(0)]*4+[F(35),F(-84),F(70),F(-20)]
oneminus=padd([F(1)],pscale(S7,-1))
LP=padd(pmul(oneminus,PA),pmul(S7,PPHI))   # poly in u
print('deg',len(LP)-1)
R=8*sum(t/(i+1) for i,t in enumerate(LP))
print('R',float(R))
# phi bounds
def cuberoot_floor(Nn,k):  # largest m/10^k with (m/10^k)^3<=Nn
    m=int(mp.floor((mpf(Nn.numerator)/Nn.denominator)**(mpf(1)/3)*10**k))
    while F(m,10**k)**3>Nn: m-=1
    while F(m+1,10**k)**3<=Nn: m+=1
    return F(m,10**k)
Xa=1+F(57)**2; Xb=1+F(153,4)**2
# phi(57)=Xa^(2/3)/4 >= l with l^3<=... : (Xa^(2/3))^3=Xa^2 ; need rational c with c^3<=Xa^2
c57=cuberoot_floor(Xa**2,12)
c38=cuberoot_floor(Xb**2,12)+F(1,10**12)  # upper
assert c38**3>=Xb**2
phi57=c57/4; phi38=c38/4
print('phi57',float(phi57),'phi38',float(phi38))
Delta=R+phi57-phi38
# true
a=lambda x:4*x/(1+x*x); b=lambda x:x/3*(1+x*x)**(-mpf(1)/3)
s=lambda t: 0 if t<=0 else (1 if t>=1 else t**4*(35-84*t+70*t**2-20*t**3))
f=lambda x:(1-s((x-mpf(121)/4)/8))*a(x)+s((x-mpf(121)/4)/8)*b(x)
true=quad(f,[30.25,34.25,38.25])+((1+mpf(57)**2)**(mpf(2)/3)-(1+mpf(153)/4*mpf(153)/4)**(mpf(2)/3))/4
print('true diff',true,'lower',mpf(Delta.numerator)/Delta.denominator, 'gap',true-mpf(Delta.numerator)/Delta.denominator)
W30=1/(mpf(916.0625)**2)
print('W57 bound', W30*exp(-mpf(Delta.numerator)/Delta.denominator), 'lit 1.3403048e-18')
import pickle
pickle.dump(dict(Sc=Sc,d=d,e=e,q=q,LP=LP,R=R,c57=c57,c38=c38,Delta=Delta,Dtot=Dtot,n=n,N=N),open('/tmp/claude-1000/s/232534144914/scratchpad/cl/B.pkl','wb'))
