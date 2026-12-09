from fractions import Fraction as F
import math
def up(x,d):  # decimal upper witness with d decimals, squared >= x
    q=F(math.ceil(math.sqrt(x)*10**d),10**d)
    while q*q<x: q+=F(1,10**d)
    return q
def dn(x,d):
    q=F(math.floor(math.sqrt(x)*10**d),10**d)
    while q*q>x: q-=F(1,10**d)
    return q
B0,B1,B2=F('4.87165e-6'),F('2.62614e-4'),F('0.02582'); w=F('0.715876'); ell=F('0.40546')
q01=up(B0*B1,11); q12=up(B1*B2,9)
S0sq=B0/(w*ell)+2*q01/w; S1sq=B1/(w*ell)+2*q12/w
print('q01',q01,float(q01),'S0^2',float(S0sq),'<=',float(F('0.0108035')**2),S0sq<=F('0.0108035')**2)
print('q12',q12,float(q12),'S1^2',float(S1sq),'<=',float(F('0.0904424')**2),S1sq<=F('0.0904424')**2)
# rpow
for y,q,dig in ((225,F('1.1425197'),7),(253,F('1.145821'),6)):
    ok = F(y)**123 <= q**5000
    print(y,q,ok)
cU=F(816,625);a1=F(3,20000)
print(float(cU*a1*225*F('1.1425197')),'<=0.050344', cU*a1*225*F('1.1425197')<=F('0.050344'))
print(float(cU*a1*253*F('1.145821')),'<=0.0567726', cU*a1*253*F('1.145821')<=F('0.0567726'))
# nS
sS=F('0.163'); p=F(5123,5000)
qa=up(B2/w,7); qb=up(B1/w,7); r1=dn(F(145),4); r2=dn(F(253)*2/3,4)
print('qa',qa,'qb',qb,'r1',r1,'r2',r2)
U225,U253,S0=F('0.050344'),F('0.0567726'),F('0.0108035')
D11,D12=F('0.142025'),F('0.148612')
y01,y11=F(145),F(506,3); y02,y12=F(506,3),F(253)
pw1=up((1/y01**3-1/y11**3)/3,9); pw2=up((1/y02**3-1/y12**3)/3,9)
n1=(qa+qb)/(y01*r1)+((p*p-p)*U225+3*(U225+S0+sS)*D11**2)*pw1
n2=(qa+qb)/(y02*r2)+((p*p-p)*U253+3*(U253+S0+sS)*D12**2)*pw2
print('pw',pw1,pw2,'n',float(n1),float(n2))
qn=up(n1*n1+n2*n2,7); print('qn',qn)
F0s=F('0.0675761'); sq1=lambda s:1+s*s
r4=up(sq1(F0s),9); r44=up(r4,7)  # sqrt sqrt
print('r4',r4,'r44',r44)
s50=up(F(50),5); print('s50',s50)
nS=sq1(sS)**2*r44*50*s50*qn; print('nS',float(nS), nS<=F('0.0589'))
# kS
ssq=sq1(sS); rs=up(ssq,6); kS=ssq*rs*max(50*D11/145,50*D12/(F(506,3))); print('rs',rs,'kS',float(kS),kS<=F('0.051'))
