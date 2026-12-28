"""C4(2): (a) Lemma 6.3 form recomputed with own code (matrix of the quadratic form, exact Fractions) with the needs of CERTS v3.2 and with own smaller sups;
(b) the constants Kf, Ks of the CURRENT Lean text P2/Arith4.lean (structure C4), minimised over r3,r4,r5,eta (float), with the best possible field values."""
from fractions import Fraction as Q
import math,itertools,sys
def a(K,KK,qR,dk,s=('0.94','1.5','2.2'),o=('2.9','7.3'),r=(12,17,37),dd=Q(3,4)):
    K=[Q(x) for x in K];KK=[Q(x) for x in KK];s3,s4,s5=map(Q,s);o1,o2=map(Q,o);r5,r4,r3=map(Q,r);qR,dk=Q(qR),Q(dk)
    # vectors (coef D, coef M)
    m5=(1/r5,(r5+s3+s4+s5)*(r5+s4+s5)*(r5+s5)); m4=(m5[0]/r4,m5[1]/r4+(r4+s3+s4)*(r4+s4)); m3=(m4[0]/r3,m4[1]/r3+r3+s3); e=(1+2*o1*m5[0]+o2*m4[0],2*o1*m5[1]+o2*m4[1])
    c2=3*KK[2]+4*K[1]**2+2*K[0]*K[2]+4*qR*dk+KK[3]; c3=3*KK[1]+2*K[0]*K[1]
    p=tuple(KK[0]*m4[i]+c3*m3[i]+(c2 if i else 0) for i in(0,1)); one=(Q(0),Q(1)); d=(Q(1),Q(0))
    T=[[Q(0)]*2 for _ in(0,1)]
    for c,x,y in((o2,m5,m5),(o2,m4,d),(1,e,p),(Q(45,100),m4,m4),(12*K[1]*K[2],m4,m3),(8*(K[2]**2+K[1]*K[3])+6*K[2]*K[3]+2*K[1]*K[4],m4,one)):
        for i in(0,1):
            for j in(0,1): T[i][j]+=c*x[i]*y[j]
    C=T[1][1]+(T[0][1]+T[1][0])**2/(4*(dd-T[0][0])); return float(T[0][0]),float(C),float(3*C+Q(3,2)*e[1]**2+150000)
N=((  '5.61','10.4','31.6','392','2770'),('31.5','71.3','262','4340'))
print('(a) needs, qR 3.55:',a(*N,'3.55','62')); print('    qR 3.5   :',a(*N,'3.5','62')); print('    own sups  :',a(('5.602','10.311','31.564','387.8','2754'),('31.39','71.15','260.6','4288'),'3.4446','61.58'))
def lean(g1,g2,g3,g4,a2,qJ,kk2,n=.45,p1=2.9,p2=7.3,s3=.94,s4=1.5,s5=2.2):
    best=None
    def F(v):
        r3,r4,r5,h1,h2,h3=[math.exp(x) for x in v]
        e5=1/r5;f5=(r5+s3+s4+s5)*(r5+s4+s5)*(r5+s5);e4=e5/r4;f4=f5/r4+(r4+s3+s4)*(r4+s4);e3=e4/r3;f3=f4/r3+r3+s3
        uD=1+2*p1*e5+p2*e4;uF=2*p1*f5+p2*f4;hD=g4*e4+g3*e3;hF=g4*f4+g3*f3+g2+kk2*qJ+g1
        DD=p2*e5**2+p2*e4+uD*hD+3*a2*e4*e3+n*e4**2
        DF=2*p2*e5*f5+p2*f4+uD*hF+uF*hD+2*a2*(e5+p1*e4)+3*a2*(e4*f3+f4*e3)+2*n*e4*f4
        FF=p2*f5**2+uF*hF+2*a2*(f5+p1*f4)+3*a2*f4*f3+n*f4**2
        if DD+h1+h2>1: return 1e99+DD*1e99,0,DD
        return DF**2/(4*h1)+FF+h3*uF**2, uD**2/(4*h2)+1/(4*h3),DD
    v=[math.log(x) for x in(37,17,14,.3,.05,.1)]
    obj=lambda v:(lambda r:math.log(r[0])+ (1e3 if r[1]>LK else 0))(F(v))
    LK=float(1e9); st=.4; b=obj(v)
    while st>1e-4:
        im=False
        for i in range(6):
            for s in(st,-st):
                w=list(v);w[i]+=s;c=obj(w)
                if c<b:b,v,im=c,w,True
        if not im: st/=2
    return F(v),[round(math.exp(x),4) for x in v]
print('(b) Lean C4, pointwise products (own sups below):'); 
if len(sys.argv)>1: g=[float(x) for x in sys.argv[1:]]; print(lean(*g))
