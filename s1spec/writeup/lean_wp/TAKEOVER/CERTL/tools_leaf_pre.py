from fractions import Fraction as F
from mpmath import mp, mpf, log, ceil
mp.dps=60
cU=F(816,625); al=F(3,20000); p=F(5123,5000)
K=12
def mfor(a,b,k=K):
    v=mpf(a)/b
    t=v**(mpf(123)/5000)*mpf(10)**k
    m=int(ceil(t))
    while not (a**123*10**(5000*k) <= m**5000*b**123): m+=1
    return m
ys={'U1_84':(84,1,'1.83450102e-2')}
import re
cells=[('c56_60',60,'1.9688756e-2'),('c60_64',64,'2.10347089e-2'),('c64_70',70,'2.30574862e-2'),('c70_76',76,'2.50845383e-2'),('c76_84',84,'2.77933606e-2'),('c84_92',92,'3.05085462e-2'),('c92_100',100,'3.32295535e-2'),('c100_110',110,'3.66383115e-2'),('c110_120',120,'4.00547117e-2'),('c120_130',130,'4.34781307e-2'),('c130_140',140,'4.69080404e-2'),('c140_150',150,'5.03439873e-2'),('c150_159',159,'5.3441175e-2'),('c159_16867o100',F(16867,100),'5.67737369e-2')]
out=[]
def lit(s): return F(s)
def chk(name,y,l):
    y=F(y)*F(3,2) if name!='U1_84' else F(y)
    a,b=y.numerator,y.denominator
    m=mfor(a,b)
    val=cU*al*y*F(m,10**K)
    ok= val<=F(str(l)) if False else val<=F(l)
    print(name,a,b,m,ok,float(F(l)/val-1))
    return (name,a,b,m)
res=[chk('U1_84',84,'1.83450102e-2')]
for n,y,l in cells: res.append(chk(n,y,l))
a,b=759,2; m=mfor(a,b); y=F(a,b); val=p*cU*al*y*F(m,10**K); print('pU',m,val<=F('8.81284521e-2'),float(F('8.81284521e-2')/val-1)); res.append(('pU1_3795',a,b,m))
# deltaU
m56=mfor(56,1); 
for j,l in enumerate(['5.67488e-13','5.95752e-13','6.25423e-13']):
    v=(p**j*F('1.46343e-8')*56*F(m56,10**K))**2*F('0.6931472')
    print('dU',j,v<=F(l),float(F(l)/v-1))
print(m56)
import json; json.dump(res+[('m56',56,1,m56)],open('ms.json','w'))
