from fractions import Fraction as F
import math
from decimal import Decimal, getcontext
getcontext().prec=60
L=F
B0,B1,B2=L('4.87165e-6'),L('2.62614e-4'),L('0.02582'); w=L('0.715876'); ell=L('0.4054')
S0=math.sqrt(B0/(w*ell)+2*math.sqrt(B0*B1)/w); S1=math.sqrt(B1/(w*ell)+2*math.sqrt(B1*B2)/w)
print('S0',S0,'S1',S1)
cU=F(816,625); a1=F(3,20000)
for y,lit in ((225,'0.050344'),(253,'0.0567726')):
    qmax=F(lit)/(cU*a1*y)  # need y^(123/5000) <= q <= qmax
    true=Decimal(y)**(Decimal(123)/Decimal(5000))
    print(y,'true',true,'qmax',Decimal(qmax.numerator)/Decimal(qmax.denominator))
