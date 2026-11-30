"""fork A pre-check: node forc/2/F2 in exact rationals (Lean's formula): (p^2 r0F qI + qF2)^2 <= F2_2,
qF2^2 >= Feps2_2 literal, qI^2 >= I_int literal (as level 0/1)."""
from fractions import Fraction as F
cU=F(816,625); p=F(5123,5000); al=F(3,20000); ab=F('2.140390000000001e-7'); bb=F('2.354880000000001e-9'); DL=F('3.2224577463e-6')
r0F=cU*(bb+DL*al)+cU*p*al*(ab+ab/14)
qI=F('159.2486838184386'); Iint=F('2.5360143297905e4'); assert qI*qI>=Iint
Fe2=F('3.0854921048677e-16'); F22=F('4.1572066869e-13')
# |p-1|^2 <= p^2
assert (p-1)**2 <= p*p
import math
q=F(math.sqrt(float(Fe2))).limit_denominator(10**25)
qF2=F(int(math.ceil(float(q)*1e19)),10**19)
while qF2*qF2<Fe2: qF2+=F(1,10**19)
print('qF2',float(qF2), 'qF2^2>=Fe2', qF2*qF2>=Fe2)
lhs=(p*p*r0F*qI+qF2)**2
print('lhs',float(lhs),'F2_2',float(F22),'ok',lhs<=F22,'rel room',float(1-lhs/F22))
print('qF2 decimal', format(float(qF2),'.10e'))
