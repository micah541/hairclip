import math
from fractions import Fraction as L
B1,B2=L('2.62614e-4'),L('0.02582'); w=L('0.715876')
p=L(5123,5000); sS=L('0.163')
U225,U253=L('0.050344'),L('0.0567726'); S0=L('0.0108035'); S1=L('0.0904424')
F01=U225+S0; F02=U253+S0; F0s=L('0.0675761'); D11=L('0.142025'); D12=L('0.148612')
W=[(L(145),L(253)/L(3,2),U225,F01,D11),(L(253)/L(3,2),L(253),U253,F02,D12)]
acc=0
for y0,y1,U,F0,D1 in W:
    pw=math.sqrt((1/y0**3-1/y1**3)/3)
    nw=(math.sqrt(B2/w)+math.sqrt(B1/w))/(y0*math.sqrt(y0)) + ((p*p-p)*U+3*(F0+sS)*D1**2)*pw
    print(float(y0),nw, pw, (math.sqrt(B2/w)+math.sqrt(B1/w))/(y0*math.sqrt(y0)))
    acc+=nw*nw
sq=lambda s:1+s*s
nS=float(sq(sS))**2*math.sqrt(math.sqrt(float(sq(F0s))))*50*math.sqrt(50)*math.sqrt(acc)
print('nS',nS)
kS=float(sq(sS))*math.sqrt(float(sq(sS)))*max(50*D11/145,50*D12/(L(253)/L(3,2)))
print('kS',kS, float(50*D11/145), float(50*D12*L(3,2)/253))
print('sS', float((F0s+L('0.09308'))/(1-F0s*L('0.09308'))))
