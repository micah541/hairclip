import json
from fractions import Fraction as F
c=json.load(open('../../S1EX/out/cert_mu15_8.json')); S=F(3375*4,512); r=F(1,8); b=2**150
i=int((S-8)//(2*r)); t=(S-(2*i+1)*r-8)/r; e=lambda L:float(sum(F(x)*t**k for k,x in enumerate(L))/b-0)
P=c['Pm'][i]; print('sigma=8: k %.6g m %.6g p %.8g'%tuple(e(P[j]) for j in (0,1,2)),'q-8 %.4g'%float(sum(F(x)*t**k for k,x in enumerate(P[3]))/b-8))
