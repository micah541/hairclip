import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from mybase import *
TA=arb(982986695892350)/arb(2)**50
b=[0]*5
for i,s in((2,TA),(2,1),(3,-1),(3,1),(4,0),(5,0),(10,0),(40,0),(180,1)):
    B=Base(i,s)
    for e in range(B.N):
        K=[B.kd(e,m) for m in range(4)]
        for q in range(16):
            u=(arb(q)+.5)/16; y=B.x[e]+B.h[e]*u; k=[float(p(u).mid()) for p in K]
            for X in ([y,2*B.l-y] if y*10>B.l else [y]):
                S=1+float(X.mid())**2/64; sgn=1 if X is y else 1
                v=[S*S*abs(4*k[1]*k[2]+2*k[0]*k[3]),S*S*abs(2*k[1]**2+4*k[0]*k[2]),S**1.5*4*abs(k[0]*k[1]),S*k[0]**2,S**2.5*2*abs(k[1]*k[2])]
                b=[max(z) for z in zip(b,v)]
print('g1 g2 g3 g4 a2',b)
