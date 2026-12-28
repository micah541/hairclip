"""TimeM.dO (P2W2/TimeM.lean) at sample points of all 179 slabs, own evaluator, y in [16, 1.9 l] incl. y=16 exactly.  Also gapless zone check y=40, l, 1.02 l."""
import sys; sys.path.insert(0,__file__.rsplit('/',1)[0])
from lb import *
import random; random.seed(9); wst=[-9e9,None]; bad=[]; cm=9.
for i in range(2,181):
    for s in ((982986695892350/2**50,1.) if i==2 else (0.,random.random(),1.)):
        B=Base(i,arb(s),128); l=B.l; c=B.c; cm=min(cm,float(c)); L=float(l)
        for y in [arb(16)]+[16*arb((1.9*L/16)**random.random()) for _ in range(25)]+[l*Q(19,10),l,l*Q(51,50),arb(40)]:
            k=B.rf(2,y); g=sg(y); ph=-Q(5,2)/y; lh=Q(7,2)*(k*k-c)*g*g+Q(1,2)*c*y*(ph*g+4*(y/32))*g*y**0; r=-Q(9,50)*g*g+Q(9,20)
            v=float((lh-r)/(g*g)); 
            if v>wst[0]: wst=[v,(i,s,float(y))]
            if not lh<=r: bad.append((i,s,float(y)))
print(dict(slabs=179,worst=wst,bad=bad[:5],c_min=cm))
