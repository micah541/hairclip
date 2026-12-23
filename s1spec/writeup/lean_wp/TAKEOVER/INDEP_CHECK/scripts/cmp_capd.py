"""comparison only: own profile (k,m,p,q) against the step-1 CAPD hulls curve_br2.txt (columns t0 t1 k m p q x y ... as found), sigma=x-sigma_tip"""
import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from bx import *
ctx.prec=200; n=bad=0; T=arb(0); mx=0
L=[l.split() for l in open('/home/claude/s1_tight/curve_br2.txt')]; tip=-sig+8
for r in L[4:]:
    if len(r)<8: continue
    v=[arb(z) for z in r]; tm_=(v[0]+v[1])/2; x=tip-tm_
    if not bool(x>0): continue
    n+=1
    if n%10: continue
    for (f,s),i in zip(((p,1),(q,1),(k,1),(m,1)),(2,4,6,8)):
        w=f(x)*s; ok=bool(w>=v[i]) and bool(w<=v[i+1]); bad+=not ok
        if not ok and bad<5: print('outside',r[:8],w.str(12))
print('checked',n//10,'boxes; outside',bad)
