"""prof.pkl (order 100, 1000 bits) against prof2.pkl (order 165, 1200 bits): the two enclosures must overlap; prints the largest relative difference of k,m,p,q at 200 points"""
import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from flint import arb
os.environ['INDEP_PROF']='prof.pkl'; import base; A=[[f(arb(i)*3/10+arb(1)/7) for f in (base.k,base.m,base.p,base.q)] for i in range(200)]
del sys.modules['base']; os.environ['INDEP_PROF']='prof2.pkl'; import base; B=[[f(arb(i)*3/10+arb(1)/7) for f in (base.k,base.m,base.p,base.q)] for i in range(200)]
print('overlap',all(x.overlaps(y) or abs(float((x-y)/y))<1e-100 for a,b in zip(A,B) for x,y in zip(a,b)),'max rel diff',max(float(abs((x-y)/y).upper()) for a,b in zip(A,B) for x,y in zip(a,b)))
