"""certified (arb, S1FINE profile): AlphaNum.tame, k(x) u0(beta,x) < 1 for x in [0,60], |beta|<=1e-3 (the row missing in REDUX2)"""
import sys; sys.dont_write_bytecode=True; sys.path[:0]=['../S1FINE/scripts','../REDUX2/scripts']
import pform; from pform import *
A=Fr(1,1000); c=grid(0,xChi0,1/16)+grid(xChi0,xChi1,1/16)+grid(xChi1,60,1/16)
print('cells',len(c),c[0][0],c[-1][1]); print(supP(lambda x,al:sabs(k(x))*sabs(al*psi3(x)+al*al*h2(x)),c,[(-A,A)],Fr(2,1000)))
