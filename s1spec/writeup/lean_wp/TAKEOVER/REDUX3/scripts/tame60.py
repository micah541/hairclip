"""R_REDUX2 F-2: AlphaNum.tame (Redux2/AlphaFields.lean): for x in [0, xOR1] = [0,60], |beta| <= 1e-3: k(x) u0d(beta,x) < 1.  Bound of |k| |beta psi3 + beta^2 h2| on the whole set.
argument LITERAL: control."""
import sys,os; D=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,os.path.join(D,'..','..','REDUX2','scripts')); A=sys.argv[1:]; sys.argv=sys.argv[:1]
import pform; from pform import *
l=Fr(A[0]) if A else Fr(1); a=Fr(1,1000); c=grid(0,xChi0,1/16)+grid(xChi0,xChi1,1/16)+grid(xChi1,60,1/16)
assert c[0][0]==0 and c[-1][1]==60 and all(bool(Q(u[1])-Q(v[0])==0) or Q(u[1]).overlaps(Q(v[0])) for u,v in zip(c,c[1:]))
pform.R=Rep('tame60'+('_neg' if A else '')); fn=lambda x,al:sabs(k(x))*sabs(al*psi3(x)+al*al*h2(x)); lo,hi=supP(fn,c,[(-a,a)],min(l,Fr(2,1000)))
pform.R.row('AlphaNum.tame',lo,hi,l,status=None if hi is not None else ('FAIL' if bool(lo>Q(l)) else 'UNDECIDED'),note='x in [0,60], |beta|<=1e-3, %d cells'%len(c)); print('done')
