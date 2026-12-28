"""tool test: a false upper bound, a false lower bound and an undecidable row must be reported as FAIL, FAIL, UNDECIDED without an exception; writes nothing"""
import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import chk; from chk import *
o=[]; chk.Rep.save=lambda self:None
R=Rep('negtest'); f=lambda x:x*x
a=sup1(f,[(0,1)],Fr(1,2)); R.row('neg.upper false',a[0],a[1],Fr(1,2)); o.append(R.rows[-1]['status'])
a=sup1(lambda x:-f(x),[(1,2)],-Fr(3,2)); R.row('neg.lower false',None if a[1] is None else -a[1],-a[0],Fr(3,2),sense='>='); o.append(R.rows[-1]['status'])
a=sup1(f,[(0,1)],Fr(2)); R.row('neg.upper true',a[0],a[1],Fr(2)); o.append(R.rows[-1]['status'])
R.row('neg.wide',arb(0),arb(2),arb(1)); o.append(R.rows[-1]['status']); print(o)
assert o==['FAIL','FAIL','PASS','UNDECIDED']; print('negtest ok')
