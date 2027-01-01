"""CfTab (Redux2/CfTable.lean): coef: every literal of `cfLit`, read from the Lean text, against the certified upper ends of the coefficient table
S1FINE/out5/e02_cf.json (same coefficients: |D_ij(0)|/(i!j!) at order <= 2, plus the 1/400 gradient term at order 3); tame: |k|(A|psi3|+A^2|h2|+0.01)<1 with A=1e-3
evaluated as |k|(|alpha psi3+alpha^2 h2|+0.01), alpha an interval.  NEG=1: literals times 0.999."""
import sys,os; D=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,D)
from pform import *
import pform,json,re
R=pform.R=Rep('cftab'+('_neg' if NEG else ''))
src=open(leanx.ROOT+'Redux2/CfTable.lean',encoding='utf-8').read().split('def cfLit',1)[1]
lit={tuple(map(int,m[:4])):Fr(m[4])*(Fr(999,1000) if NEG else 1) for m in re.findall(r'\| (\d), (\d), (\d), (\d) => (\S+)',src)}; assert len(lit)==140
rows=json.load(open(os.path.join(D,'../../S1FINE/out5/e02_cf.json')))['rows']; n=0
def up(s): m=re.match(r'\[(\S+) \+/- (\S+)\]',s); return Fr(m[1])+Fr(m[2]) if m else Fr(s)
bad=0
for r in rows:
    m=re.match(r'NumE0T.cf CF(\d)_(\d)(\d)(\d)/2$',r['field'])
    if m: n+=1; k_=tuple(map(int,m.groups())); bad+=not up(r['own_hi'])<=lit[k_]
R.row('CfTab.coef (140 literals)',None,None,None,status='PASS' if n==140 and bad==0 else 'FAIL',note='%d compared, %d above the literal'%(n,bad))
A=Fr(1,1000); row('CfTab.tame',lambda x,al:sabs(k(x))*(sabs(al*psi3(x)+al*al*h2(x))+Q(Fr(1,100))),grid(0,xChi0,1/16),Fr(99,100) if not NEG else Fr(1,100),[(-A,A)])
