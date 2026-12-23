"""falsified cell literals: U and r1 set just below the float maxima. cwd = scripts copy"""
import sys,os; sys.path.insert(0,os.getcwd())
sys.argv=['cells.py']; exec(open('cells.py').read().split("if __name__=='__main__'")[0])
T=E[NS+'Cells.A15.table']; c=T.steps[0].cell
for u in ('0.03','0.0299','0.0285'): a=prove(c.aup,c.lo,c.hi,A(Fr(u)),T.F0,maxn=150); print('A15 cell0 U=',u,'true max(float) 0.02992703 ->',a['ok'],flush=True)
c=E[NS+'HJWN.cellUQ']
for r in ('0.01338','0.0133','0.012'): a=prove(c.aup,c.hi,c.hi,A(0),-A(Fr(r))*A(c.hi),mode='hpart',cap=256,maxn=150); print('HJW U r1=',r,'->',a['ok'],flush=True)
