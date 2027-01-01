"""E0NNum.ra2, rb2 in the Lean form (quotient norms, alpha an interval): REDUX/scripts/rdx_quot.py executed unchanged with the S1FINE modules (profile = Lean S1) in place of S1LINK, output REDUX2/out/quot_<TAG>.json.   usage: quot_s1f.py TAG [neg]"""
import sys,os; D=os.path.dirname(os.path.abspath(__file__)); P=os.path.join(D,'..','..','REDUX','scripts','rdx_quot.py'); s=open(P,encoding='utf-8').read()
for a,b in (("'/../../S1LINK/scripts'","'/../../S1FINE/scripts'"),("'/../out/rdx_quot_%s.json'","'/../out/quot_%s.json'")): assert s.count(a)==1,(a,s.count(a)); s=s.replace(a,b)
exec(compile(s,P,'exec'),dict(__name__='__main__',__file__=os.path.abspath(__file__)))
