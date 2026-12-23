"""M-4 for ChartNum (which uses prof2.pkl): the step-1 solution lies in the prof.pkl box (s1link.py); one more interval Newton step at X=80 from that box, and the result must lie in the prof2.pkl box."""
import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import s1link,pickle; from s1link import *
ctx.prec=1000; R=Rep('proflink'); b=[]
for f in ('prof.pkl','prof2.pkl'):
    d=pickle.load(open(SC_+f,'rb')); b.append([arb(*d['k0']),arb(*d['p0'])]); del d
N,ok,C,c=newton(b[0][0],b[0][1],fmpq(80),arb('0.03'),NT); i=N[0].intersection(b[0][0]),N[1].intersection(b[0][1])
R.row('S1 link: the step-1 solution lies in the prof2.pkl box',None,None,None,status='PASS' if ok and b[1][0].contains(i[0]) and b[1][1].contains(i[1]) else 'UNDECIDED',note='radii %.3g %.3g in %.3g %.3g; |C| %.2g'%(float(i[0].rad()),float(i[1].rad()),float(b[1][0].rad()),float(b[1][1].rad()),C))
