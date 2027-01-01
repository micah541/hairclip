"""Negative controls (and reruns) of the S1FINE programs whose rows have the shape of the new premises (AlinDet, alinAB.., sorted c3s, HdTab, Nl0Num, ramp_chi, ramp_jet).
usage: neg_s1f.py GROUP [FACTOR]; without FACTOR the unchanged program is rerun; with it every literal is multiplied by FACTOR (output *_neg.json) and the rows must not pass.
The programs are imported, not changed: only the object that supplies the literals is wrapped."""
import sys,os; D=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,os.path.join(D,'..','..','S1FINE','scripts'))
from fractions import Fraction as Fr
grp=sys.argv[1]; F=Fr(sys.argv[2]) if len(sys.argv)>2 else None; sys.argv=sys.argv[:1]
class Low:
    def __init__(s,o): s.__dict__['o']=o
    def __getattr__(s,k):
        v=getattr(s.o,k); return v*F if isinstance(v,(Fr,int)) else v*Q(F)
class RepN:
    def __new__(c,n): return R0(n+'_neg_%s'%str(F).replace('/','o') if F else n)
if grp in ('alin','alin2','c3s'):
    import e02 as M; g=getattr(M,grp); nm='e02_'+grp
    if F: M.C=Low(M.C); f0=M.C_fr; M.C_fr=lambda n:f0(n)*F
elif grp=='envl':
    import eit2 as M; nm='eit2_envl'; g=lambda:M.envl(M.Cum(lambda x:1/M.wW(x),Fr(65,4),57))
    if F: M.C=Low(M.C)
elif grp=='ramp':
    import chart as M; nm='chart_ramp'; g=M.ramp; c0=M.C; S_=set(['chiR%d'%i for i in range(4)]+['XR%d'%i for i in range(4)]+['b22R','b32R','b33R','db22R','eR','epsR','rhoR'])
    if F: M.C=lambda n:c0(n)*Q(F) if n in S_ else c0(n)
else:
    import nl0 as M; nm='nl0_'+grp; g=getattr(M,grp); M.selftest()
    if F: M.C_=Low(M.C_)
Q=M.Q; R0=M.Rep; M.Rep=RepN; M.R=RepN(nm); g(); print('done',grp,F,flush=True)
