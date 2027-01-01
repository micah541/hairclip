"""Negative control of ChartNum.ramp_chi: chart.ramp with chiR0..3 times FACTOR on the first cell only (a bound that fails on one cell fails on the ramp); full range for XR and ramp_jet with S_ scaled.
usage: neg_ramp.py chi|rest FACTOR"""
import sys,os; D=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,os.path.join(D,'..','..','S1FINE','scripts'))
from fractions import Fraction as Fr
w=sys.argv[1]; F=Fr(sys.argv[2]); sys.argv=sys.argv[:1]
import chart as M; Q=M.Q; c0=M.C; S_=set(['chiR%d'%i for i in range(4)] if w=='chi' else ['XR%d'%i for i in range(4)]+['b22R','b32R','b33R','db22R','eR','epsR','rhoR'])
M.C=lambda n:c0(n)*Q(F) if n in S_ else c0(n)
if w=='chi':
    k0=M.cells; M.cells=lambda *a:k0(*a)[:1]; M.supn=lambda *a,**k:None
M.R=M.Rep('chart_ramp_neg_'+w); M.ramp(); print('done',flush=True)
