"""Rational multipliers of the certificate SpecCert (LOG.md). Float solution of the normal equations from the arb Gram, rounded to 14 decimals.
No claim depends on this script: cert7.py certifies the inequalities for the rounded numbers. usage: python3 -I solve7.py"""
import sys,os,json
HERE=os.path.dirname(os.path.dirname(os.path.abspath(__file__))); I=os.path.join(os.path.dirname(HERE),'INDEP_CHECK','scripts'); sys.dont_write_bytecode=True; sys.path.insert(0,I)
import f3 as F3M; from f3 import *
from fractions import Fraction as F_
ctx.prec=200
F3M.gram(); G=F3M.G; DIG=14
rd=lambda z:str(round(F_(arb(z).mid().str(40,radius=False)) *10**DIG))        # integer over 10^14
def mat(I,J): return arb_mat([[G[i,j] for j in J] for i in I])
def rows(X): return [[rd(X[i,j]) for j in range(X.ncols())] for i in range(X.nrows())]
f12=['f1','f2']; f123=['f1','f2','f3']; r12=['r1','r2']; M=mat(f12,f12)
out=dict(den=10**DIG)
out['c']=rows((mat(f123,f123).inv()*mat(f123,['g0'])).transpose())[0]
out['cg']=rows((mat(f12,f12).inv()*mat(f12,r12)).transpose())
def mult(a,cons,Q_):
    """multipliers P (2x2), D (2 x cons): T_i = a_i + sum P_ij r_j + sum D_ij f_j"""
    nm=r12+a; S=sub(nm,cons); RR=arb_mat([[S[i,j] for j in (0,1)] for i in (0,1)]); RS=arb_mat([[S[i,j] for j in (2,3)] for i in (0,1)])
    Pt=-(RR.inv()*(RS+M*(2*Q_))); P=Pt.transpose()
    D=-((mat(a,cons)+P*mat(r12,cons))*mat(cons,cons).inv()); return dict(P=rows(P),D=rows(D))
out['q2']=mult(['s1','s2'],f12,Q(C2.MODE2)*(1-arb(1)/20000))
out['qf']=[]
for sg in (1,-1):
    for ca in ('c13lo','c13hi'):
        for cb in ('c23lo','c23hi'):
            x,y=Q(getattr(C,ca)),Q(getattr(C,cb)); D1={'gA':-sg,'g0':sg*x}; D2={'gB':sg,'g0':sg*y}
            for nm in NM: G['a1',nm]=G[nm,'a1']=sum((c*G[k_,nm] for k_,c in D1.items()),arb(0)); G['a2',nm]=G[nm,'a2']=sum((c*G[k_,nm] for k_,c in D2.items()),arb(0))
            G['a1','a1']=sum((c*G[k_,'a1'] for k_,c in D1.items()),arb(0)); G['a1','a2']=G['a2','a1']=sum((c*G[k_,'a2'] for k_,c in D1.items()),arb(0)); G['a2','a2']=sum((c*G[k_,'a2'] for k_,c in D2.items()),arb(0))
            out['qf'].append(dict(sg=sg,ca=ca,cb=cb,**mult(['a1','a2'],f123,Q(C.Qfull)*Q(Fr(99,100)))))
json.dump(out,open(HERE+'/out/coef.json','w'),indent=1); print(json.dumps(out)[:1500])
