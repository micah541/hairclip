"""Cell tables for NumEIT.NAB, FNW, FNWd, FN in the form of L/Redux2/AlphaFields.lean:
per cell M1 >= |d/dalpha f(0,x)|, M2 >= |d2/dalpha2 f(0,x)|/2, M3 >= sup_{|beta|<=A} |d3/dalpha3 f(beta,x)|/6 (or M >= sup |d/dalpha f| for the first order form),
then the sums sum M_i^2 int_cell w.  Coefficient j of the alpha-Taylor polynomial at the BALL |beta|<=A is d^j/dbeta^j f/j! for every beta in it.  NEG=1: literals reduced (negative test)."""
import sys,os; D=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,os.path.join(D,'..','..','S1FINE','scripts'))
from eit2 import *
import eit2
import re,json
class _L:
    def __init__(s,f): s.d={m[1]:Fr(m[2]) for m in re.finditer(r'(\w+) := \(?(-?[\d.]+(?:e-?\d+)?)\)?',open(os.path.join(D,'../../../../../../lean/CWFlow/Hairclip/'+f),encoding='utf-8').read())}
    def __getattr__(s,k): return s.d[k]
C=_L('EIS/Const.lean')
NEG=os.environ.get('NEG'); sel=sys.argv[1:]
def cellsup(fn,a,b,n=3):
    """|fn| on the whole cell: Taylor polynomial at the midpoint, remainder on the cell; returns upper arb per component"""
    I=hull(a,b); m0=arb(I.mid()); s=fn(ser(m0,n)); r=fn(ser(I,n+1)); d=I-m0; o=[]
    for u,v in zip(s,r):
        if not isinstance(v,arb_series): v=arb_series([v],n+1); 
        if not isinstance(u,arb_series): u=arb_series([u],n)
        t=arb(0)
        for j in range(n): t=t+u[j]*(pw(d,j) if j else 1)
        t=t+v[n]*pw(d,n); w=v[0]
        x=abs(t) if t.is_finite() else abs(w)
        assert x.is_finite(),(float(a),float(b)); o.append(arb(x.upper()))
    return o
def table(nm,fn,cells,wt,groups,n=3):
    """groups: list of tuples of component indices whose squares are added"""
    S=[arb(0)]*len(groups); tab=[]
    for a,b in cells:
        M=cellsup(fn,a,b,n); W=tint(wt,a,b,8); tab.append([str(z) for z in M])
        S=[s+sum((M[i]*M[i] for i in g),arb(0))*W for s,g in zip(S,groups)]
    return [arb(z.sqrt().upper()) for z in S]
R=Rep('acell'+('_neg' if NEG else '')+('_'+'_'.join(sel) if sel else ''))
def low(l): return Fr(l)*Fr(97,100) if NEG else Fr(l)
def want(x): return not sel or x in sel
IN=lambda h:grid(0,xChi0,h)+grid(xChi0,xChi1,h); FU=lambda h:grid(Fr(41,4),60,h)
A3=Q(Fr(1,4000))
def poly(nm,fn,cells,wt,lits,Nl):
    N=cells if fn is None else table(nm,fn,cells,wt,[(0,),(1,),(2,)]); ok=True
    for i,(v,l) in enumerate(zip(N,Nl)):
        ok&=bool(v<=Q(l)); R.row('AlphaNum.%s.N%d'%(nm,i+1),None,v,l)
    n=[Fr(z) for z in Nl]; l=[low(z) for z in lits]; A=Fr(1,4000)
    # polynomial comparison: N1+N2 a+N3 a^2 <= l0+l1 a+l2 a^2 on [0,A]; sufficient linear test used in Lean: excess of a^2 and a moved down
    d=[u-v for u,v in zip(l,n)]; ok2=d[0]+min(d[1],0)*A+min(d[2],0)*A*A>=0
    R.row('AlphaNum.%s arithmetic'%nm,None,None,None,status='PASS' if ok2 else 'FAIL',note='l0-N1 %.3g l1-N2 %.3g l2-N3 %.3g'%tuple(map(float,d)))
def phiAt(x,N,ball):
    c=list(PhiTP(aTP(x,N,ball),x).c); lm=lam; c[0]=c[0]-lm*(psi3(x)*ball+2*h2(x)*ball*ball); c[1]=c[1]-lm*(psi3(x)+4*h2(x)*ball)
    if N>=2: c[2]=c[2]-2*lm*h2(x)
    return c
def f3(x): a=phiAt(x,2,arb(0)); b=phiAt(x,3,arb(0,A3)); return [a[1],a[2],b[3]]
def poly(nm,fn,cells,wt,Nl,lit,A,n=3):
    """Lean: N1 |a|+N2 a^2+N3 |a|^3 <= l0|a|+l1 a^2+l2|a|^3 on |a|<=A from l0-N1>=0 and l0-N1+min(l1-N2,0)A+min(l2-N3,0)A^2>=0"""
    N=cells if fn is None else table(nm,fn,cells,wt,[(0,),(1,),(2,)] if nm!='NAB' else [(0,3),(1,4),(2,5)],n)
    for i,(v,l) in enumerate(zip(N,Nl)): R.row('AlphaNum.%s.N%d'%(nm,i+1),None,v,low(l) if NEG else Fr(l))
    nl=[Fr(z) for z in Nl]; d=[Fr(u)-v for u,v in zip(lit,nl)]; ok=d[0]>=0 and d[0]+min(d[1],0)*A+min(d[2],0)*A*A>=0
    R.row('AlphaNum.%s arithmetic (exact)'%nm,None,None,None,status='PASS' if ok else 'FAIL',note='l0-N1 %.3g l1-N2 %.3g l2-N3 %.3g'%tuple(map(float,d)))
LIT=json.load(open(os.path.join(D,'alpha_lits.json')))
if want('NAB'):
    A=Q(Fr(1,1000))
    def f(x):
        X=up1(x); o=[]
        for T in (A1TP,B1TP): a=T(aTP(X,2,arb(0)),X).c; b=T(aTP(X,3,arb(0,A)),X).c; o+=[zeta(x)*dser(z) for z in (a[1],a[2],b[3])]
        return o
    poly('NAB',f,FU(Fr(1,256)),wW,LIT['NAB'],(C.NAB,0,0),Fr(1,1000))
if want('FNW'): poly('FNW',f3,FU(Fr(1,32)),wW,LIT['FNW'],(C.FNW0,C.FNW1,C.FNW2),Fr(1,4000))
if want('FNWd'):
    def g(x): X=up1(x); a=phiAt(X,2,arb(0)); b=phiAt(X,3,arb(0,A3)); return [zeta(x)*dser(z) for z in (a[1],a[2],b[3])]
    poly('FNWd',g,FU(Fr(1,32)),wW,LIT['FNWd'],(C.FNWd0,C.FNWd1,C.FNWd2),Fr(1,4000))
def f3m(x):
    a=phiAt(x,3,arb(0)); b=phiAt(x,4,arb(0,A3))      # (d3/6)(beta)=c3(0)+4 beta c4(xi), |xi|<=A
    return [chi(x)*(a[3]+b[4]*(4*arb(0,A3)))]
def f12(x): a=phiAt(x,2,arb(0)); return [chi(x)*a[1],chi(x)*a[2]]
if want('FN'):
    # coarse cells 1/64 carry the order 3 bound; inside, bisect until (M^2-m^2) int w <= TOL, M cell bound, m lower bound of |f1| on the cell
    S=[arb(0)]*3; nc=0; TOL=[Q(Fr(os.environ.get('TOL1','4e-19'))),Q(Fr(os.environ.get('TOL2','2e-17')))]
    for a,b in IN(Fr(1,64)):
        a,b=Q(a),Q(b); M3=cellsup(f3m,a,b,6)[0]; stk=[(a,b)]
        while stk:
            u,v=stk.pop(); M=cellsup(f12,u,v,2); W=tint(rho,u,v,6); md=f12(arb(((u+v)/2).mid()))
            if any(bool(((z*z-y*y)*W)>t) for z,y,t in zip(M,md,TOL)) and float(v-u)>1e-5: m=arb(((u+v)/2).mid()); stk+=[(m,v),(u,m)]; continue
            S=[s+z*z*W for s,z in zip(S,M+[M3])]; nc+=1
    N=[arb(z.sqrt().upper()) for z in S]; print('FN cells',nc,[float(z) for z in N],flush=True)
    poly('FN',None,N,None,LIT['FN'],(C.FN0,C.FN1,C.C3),Fr(1,4000))
