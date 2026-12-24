"""report helpers + Lean-text evaluator on the base objects"""
import json,time,hashlib,os,sys
from base import *
import base
import leanx
from leanx import Rec
from ad import V,TP
OUTD=os.path.join(os.path.dirname(os.path.abspath(__file__)),'..',os.environ.get('INDEP_OUT','out'),'')
_VER=None
def _versions():
    """sha256 of every script and data file at the start of the run (one code version per output file)"""
    global _VER
    if _VER is None:
        d=os.path.dirname(os.path.abspath(__file__)); H=lambda f:hashlib.sha256(open(f,'rb').read()).hexdigest()
        c={x:H(os.path.join(d,x)) for x in sorted(os.listdir(d)) if x in CODE}; _VER=dict(code=c,code_all=hashlib.sha256(json.dumps(c,sort_keys=True).encode()).hexdigest(),
            data={x:H(SCR+x) for x in (os.environ.get('INDEP_PROF','prof_sf1.pkl'),os.environ.get('INDEP_ADJ','adj4.pkl'))})
    return dict(_VER,lean={os.path.relpath(f,leanx.ROOT):hashlib.sha256(open(f,'rb').read()).hexdigest() for f in sorted(leanx.USED)})
CODE=['base.py','leanx.py','ad.py','chk.py','bx.py','f3.py','f3orig.py','adj.py','prof.py','theta.py','nl0.py','e02.py','eit.py','eit2.py','eiw.py','nd1.py','numu.py','shell.py','chart.py','cells.py','cert1.py','s1facts.py','chain.py','litcheck.py','f3cmp.py']
class Rep:
    def __init__(R,name): R.name=name; R.rows=[]; R.t=time.time()
    def row(R,field,lo,hi,lit,status=None,note='',sense='<='):
        lit=Q(lit) if lit is not None else None
        if status is None:
            if sense=='<=': status='PASS' if (hi is not None and bool(hi<=lit)) else ('FAIL' if (lo is not None and bool(lo>lit)) else 'UNDECIDED')
            else: status='PASS' if (lo is not None and bool(lo>=lit)) else ('FAIL' if (hi is not None and bool(hi<lit)) else 'UNDECIDED')
        f=lambda z: None if z is None else (z.str(18) if isinstance(z,arb) else str(z))
        r=dict(field=field,own_lo=f(lo),own_hi=f(hi),lean=f(lit),sense=sense,status=status,note=note,touch=base.TOUCH[0])
        if lit is not None and status=='PASS':
            b=hi if sense=='<=' else lo
            try: r['room_rel']=float((lit-b)/abs(lit))*(1 if sense=='<=' else -1) if not bool(lit==0) else None
            except Exception: pass
        R.rows.append(r); print(status,field,'own',float(lo) if lo is not None else None,float(hi) if hi is not None else None,'lean',float(lit) if lit is not None else None,'room %.2e'%r['room_rel'] if r.get('room_rel') is not None else '',note,round(time.time()-R.t,1),flush=True)
        R.save()
    def save(R):
        c={}
        for r in R.rows: c[r['status']]=c.get(r['status'],0)+1
        json.dump(dict(group=R.name,counts=c,rows=R.rows,seconds=round(time.time()-R.t,1),args=dict(argv=sys.argv,prec=ctx.prec),
            profile=os.environ.get('INDEP_PROF','prof_sf1.pkl'),env={z:v for z,v in os.environ.items() if z.startswith('INDEP_')},versions=_versions()),open(OUTD+R.name+'.json','w'),indent=1)
def sup1(f,cells,C,maxit=500000,n=6,want=None):
    """certified sup of f (series function) over cells, refined until <= C or a certified point value > C. returns lo,hi."""
    lo=None; hi=None; st=[(a,b) for a,b in cells]; it=0
    CC=Q(C) if C is not None else None
    while st:
        a,b=st.pop(); it+=1
        mid=arb(((Q(a)+Q(b))/2).mid()); v=const(f(ser(mid,1))).lower(); lo=v if lo is None or bool(v>lo) else lo
        if CC is not None and bool(lo>CC): return arb(lo),None
        h=tm(f,a,b,n)
        h=(h[0] if isinstance(h,arb_series) else h).upper()
        if (CC is not None and bool(h<=CC)) or (CC is None and it>len(cells)*8) or it>maxit or not h.is_finite() and it>maxit: hi=arb(h) if hi is None or bool(h>hi) else hi; continue
        m=(Q(a)+Q(b))/2; st+= [(a,m),(m,b)]
        if float((Q(b)-Q(a)).upper())<1e-9: hi=arb(h) if hi is None or bool(h>hi) else hi; st.pop(); st.pop()
    return arb(lo),hi
def tcheck(): pass
import math
class SObj: pass
Sx=Rec(k=k,m=m,p=p,q=q,chi=chi,sigmaTip=sig,X0=X0,xChi0=xChi0,xChi1=xChi1)
import base
def cosTh(x): return (S.theta(x)).sin()       # T = -i e^{i th}: Re T = sin th
def sinTh(x): return -(S.theta(x)).cos()
Dx=Rec(psi3=psi3,h2=h2,lamt=Q(LAMT))
def sabs(x):
    """|x| for a series whose constant term has a sign; otherwise a ball enclosure of the value only"""
    c=const(x)
    if bool(c>=0): return x
    if bool(c<=0): return -x
    return abs(x) if not isinstance(x,arb_series) else arb_series([abs(c)]+[arb('nan')]*(x.prec-1),x.prec)    # sign change on the cell: only the order-0 enclosure is valid
def mkE(L,**extra):
    def deriv(f,x=None): return D_(f) if x is None else D_(f)(x)
    def itd(j,f=None,x=None):
        if f is None: return lambda g,y=None: itd(j,g,y)
        g=f if j==0 else D_(f,j); return g if x is None else g(x)
    pr={'xIR0':Q(Fr(41,4)),'xIR1':Q(Fr(65,4)),'xOR0':Q(57),'xOR1':Q(60),'yShift':Q(Fr(22490776515,10**10)),'smooth7Poly':s7poly,'zeta':zeta,'dpsi':dpsi,'wW':wW,'rho':rho,'phi':phi,'dphi':dphi,'deriv':deriv,'iteratedDeriv':itd,'Real.exp':lambda x:Q(x).exp() if not isinstance(x,arb_series) else x.exp(),
        'GraphOp.cosTh':lambda S_,x=None:cosTh if x is None else cosTh(x),'cosTh':lambda S_,x=None:cosTh if x is None else cosTh(x),'GraphOp.sinTh':lambda S_,x:sinTh(x),'sinTh':lambda S_,x:sinTh(x),
        'psi2':lambda S_,x=None:(lambda y:-sinTh(y)) if x is None else -sinTh(x),'Step3.psi2':lambda S_,x=None:(lambda y:-sinTh(y)) if x is None else -sinTh(x)}
    pr.update(extra)
    sq=lambda x:x.sqrt() if not isinstance(x,(int,Fr)) else Q(x).sqrt()
    return leanx.Ev(L,Q,pr,sq,None,None,sabs,None,lambda a,b:rpow(a,b))
