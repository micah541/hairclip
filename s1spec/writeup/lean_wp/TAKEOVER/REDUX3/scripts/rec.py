"""R_REDUX2 F-3: records, for every row of a program, the SET that the program covers.
usage: rec.py TAG dry|real script.py [args].  The program is executed unchanged except that, when a module is loaded, its covering routines
(sup1, supP, bsup, bnb, bb, supn, enc, cellsup, tint, tm, absint) are wrapped.  The wrapper notes the cells (union of intervals, gaps reported) and the
parameter boxes of the outermost call and attaches them to the next rows.  `dry`: the expensive suprema are not computed (the values are dummies), only the sets;
the status of a dry run has no meaning and is not stored.  Output REDUX3/out/dom/TAG.json: [{field, lean, dom:[{fn,lo,hi,gaps,n,box}]}]."""
import sys,os,json; from fractions import Fraction as Fr
D=os.path.dirname(os.path.abspath(__file__)); T=D+'/../../'; sys.pycache_prefix='/tmp/none_rec'; sys.dont_write_bytecode=True
import importlib._bootstrap_external as B
TAG,MODE,SCR=sys.argv[1:4]; ARGS=sys.argv[4:]; OUT=D+'/../out/dom/'; os.makedirs(OUT,exist_ok=True)
import re
from flint import arb,arb_series
depth=[0]; buf=[]; last=[[]]; recs=[]
def q(z):
    if isinstance(z,(int,Fr,float)): return Fr(z),Fr(z)
    f=lambda m:(lambda a,b:Fr(int(a))*Fr(2)**int(b))(*m.man_exp()); z=arb(z); return f(z.lower()),f(z.upper())
E6=Fr(1,10**30)
def note(fn,cells,box):
    """cells: list of (a,b)"""
    k=(fn,tuple((float(u),float(v)) for u,v in box)); buf.append((k,[(q(a)[0],q(b)[1]) for a,b in cells],[(q(a)[1],q(b)[0]) for a,b in cells]))
def sy(a): a=abs(Fr(a)) if isinstance(a,(int,Fr)) else max(abs(z) for z in q(a)); return (-a,a)
def wb(a): return [(q(u)[0],q(v)[1]) for u,v in a]
def g_(d,a,i,n): return a[i] if len(a)>i else d.get(n)
def n_sup1(a,d): note('sup1',g_(d,a,1,'cells'),[])
def n_supP(a,d): note('supP',g_(d,a,1,'cells'),wb(g_(d,a,2,'box')))
def n_bsup(a,d):
    am=g_(d,a,4,'amax'); am=Fr(1,4000) if am is None else am
    for c in a[1]: W=a[2](*c); note('bsup',[c],[sy(am),sy(W[0]),sy(W[1])])
def n_bnb(a,d): bx=wb(a[1]); note('bnb',[(Fr(0),Fr(0))],bx)
def n_bb(a,d): note('bb',a[3],[sy(a[4]),sy(a[5]),sy(a[5])])
def n_supn(a,d): note('supn',a[2],[sy(z) for z in a[3]])
def n_enc(a,d): note('enc',[a[1]],[sy(z) for z in a[2]])
def n_one(nm): return lambda a,d:note(nm,[(a[1],a[2])],[])
Z=lambda:arb(0)
SPEC=dict(sup1=(n_sup1,lambda a:(Z(),Z())),supP=(n_supP,lambda a:(Z(),Z())),bsup=(n_bsup,lambda a:(Z(),Z())),bnb=(n_bnb,lambda a:(Z(),Z(),0)),bb=(n_bb,None),supn=(n_supn,None),enc=(n_enc,lambda a:[(Z(),Z(),None)]*8),
 cellsup=(n_one('cellsup'),lambda a:[Z()]*6),tint=(n_one('tint'),None),tm=(n_one('tm'),None),absint=(n_one('absint'),None))
CHEAP={'acell':['tint'],'nl0':['tint','tm','absint']}
def wrap(nm,f):
    n,dummy=SPEC[nm]
    def w(*a,**d):
        if depth[0]: return f(*a,**d)
        n(a,d); depth[0]+=1
        try:
            if MODE=='dry':
                if nm=='bb': [RR[0](x,0.0,Z(),l) for x,l in zip(a[0],a[1])]; return
                if nm=='supn': [RR[0](x,Z(),Z(),l) for x,l in zip(a[0],a[4])]; return
                if dummy: return dummy(a)
                if nm in ('tint','tm','absint') and DRYINT:
                    b=sys.modules['base']; r=a[0](b.ser(arb(b.hull(a[1],a[2]).mid()),2)); z=Z(); return [z]*len(r) if isinstance(r,(list,tuple)) else z
            return f(*a,**d)
        finally: depth[0]-=1
    w._rec=1; return w
DRYINT=os.environ.get('DRYINT')
RR=[None]
def flush():
    if buf:
        g={}
        for k,c,i in buf: g.setdefault(k,([],[])); g[k][0].extend(c); g[k][1].extend(i)
        o=[]
        for (fn,bx),(c,_) in g.items():
            c=sorted(c); gaps=[]; hi=c[0][1]
            for a,b in c[1:]:
                if a>hi: gaps.append((float(hi),float(a)))
                hi=max(hi,b)
            o.append(dict(fn=fn,lo=str(c[0][0]),hi=str(hi),lof=float(c[0][0]),hif=float(hi),gaps=gaps[:3],n=len(c),box=bx))
        last[0]=o; buf.clear()
    return last[0]
def patchRep(cls):
    def row(R,field,lo=None,hi=None,lit=None,*a,**d):
        recs.append(dict(field=field,lean=None if lit is None else str(Fr(lit)) if isinstance(lit,(int,Fr)) else arb(lit).str(25),dom=flush()))
        R.rows.append(dict(field=field,status='PASS',own_lo=None,own_hi='0',lean=None,note=''))
    cls.row=row; cls.save=lambda R:None
def hook(g):
    for nm in SPEC:
        f=g.get(nm)
        if callable(f) and not hasattr(f,'_rec') and getattr(f,'__globals__',None) is g: g[nm]=wrap(nm,f)
    if 'Rep' in g and isinstance(g['Rep'],type) and g['Rep'].__module__==g['__name__']: patchRep(g['Rep'])
    if 'R' in g and g['R'] is not None: RR[0]=lambda *a:g['R'].row(*a)
import builtins; builtins._rec_hook=hook
o_s2c=B.SourceLoader.source_to_code
def conv(src):
    s=src.decode('utf-8'); i=s.find("\nif __name__=='__main__'"); return s+'\n_rec_hook(globals())\n' if i<0 else s[:i]+'\n_rec_hook(globals())'+s[i:]
def s2c(self,data,path,**k):
    if ('/S1FINE/scripts/' in path or '/REDUX2/scripts/' in path or '/REDUX3/scripts/' in path) and isinstance(data,bytes): data=conv(data).encode()
    return o_s2c(self,data,path,**k)
B.SourceLoader.source_to_code=s2c
if __name__=='__main__':
    p=os.path.abspath(T+SCR); sys.argv=[p]+ARGS; sys.path.insert(0,os.path.dirname(p)); s=open(p,'rb').read(); g=dict(__name__='__main__',__file__=p)
    c=conv(s)
    if MODE=='dry' or True:
        # functions defined in the main script itself: the row function R is a module global that changes, look it up late
        RR[0]=lambda *a:g['R'].row(*a)
    try: exec(compile(c,p,'exec'),g)
    finally: json.dump(dict(tag=TAG,mode=MODE,script=SCR,args=ARGS,rows=recs),open(OUT+TAG+'.json','w'),indent=0)
    print('rows',len(recs))
