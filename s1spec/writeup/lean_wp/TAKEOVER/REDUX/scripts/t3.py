"""REDUX T3: reader and evaluator of `#export_premise` output (lean Hairclip/Redux/Export.lean). No formula is typed here: the expressions come from the
compiled Lean statement; this file holds the meaning of the primitive constants (PRIM) and of the two atoms S : Shrinker, D : SlowData (ATOM) only.
usage: t3.py LOG TAG [neg]     LOG = compiler output, neg: every literal bound is tightened (must fail)"""
import sys,os,re,json,time; D_IR=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,D_IR+'/../../S1LINK/scripts')
from fractions import Fraction as Fr
# ---------- reader
def parse(s):
    t=re.findall(r'[()]|[^\s()]+',s); i=0
    def rd():
        nonlocal i
        a=t[i]; i+=1
        if a!='(': return a
        o=[]
        while t[i]!=')': o.append(rd())
        i+=1; return o
    r=rd(); assert i==len(t),t[i:i+5]; return r
class Exp:
    def __init__(s,fn):
        s.field=[];s.df={};s.prim=[];s.inst=[];s.opq=[]; s.head=[]
        for l in open(fn,encoding='utf-8'):
            m=re.search(r'@@(\w+) (.*)',l)
            if not m: continue
            k,r=m.group(1),m.group(2).strip()
            if k=='field': n,e=r.split(' ',1); s.field.append((n,parse(e)))
            elif k=='def': n,e=r.split(' ',1); s.df[n]=parse(e)
            elif k=='premise': s.head.append(r)
            else: {'prim':s.prim,'inst':s.inst,'opaque':s.opq}[k].append(r)
if __name__!='__main__': raise SystemExit
LOG,TAG=sys.argv[1],sys.argv[2]; NEG='neg' in sys.argv; sys.argv=sys.argv[:1]
X=Exp(LOG); print(len(X.field),'fields',len(X.df),'defs','prim',X.prim,'opaque',X.opq)
# ---------- meaning of the primitives
import f3 as F; from f3 import *
from base import _S
import base
def lift(f):
    def g(a,b):
        if isinstance(a,Fr) and isinstance(b,Fr): return f(a,b)
        return f(Q(a) if isinstance(a,Fr) else a,Q(b) if isinstance(b,Fr) else b)
    return g
import operator as op
def le_(a,b):
    """a <= b decided by midpoints; an overlap larger than the ball width of the tip (1e-9) is an error: the cell would cross a break point"""
    r=mid(a)<=mid(b); u,v=[Q(z) if isinstance(z,Fr) else const(z) for z in ((a,b) if r else (b,a))]
    if bool(u.upper()-v.lower()>arb('1e-9')): raise ArithmeticError('cell crosses a break point')
    return r
def mid(v): return v if isinstance(v,Fr) else Fr(float(const(v).mid()))
def power(a,n):
    if isinstance(n,Fr) and n.denominator==1 and n>=0:
        if isinstance(a,Fr): return a**int(n)
        r=a*0+1
        for _ in range(int(n)): r=r*a
        return r
    raise ValueError('power')
def ab(v):
    if isinstance(v,Fr): return abs(v)
    if isinstance(v,arb_series): return v if bool(v[0]>0) else -v if bool(v[0]<0) else arb_series([abs(v[0])]+[abs(v[i]).union(-abs(v[i])) for i in range(1,v.prec)],v.prec)
    return abs(v)
A1_=lambda f:lambda v:f(Q(v) if isinstance(v,Fr) else v)
class Int:       # a definite integral, evaluated on cells that respect the break points
    pass
def integral(f,a,b):
    if bool(Q(a)==Q(b)): return arb(0)
    return sum((tint(f,u,v,10) for u,v in grid(a,b,1/16)),arb(0))
PRIM={'HAdd.hAdd':lambda T,U,V,a,b:lift(op.add)(a,b),'HSub.hSub':lambda T,U,V,a,b:lift(op.sub)(a,b),'HMul.hMul':lambda T,U,V,a,b:lift(op.mul)(a,b),
 'HDiv.hDiv':lambda T,U,V,a,b:lift(op.truediv)(a,b),'HPow.hPow':lambda T,U,V,a,b:power(a,b) if U=='Nat' else rpow(Q(a) if isinstance(a,Fr) else a,b),
 'Neg.neg':lambda T,a:-a,'Inv.inv':lambda T,a:1/a,'abs':lambda T,a:ab(a),'Real.exp':A1_(lambda v:v.exp()),'Real.cos':A1_(lambda v:v.cos()),'Real.sin':A1_(lambda v:v.sin()),
 'Real.log':A1_(lambda v:v.log()),'Real.sqrt':A1_(lambda v:v.sqrt()),'Real.arctan':A1_(lambda v:v.atan()),'Real.rpow':lambda a,b:rpow(a,b),
 'Max.max':lambda T,a,b:b if le_(a,b) else a,'Min.min':lambda T,a,b:a if le_(a,b) else b,
 'ite':lambda T,c,a,b:a if c else b,'LE.le':lambda T,a,b:le_(a,b),'LT.lt':lambda T,a,b:not le_(b,a),
 'deriv':lambda K,E,f,x:D_(f)(x),'iteratedDeriv':lambda K,E,n,f,x:D_(f,int(n))(x) if n else f(x),
 'intervalIntegral':lambda E,f,a,b,mu:integral(f,a,b),'MeasureTheory.MeasureSpace.volume':lambda *a:'vol','id':lambda T,x:x}
NS='CWFlow.Hairclip.'; SH=NS+'Shrinker.'
class Cx:         # complex number as a pair
    def __init__(s,a,b): s.a,s.b=a,b
    def __mul__(s,o): A=lift(op.mul); P=lift(op.add); M=lift(op.sub); return Cx(M(A(s.a,o.a),A(s.b,o.b)),P(A(s.a,o.b),A(s.b,o.a)))
Tg=lambda x:Cx(cosTh(x),sinTh(x))
PRIM.update({'Inner.inner':lambda K,V,a,b:lift(op.add)(lift(op.mul)(a.a,b.a),lift(op.mul)(a.b,b.b)) if V=='Complex' else 1/0,'Complex.re':lambda z:z.a,'Complex.I':None})
# atoms of the shrinker: tangent T, position (q+ip)T, curvature k, tip parameter; p, q, m, f1, f2 ... are then computed from their Lean definitions
ATOM={SH+'T':lambda S_,x:Tg(x),SH+'\u0393':lambda S_,x:Tg(x)*Cx(q(x),p(x)),SH+'k':lambda S_,x:k(x),SH+'sigmaTip':lambda S_:sig}
base.BALLS.append(xChi0)
for pre in ('Step3.SlowData.','GraphOp.SlowData.','SlowData.'):
    ATOM.update({NS+pre+'psi3':lambda D,x:psi3(x),NS+pre+'h2':lambda D,x:h2(x),NS+pre+'f3':lambda D,x:f3(x),NS+pre+'lamt':lambda D:Q(LAMT)})
used=set()
def capp(f,a):
    for z in a: f=f(z)
    return f
def ev(e,env):
    if isinstance(e,str):
        if e in env: return env[e]
        if e in ATOM: used.add(e); return cur(ATOM[e])
        if e in X.df: return dfn(e)
        if e=='Real.pi': return arb.pi()
        if e=='Complex.I': return Cx(Fr(0),Fr(1))
        if e in PRIM: used.add(e); return (lambda T:PRIM[e](T)) if e.startswith('Meas') else PRIM[e]
        if e in ('Real','Nat','_','Sort','Complex'): return e
        if e in ATOM: used.add(e); return cur(ATOM[e])
        raise KeyError(e)
    h=e[0]
    if isinstance(h,list): return capp(ev(h,env),[ev(z,env) for z in e[1:]])
    if h=='num': return Cx(Fr(int(e[2])),Fr(0)) if e[1]=='Complex' else Fr(int(e[2]))
    if h=='sci': return Fr(int(e[2]))*(Fr(1,10**int(e[4])) if e[3]=='true' else 10**int(e[4]))
    if h=='nat': return Fr(int(e[1]))
    if h=='fun': return lambda v:ev(e[3],{**env,e[1]:v})
    if h=='@': return capp(ev(e[1],env),[ev(z,env) for z in e[2:]])
    if h in PRIM:
        n=PRIM[h].__code__.co_argcount; a=[ev(z,env) for z in e[1:]] if not h.startswith('Meas') else e[1:]; used.add(h)
        if h.startswith('Meas'): return 'vol'
        if len(a)<n: return cur(PRIM[h],a)
        return capp(PRIM[h](*a[:n]),a[n:])
    if h in ATOM:
        used.add(h); n=ATOM[h].__code__.co_argcount; a=[ev(z,env) for z in e[1:]]; return cur(ATOM[h],a) if len(a)<n else ATOM[h](*a[:n])
    if h in X.df: return capp(dfn(h),[ev(z,env) for z in e[1:]])
    raise KeyError(h)
def cur(f,a=()):
    n=f.__code__.co_argcount; a=tuple(a)
    return f(*a) if len(a)==n else lambda v:cur(f,a+(v,))
C_={}
def dfn(n):
    if n not in C_: C_[n]=ev(X.df[n],{})
    return C_[n]
# ---------- propositions
class Skip(Exception): pass
def beta(e,args):
    env={}
    while args and isinstance(e,list) and e[0]=='fun': env[e[1]]=args[0]; e=e[3]; args=args[1:]
    assert not args; return e,env
def sub_(e,env):
    if isinstance(e,str): return env.get(e,e)
    return [sub_(z,env) for z in e]
def facts(e):
    """split a proposition into atoms (a <= b); definitions of propositions are unfolded syntactically"""
    if isinstance(e,list):
        h=e[0]
        if h in ('And','and'): return [z for a in e[1:] for z in facts(a)]
        if h in ('LE.le','LT.lt') and e[1]=='Real': return [(h,e[2],e[3])]
        if h in X.df: b,en=beta(X.df[h],e[1:]); return facts(sub_(b,en))
    raise Skip(e[0] if isinstance(e,list) else e)
if __name__=='__main__':
    t0=time.time(); out={}
    for n,e in X.field:
        try: fs=facts(e)
        except Skip as s: out[n]=dict(status='NOT NUMERIC (%s)'%s); print(n,out[n]['status'],flush=True); continue
        rs=[]
        for h,a,b in fs:
            va,vb=[ev(z,{'S':'S','D':'D'}) for z in (a,b)]; va,vb=[Q(z) if isinstance(z,Fr) else z for z in (va,vb)]
            if NEG: vb=vb-abs(vb)*arb('1e-3')-arb('1e-9')
            ok=bool(va<=vb) if h=='LE.le' else bool(va<vb); rs.append(dict(ok=ok,lhs=va.str(20),rhs=vb.str(20),room=float((vb-va).lower())))
        out[n]=dict(status='PASS' if all(r['ok'] for r in rs) else 'FAIL',facts=rs); print(n,out[n]['status'],[ '%.2e'%r['room'] for r in rs],round(time.time()-t0),flush=True)
    unk=[z for z in X.prim if z not in PRIM and z not in ('Real','Nat','And','Exists','Prod','Prod.fst','Prod.snd','Eq')]
    r=dict(fields=out,prim=X.prim,inst=X.inst,opaque=X.opq,prims_without_meaning=unk,used=sorted(used)); json.dump(r,open(D_IR+'/../out/t3_%s.json'%TAG,'w'),indent=1)
    print('PASS',sum(v['status']=='PASS' for v in out.values()),'FAIL',sum(v['status']=='FAIL' for v in out.values()),'other',sum(v['status'][:3]=='NOT' for v in out.values()),'unknown primitives',unk)
