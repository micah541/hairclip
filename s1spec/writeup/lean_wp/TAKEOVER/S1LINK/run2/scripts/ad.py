"""forward gradients over arb (class V) and truncated polynomials over a ring (class TP); sympy -> arb/V code generation."""
from flint import arb,arb_series,fmpq,ctx
from fractions import Fraction as Fr
from leanx import pw
def Q(x):
    if isinstance(x,(arb,arb_series,V,TP)): return x
    if isinstance(x,int): return arb(x)
    x=Fr(x); return arb(fmpq(x.numerator,x.denominator))
class V:
    __slots__=('v','g')
    def __init__(s,v,g): s.v=v; s.g=g
    def __add__(s,o):
        if isinstance(o,V): return V(s.v+o.v,[a+b for a,b in zip(s.g,o.g)])
        return V(s.v+Q(o),s.g)
    __radd__=__add__
    def __neg__(s): return V(-s.v,[-a for a in s.g])
    def __sub__(s,o):
        if isinstance(o,V): return V(s.v-o.v,[a-b for a,b in zip(s.g,o.g)])
        return V(s.v-Q(o),s.g)
    def __rsub__(s,o): return V(Q(o)-s.v,[-a for a in s.g])
    def __mul__(s,o):
        if isinstance(o,V): return V(s.v*o.v,[a*o.v+s.v*b for a,b in zip(s.g,o.g)])
        o=Q(o); return V(s.v*o,[a*o for a in s.g])
    __rmul__=__mul__
    def inv(s): r=1/s.v; t=-r*r; return V(r,[a*t for a in s.g])
    def __truediv__(s,o):
        if isinstance(o,V): return s*o.inv()
        o=Q(o); return V(s.v/o,[a/o for a in s.g])
    def __rtruediv__(s,o): return s.inv()*Q(o)
    def sqrt(s): r=s.v.sqrt(); return V(r,[a/(2*r) for a in s.g])
    def exp(s): r=s.v.exp(); return V(r,[a*r for a in s.g])
    def log(s): return V(s.v.log(),[a/s.v for a in s.g])
class TP:
    """truncated polynomial sum c_i t^i, i<=N, over a ring supporting + - * /const"""
    __slots__=('c',)
    def __init__(s,c): s.c=c
    def __add__(s,o):
        if isinstance(o,TP): return TP([a+b for a,b in zip(s.c,o.c)])
        return TP([s.c[0]+Q(o)]+s.c[1:])
    __radd__=__add__
    def __neg__(s): return TP([-a for a in s.c])
    def __sub__(s,o): return s+(-o if isinstance(o,TP) else -Q(o))
    def __rsub__(s,o): return (-s)+Q(o)
    def __mul__(s,o):
        if isinstance(o,TP):
            n=len(s.c); r=[]
            for i in range(n):
                t=s.c[0]*o.c[i]
                for j in range(1,i+1): t=t+s.c[j]*o.c[i-j]
                r.append(t)
            return TP(r)
        o=Q(o); return TP([a*o for a in s.c])
    __rmul__=__mul__
    def inv(s):
        r=[1/s.c[0]]
        for i in range(1,len(s.c)):
            t=s.c[1]*r[i-1]
            for j in range(2,i+1): t=t+s.c[j]*r[i-j]
            r.append(-t*r[0])
        return TP(r)
    def sqrt(s):
        r0=s.c[0].sqrt(); r=[r0]; h=1/(2*r0)
        for i in range(1,len(s.c)):
            t=s.c[i]
            for j in range(1,i): t=t-r[j]*r[i-j]
            r.append(t*h)
        return TP(r)
    def __truediv__(s,o):
        if isinstance(o,TP): return s*o.inv()
        o=Q(o); return TP([a/o for a in s.c])
    def __rtruediv__(s,o): return s.inv()*Q(o)
# ---------------- sympy
import sympy as sp, os, re, pickle, hashlib
import leanx
_cache=__import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)),'..','data','gen','')
def gen(exprs,args,name):
    """python source computing the list exprs in the symbols args (cse); all constants are exact rationals"""
    key=hashlib.sha256((repr([sp.srepr(e) for e in exprs])+repr(args)).encode()).hexdigest()[:16]
    os.makedirs(_cache,exist_ok=True); f=_cache+name+'_'+key+'.py'
    if not os.path.exists(f):
        rep,red=sp.cse(list(exprs),symbols=sp.numbered_symbols('z_'),order='none'); K={}
        def c(q):
            q=Fr(int(q.p),int(q.q)); return K.setdefault(q,'K%d'%len(K))
        def pr(e):
            if e.is_Symbol: return e.name
            if e.is_Rational: return c(e)
            if e.is_Add:
                pos=[];
                for a in e.args: pos.append(pr(a))
                return '('+'+'.join(pos)+')'
            if e.is_Mul:
                num=[];den=[]
                for a in e.args:
                    if a.is_Pow and a.exp.is_Integer and a.exp<0: den.append(pr(a.base) if a.exp==-1 else 'pw(%s,%d)'%(pr(a.base),-a.exp))
                    else: num.append(pr(a))
                s='*'.join(num) or c(sp.Integer(1)); return '('+s+('/('+'*'.join(den)+')' if den else '')+')'
            if e.is_Pow:
                b,x=e.args
                if x.is_Integer: return 'pw(%s,%d)'%(pr(b),x) if x>0 else ('(1/%s)'%pr(b) if x==-1 else '(1/pw(%s,%d))'%(pr(b),-x))
                if x==sp.Rational(1,2): return '%s.sqrt()'%pr(b)
                if x==sp.Rational(-1,2): return '(1/%s.sqrt())'%pr(b)
                if x.is_Rational and x.q==2:
                    return 'pw(%s.sqrt(),%d)'%(pr(b),x.p) if x>0 else '(1/pw(%s.sqrt(),%d))'%(pr(b),-x.p)
            raise NotImplementedError(str(e)[:200])
        L=['def f(%s):'%','.join(a.name for a in args)]
        for a,b in rep: L.append(' %s=%s'%(a.name,pr(b)))
        L.append(' return ['+','.join(pr(b) for b in red)+']')
        open(f,'w').write('\n'.join('%s=Q(Fr(%d,%d))'%(v,k.numerator,k.denominator) for k,v in K.items())+'\n'+'\n'.join(L)+'\n')
    ns=dict(Q=Q,Fr=Fr,pw=pw); exec(compile(open(f).read(),f,'exec'),ns); return ns['f']
def symEv(*files):
    L=leanx.Lean().load(*files)
    def num(z): z=Fr(z); return sp.Rational(z.numerator,z.denominator)
    cnt=[0]
    def deriv(f,x=None):
        if x is None: return lambda y: deriv(f,y)
        cnt[0]+=1; t=sp.Symbol('t__%d'%cnt[0]); return sp.sympify(f(t)).diff(t).subs(t,x)
    E=leanx.Ev(L,num,{'deriv':deriv,'Real.sqrt':sp.sqrt},sp.sqrt,sp.Max,sp.Min,sp.Abs,None,lambda a,b:a**b)
    return E
