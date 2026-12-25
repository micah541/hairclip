"""Exact symbolic numbers (no floating point) for identities between the Lean definition text (read by leanx) and the formulas of a program (the
program's own source text, executed with this number type).  Values: polynomials over Q (python-flint fmpq_mpoly) in atoms.  Atoms: declared ones with
derivation rules; INVi = 1/N_i; LOGi = log X_i; PHIi = exp X_i (X_i not a linear form); ABSi = |X_i|.  zero(x): clear all denominators, then compare with 0:
a zero polynomial is a proof of the identity wherever the N_i do not vanish; a nonzero one is no disproof.
Rules used: 1/N, exp(a+b)=exp a exp b, exp(n log X)=X^n, |X|=|-X|, d(1/N)=-dN/N^2, d exp X = dX exp X, d log X = dX/X."""
import sys,os
HERE=os.path.dirname(os.path.abspath(__file__)); SL=os.path.normpath(os.path.join(HERE,'..','..','S1LINK','scripts')); sys.path.insert(0,SL)
from fractions import Fraction as Fr
from flint import fmpq_mpoly_ctx,Ordering,fmpq
import leanx
class Ring:
    def __init__(R,atoms,rules=None,ninv=14,nlog=6,nphi=4,nabs=12,nfree=6,expv=(),unit=None):
        """rules: {var:{atom: function()->Po}}; expv: {atom s: atom e} with e = exp(-s); unit: (Fr c, atom EE) with EE=exp(-c)"""
        R.atoms=list(atoms)+['T%d'%i for i in range(nfree)]+['LOG%d'%i for i in range(nlog)]+['PHI%d'%i for i in range(nphi)]+['ABS%d'%i for i in range(nabs)]+['INV%d'%i for i in range(ninv)]
        R.ctx=fmpq_mpoly_ctx.get(tuple(R.atoms),Ordering.lex); R.ix={a:i for i,a in enumerate(R.atoms)}; R.G=[Po(R,g) for g in R.ctx.gens()]
        R.rules=rules or {}; R.expv=dict(expv); R.unit=unit; R.inv=[];R.log=[];R.phi=[];R.abs=[];R.nT=0;R.memo={};R.fpv={}
    def __getitem__(R,n): return R.G[R.ix[n]]
    def c(R,v): v=Fr(v); return Po(R,R.ctx.constant(fmpq(v.numerator,v.denominator)))
    def rat(R,p):
        v=p.leading_coefficient() if not p.is_zero() else fmpq(0); return Fr(int(v.p),int(v.q))
    def fresh(R): R.nT+=1; return R['T%d'%(R.nT-1)]
PR=(1<<61)-1
def fp(a):
    """value modulo a prime at a fixed pseudorandom point consistent with INV_i N_i = 1: only a filter before an exact test"""
    R=a.R; t=0
    for e,co in a.p.to_dict().items():
        m=int(co.p)*pow(int(co.q),-1,PR)%PR
        for i,z in enumerate(e):
            if z: m=m*pow(fpa(R,i),z,PR)%PR
        t+=m
    return t%PR
def fpa(R,i):
    if i not in R.fpv:
        A=R.atoms[i]; R.fpv[i]=pow(fp(R.inv[int(A[3:])]),-1,PR) if A.startswith('INV') else pow(1234577+7919*i,11,PR)
    return R.fpv[i]
RAT=[Fr(a,b) for a in (1,2,3,4,6,8) for b in (1,2,3,4,6,8)]
RAT=sorted(set(RAT+[-r for r in RAT]),key=lambda r:(abs(abs(r)-1),-r))
def same(a,L,RT=RAT):
    """(i,r) with a = r L[i] proved exactly, or None"""
    f=fp(a)
    for i,x in enumerate(L):
        g=fp(x)
        for r in RT:
            if (f*r.denominator-g*r.numerator)%PR==0 and zero(a-x*r): return i,r
    return None
class Po:
    __slots__=('R','p')
    def __init__(s,R,p): s.R=R;s.p=p
    def L(s,b): return b if isinstance(b,Po) else s.R.c(b)
    def __add__(a,b): return Po(a.R,a.p+a.L(b).p)
    __radd__=__add__
    def __neg__(a): return Po(a.R,-a.p)
    def __sub__(a,b): return Po(a.R,a.p-a.L(b).p)
    def __rsub__(a,b): return Po(a.R,a.L(b).p-a.p)
    def __mul__(a,b): return red(Po(a.R,a.p*a.L(b).p))
    __rmul__=__mul__
    def __pow__(a,n):
        if n<0: return a.inv()**(-n)
        r=a.R.c(1)
        for _ in range(n): r=r*a
        return r
    def __truediv__(a,b): return a*a.L(b).inv()
    def __rtruediv__(a,b): return a.inv()*b
    def isc(a): return a.p.is_constant()
    def const(a): assert a.isc(),a; return a.R.rat(a.p)
    def inv(a):
        R=a.R
        if a.isc(): return R.c(1/a.const())
        for i,n in enumerate(R.inv):
            if (n-a).p.is_zero(): return R['INV%d'%i]
        q=same(a,R.inv)
        if q: return R['INV%d'%q[0]]*(1/q[1])
        # an INV atom itself: 1/INVi = N_i
        d=a.p.to_dict()
        if len(d)==1:
            (e,co),=d.items(); r=R.c(Fr(int(co.q),int(co.p))); nz=[i for i,z in enumerate(e) if z]
            if len(nz)>1 or e[nz[0]]>1 or R.atoms[nz[0]].startswith('INV'):
                for i in nz:
                    A=R.atoms[i]; r=r*((R.inv[int(A[3:])] if A.startswith('INV') else R.G[i].inv())**e[i])
                return r
        R.inv.append(a); return R['INV%d'%(len(R.inv)-1)]
    def atom(a):
        for n,g in zip(a.R.atoms,a.R.G):
            if (g-a).p.is_zero(): return n
        return None
    def has(a,n): return a.p.degrees()[a.R.ix[n]]>0
    def used(a): return [n for n,d in zip(a.R.atoms,a.p.degrees()) if d>0]
    def exp(a):
        R=a.R; a=red(a)
        if a.p.is_zero(): return R.c(1)
        r=R.c(1); rest=R.c(0)
        for e,co in a.p.to_dict().items():
            co=Fr(int(co.p),int(co.q)); nz=[i for i,z in enumerate(e) if z]
            if not nz and R.unit and (co/R.unit[0]).denominator==1: r=r*R[R.unit[1]]**int(-co/R.unit[0]); continue
            if len(nz)==1 and e[nz[0]]==1 and co.denominator==1:
                A=R.atoms[nz[0]]
                if A in R.expv: r=r*R[R.expv[A]]**int(-co); continue
                if A.startswith('LOG'): r=r*R.log[int(A[3:])]**int(co); continue
            t=R.c(co)
            for i in nz: t=t*R.G[i]**e[i]
            rest=rest+t
        if rest.p.is_zero(): return r
        q=same(rest,R.phi,[Fr(1),Fr(-1),Fr(2)])
        if q and q[1].denominator==1: return r*R['PHI%d'%q[0]]**int(q[1])
        R.phi.append(rest); return r*R['PHI%d'%(len(R.phi)-1)]
    def log(a):
        R=a.R
        q=same(a,R.log,[Fr(1)])
        if q and q[1]==1: return R['LOG%d'%q[0]]
        R.log.append(a); return R['LOG%d'%(len(R.log)-1)]
    def __abs__(a):
        R=a.R
        if a.isc(): return R.c(abs(a.const()))
        q=same(a,R.abs)
        if q: return R['ABS%d'%q[0]]*abs(q[1])
        R.abs.append(a); return R['ABS%d'%(len(R.abs)-1)]
    def __repr__(a): return str(a.p)[:300]
def red(a):
    """INVi * N_i = 1 for N_i a single atom"""
    R=a.R; deg=None
    for i,n in enumerate(R.inv):
        A=n.atom()
        if A is None: continue
        if deg is None: deg=a.p.degrees()
        u,v=R.ix[A],R.ix['INV%d'%i]
        if deg[u] and deg[v]:
            d={}
            for e,co in a.p.to_dict().items():
                m=min(e[u],e[v]); e=list(e); e[u]-=m; e[v]-=m; e=tuple(e); d[e]=d.get(e,0)+co
            a=Po(R,R.ctx.from_dict(d)); deg=a.p.degrees()
    return a
def coeffs(a,n):
    """coefficients of a in the atom n"""
    i=a.R.ix[n]; o={}
    for e,co in a.p.to_dict().items(): j=e[i]; f=e[:i]+(0,)+e[i+1:]; o.setdefault(j,{})[f]=co
    return {j:a.R.ctx.from_dict(d) for j,d in o.items()}
def zero(a):
    R=a.R
    for i in reversed(range(len(R.inv))):
        if a.p.is_zero(): return True
        n='INV%d'%i
        if a.has(n):
            C=coeffs(a,n); m=max(C); N=R.inv[i].p; pw=[R.ctx.constant(1)]
            for _ in range(m): pw.append(pw[-1]*N)
            s=R.ctx.constant(0)
            for j,q in C.items(): s=s+q*pw[m-j]
            a=Po(R,s)
    return a.p.is_zero()
def D(a,v):
    """derivation by the variable (atom name) v"""
    R=a.R; r=R.c(0); de=a.p.degrees()
    for i,n in enumerate(R.atoms):
        if de[i]:
            d=dat(R,n,v)
            if d is not None and not d.p.is_zero(): r=r+Po(R,a.p.derivative(i))*d
    return r
def dat(R,n,v):
    if n==v: return R.c(1)
    ru=R.rules.get(v,{})
    if n in ru: return ru[n]
    if R.expv.get(v)==n: return -R[n]
    if (n,v) in R.memo: return R.memo[n,v]
    if n.startswith('INV'): i=int(n[3:]); q=D(R.inv[i],v); r=-q*R[n]*R[n]
    elif n.startswith('PHI'): r=D(R.phi[int(n[3:])],v)*R[n]
    elif n.startswith('LOG'): q=D(R.log[int(n[3:])],v); r=None if q.p.is_zero() else q/R.log[int(n[3:])]
    elif n.startswith('ABS'): 
        assert D(R.abs[int(n[3:])],v).p.is_zero(),'derivative of an absolute value'; r=None
    else: r=None
    R.memo[n,v]=r; return r
def subst(a,n,v):
    """replace the atom n by the value v (also inside INV, PHI, LOG)"""
    R=a.R; v=a.L(v)
    if n in R.expv.values() or n in R.expv: raise ValueError('subst of '+n)
    m={}
    for i,A in enumerate(R.atoms):
        if A==n: m[i]=v
        elif A[:3] in('INV','PHI','LOG','ABS') and int(A[3:])<len(getattr(R,A[:3].lower())) and a.has(A):
            x=getattr(R,A[:3].lower())[int(A[3:])]; y=subst(x,n,v)
            if not (x-y).p.is_zero(): m[i]={'INV':lambda y:y.inv(),'PHI':lambda y:y.exp(),'LOG':lambda y:y.log(),'ABS':abs}[A[:3]](y)
    if not m: return a
    g=[R.ctx.gens()[i] if i not in m else m[i].p for i in range(len(R.atoms))]; return Po(R,a.p.compose(*g,ctx=R.ctx))
def deriv(f,v=None,j=1):
    """d^j/dv^j f at v.  v an atom: derivation in place (the closure must not contain v: checked with a free atom unless v carries rules)."""
    if v is None: return lambda x:deriv(f,x,j)
    R=None
    if isinstance(v,Po):
        R=v.R; n=v.atom()
        if n is not None and not n.startswith('INV'):
            if n not in R.rules and n not in R.expv:
                k0=R.nT; t=R.fresh(); w=f(t); R.nT=k0; assert not(isinstance(w,Po) and w.has(n)),'closure contains '+n
            r=f(v)      # closures here are functions of v only through the argument
            for _ in range(j): r=D(r,n) if isinstance(r,Po) else 0
            return r
    if R is None: R=CUR[0]
    k0=R.nT; t=R.fresh(); r=f(t)
    if isinstance(r,Po):
        for _ in range(j): r=D(r,t.atom())
        r=subst(r,t.atom(),v)
    else: r=0
    R.nT=k0; return r
CUR=[None]
def itd(j,f=None,x=None):
    if f is None: return lambda g,y=None:itd(j,g,y)
    if x is None: return lambda y:itd(j,f,y)
    return f(x) if j==0 else deriv(f,x,j)
def ev(L,R,prims):
    CUR[0]=R; pr={'deriv':lambda f,x=None:deriv(f,x),'iteratedDeriv':itd,'Real.exp':lambda x:R.c(0).L(x).exp(),'Real.log':lambda x:R.c(0).L(x).log(),'Finset.Icc':lambda a,b:range(a,b+1),'Finset.range':range}; pr.update(prims)
    def no(*a): raise NotImplementedError('order')
    return leanx.Ev(L,R.c,pr,no,no,no,abs,None,no)
import ast
def take(fn,names,ns):
    """execute the named top level definitions of a program file, text unchanged, in the namespace ns"""
    src=open(os.path.join(SL,fn),encoding='utf-8').read(); t=ast.parse(src); got=set()
    for n in t.body:
        if isinstance(n,ast.FunctionDef) and n.name in names: exec(compile(ast.Module([n],[]),fn,'exec'),ns); got.add(n.name)
    assert got==set(names),set(names)-got; return ns
RES=[]
def chk(name,x,neg=False):
    ok=zero(x) if isinstance(x,Po) else x==0; RES.append((name,ok)); print(('OK   ' if ok else 'FAIL ')+name,flush=True); return ok
def done(tag,exp_fail=()):
    import json,hashlib; h=lambda p:hashlib.sha256(open(p,'rb').read()).hexdigest()
    json.dump(dict(rows=[dict(identity=n,ok=o) for n,o in RES],lean={os.path.relpath(f,leanx.ROOT):h(f) for f in sorted(leanx.USED)},script=h(sys.argv[0]),sym=h(os.path.join(HERE,'sym.py'))),open(os.path.join(HERE,'..','out','%s.json'%tag),'w'),indent=1,sort_keys=True)
    b=[n for n,o in RES if not o]; print(tag,len(RES),'identities,',len(b),'fail',b); sys.exit(1 if b else 0)
