"""INDEP_CHECK group CellsCert + HJWCertN: own certified verification from the Lean text.

Method (own, not a branch-and-bound over point values like bb.py):
 * `totS_H`, `totS_L`, `totS_NEG`, `supsV`, `ssetSup`, `normsOfVState`, constants and tables are read from the Lean files.
 * On a box of (A,B,D4,V0,V2,V4) the sup norms P, R are evaluated at the upper corner (all are monotone), so that totS_H is a
   polynomial with nonnegative coefficients in the ten norms; monomials of degree > 2 are cut to degree 2 with upper bounds.
 * W1 = sqrt(A(B+c1 A)) <= (th*A + (B+c1 A)/th)/2 for EVERY th > 0; same for W3, V1, V3 (tangent planes).
 * What remains is a quadratic form in (A,B,D4,V0,V2,V4,1) with nonnegative off-diagonal entries; negativity on the
   nonnegative orthant is then equivalent to negative definiteness, checked by interval Cholesky (arb).
 * the constraints lo <= lyap <= hi and the box constraints enter with nonnegative multipliers.
 * D4, V4 beyond the box: growth degree <= 2 under (D4,V4) -> l (D4,V4), tracked by a degree calculus on the same Lean text.
Multipliers and th are found in floating point; the verdict uses only arb.
"""
import sys,json,time,hashlib,os
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import leanx
from leanx import Rec, Fr
import numpy as np
from flint import arb, ctx, arb_mat, fmpq
ctx.prec=160
FILES=['EIS/ConstS.lean','EIS/ConstT.lean','EIS/Const.lean','EIS/Defs.lean','EIS/Expr.lean','EIS/DerivedSups.lean','E02S/Const.lean',
 'E02S/Defs.lean','E02S/Expr.lean','Cells/Defs.lean','Cells/Table.lean','Cells/Tots.lean','HJW/Defs.lean','HJWN/Defs.lean']
FILES[11]='Cells/TotS.lean' if os.path.exists(leanx.ROOT+'Cells/TotS.lean') else 'Cells/Tots.lean'
L=leanx.Lean().load(*FILES)
def A(x):
    if isinstance(x,arb): return x
    if isinstance(x,int): return arb(x)
    x=Fr(x); return arb(fmpq(x.numerator,x.denominator))
def up(x): 
    x=A(x); r=x.upper(); return arb(r)
def amax(a,b):
    a,b=A(a),A(b); return a.max(b)
def amin(a,b):
    a,b=A(a),A(b); return a.min(b)
def cmp_unsup(*a): raise RuntimeError('comparison')
class PosA:
    """nonnegative-only marker for totS_H: arb wrapper is not needed; subtraction in totS_H is detected on the AST instead."""
PR={'CWFlow.Hairclip.Step3.phi':None}
def phi(x):
    x=A(x); return (1+x*x)**A(Fr(2,3))/4
prims={'phi':phi,'Real.exp':lambda x:A(x).exp(),'max':amax,'min':amin}
UB={}
def psqrt(x):
    # sqrt of a nonnegative-coefficient polynomial in the norms: replaced by its value at the upper corner (monotone)
    if isinstance(x,Po):
        t=arb(0)
        for m,c in x.d.items():
            for n in m: c=c*UB[n]
            t=t+c
        return up(t).sqrt()
    return A(x).sqrt()
def mk(): return leanx.Ev(L,A,prims,psqrt,amax,amin,abs,cmp_unsup,lambda a,b:A(a)**A(b))
E=mk()
NS='CWFlow.Hairclip.'
eiC=E[NS+'EIS.eiC']; e02C=E[NS+'E02S.e02C']
NAMES=['A','W1','B','W3','D4','V0','V1','V2','V3','V4']; SIX=['A','B','D4','V0','V2','V4']

# --- polynomials with arb coefficients
class Po:
    __slots__=('d',)
    def __init__(s,d): s.d=d
    @staticmethod
    def c(x): return x if isinstance(x,Po) else Po({():A(x)})
    def __add__(s,o):
        o=Po.c(o); r=dict(s.d)
        for k,v in o.d.items(): r[k]=r[k]+v if k in r else v
        return Po(r)
    __radd__=__add__
    def __neg__(s): return Po({k:-v for k,v in s.d.items()})
    def __sub__(s,o): return s+(-Po.c(o))
    def __rsub__(s,o): return Po.c(o)+(-s)
    def __mul__(s,o):
        o=Po.c(o); r={}
        for k,v in s.d.items():
            for q,w in o.d.items():
                m=tuple(sorted(k+q)); t=v*w; r[m]=r[m]+t if m in r else t
        return Po(r)
    __rmul__=__mul__
    def __truediv__(s,o): return s*(1/A(o))
    def __pow__(s,n):
        r=Po.c(1)
        for _ in range(n): r=r*s
        return r
NP=Rec(**{n:Po({(n,):arb(1)}) for n in NAMES})

# --- degree calculus for the scaling (D4,V4) -> l (D4,V4), l>=1
class Dg:
    __slots__=('e',)
    def __init__(s,e): s.e=e
    @staticmethod
    def c(x): return x if isinstance(x,Dg) else Dg(Fr(0))
    def __add__(s,o): return Dg(max(s.e,Dg.c(o).e))
    __radd__=__add__
    def __mul__(s,o): return Dg(s.e+Dg.c(o).e)
    __rmul__=__mul__
    def __truediv__(s,o): return Dg(s.e)       # only constants in denominators
    def __rtruediv__(s,o):
        assert s.e==0; return Dg(Fr(0))
    def __pow__(s,n): return Dg(s.e*n)
def degree_check(nm):
    pr={k:v for k,v in prims.items()}
    mx=lambda a,b:Dg(max(Dg.c(a).e,Dg.c(b).e))
    pr.update({'max':mx,'Real.exp':lambda x:Dg(Fr(0)),'min':mx,'phi':lambda x:Dg(Fr(0))})
    F=leanx.Ev(L,lambda q:Dg(Fr(0)),pr,lambda x:Dg(Dg.c(x).e/2),mx,mx,None,cmp_unsup,None)
    one=Dg(Fr(1));z=Dg(Fr(0))
    x=Rec(A=z,B=z,D4=one,V0=z,V2=z,V4=one)
    N=F[NS+'Cells.normsOfVState'](x)
    P=F[NS+'EIS.supsV'](F[NS+'EIS.eiC'],N); R=F[NS+'E02S.ssetSup'](F[NS+'E02S.e02C'],F[NS+'EIS.eiC'],N)
    return F[NS+'Cells.'+nm](Dg(Fr(0)),N,P,R).e if nm=='totS_H' else F[NS+'Cells.'+nm](Dg(Fr(0)),N).e

def has_minus(name,seen):
    """Lean text of `name` (recursively) contains no subtraction/negation, so totS_H is a nonnegative-coefficient expression."""
    if name in seen: return []
    seen.add(name); D=L.d[name]; bad=[]
    def w(e):
        if isinstance(e,tuple):
            if e and e[0] in('-','neg'): bad.append((name,str(e)[:80]))
            if e and e[0]=='id':
                n=e[1]
                if n.split('.')[0] in D.params: return
                c=L.resolve(n,D.ns,D.opens)
                if c and not isinstance(L.d[c],tuple) and L.d[c].kind!='Prop': bad.extend(has_minus(c,seen))
                return
            for x in e: w(x)
        elif isinstance(e,list):
            for x in e: w(x)
    w(D.body); return bad

LY={'A':A(1),'B':E[NS+'Cells.epsQ'],'V0':E[NS+'Cells.muQ'],'V2':E[NS+'Cells.muQ']*E[NS+'Cells.epsIQ'],'D4':A(0),'V4':A(0)}
_l=E[NS+'Cells.lyap'](Rec(**{n:Po({(n,):arb(1)}) for n in SIX}))
for k,v in _l.d.items():
    assert len(k)==2 and k[0]==k[1] and (v-LY[k[0]]).contains(0) and float((v-LY[k[0]]).rad())<1e-30,(k,v)
EPS=LY['B']; ME=LY['V2']; MU=LY['V0']
SC=lambda hi:{'A':up(hi).sqrt(),'B':(up(hi)/EPS).sqrt(),'V0':(up(hi)/MU).sqrt(),'V2':(up(hi)/ME).sqrt(),'D4':(up(hi)/EPS).sqrt(),'V4':(up(hi)/ME).sqrt()}
TANG=[('W1','A','B','c1'),('W3','B','D4','c1'),('V1','V0','V2','C1W'),('V3','V2','V4','C1W')]
IX={n:i for i,n in enumerate(SIX)}

def frozen(aup,box,mode,extra=None):
    """box: dict name->(lo,hi) arb physical. Returns quad dict over NAMES (deg<=2 polys) of  H + L - NEG (mode 'tot'),
    or the HJW combinations."""
    ub=Rec(**{n:box[n][1] for n in SIX})
    Nu=E[NS+'Cells.normsOfVState'](ub)
    P=E[NS+'EIS.supsV'](eiC,Nu); R=E[NS+'E02S.ssetSup'](e02C,eiC,Nu)
    UB.clear(); UB.update({n:getattr(Nu,n) for n in NAMES})
    H=E[NS+'Cells.totS_H'](aup,NP,P,R)
    if mode=='tot':
        pos=H+E[NS+'Cells.totS_L'](aup,NP); neg=E[NS+'Cells.totS_NEG'](NP)
    elif mode=='hpart':
        pos=H; neg=(1-E[NS+'HJW.deltaH'])*E[NS+'HJW.negTh'](NP)
    elif mode=='rad':      # H + L against the D4,V4 part of NEG only (outer region)
        pos=H+E[NS+'Cells.totS_L'](aup,NP)
        neg=Po({k:v for k,v in Po.c(E[NS+'Cells.totS_NEG'](NP)).d.items() if set(k)<={'D4','V4'}})
    elif mode=='hH':       # radial test: hH - (1-delta)(1-theta)/2 * rad2
        pos=H; neg=(1-E[NS+'HJW.deltaH'])*(1-E[NS+'HJW.thetaH'])/2*E[NS+'HJWN.rad2'](NP)
    un={n:getattr(Nu,n) for n in NAMES}
    q={}
    for m,c in Po.c(pos).d.items():
        c=up(c)
        if not c>=0: raise RuntimeError(('neg coef',m,c))
        m=list(m)
        while len(m)>2:   # drop the factor with the smallest upper bound relative to its scale
            j=min(range(len(m)),key=lambda i:float(un[m[i]])); c=c*un[m[j]]; m.pop(j)
        k=tuple(m); c=up(c); q[k]=up(q[k]+c) if k in q else c
    return q,Po.c(neg).d,{n:float(un[n]) for n in NAMES}

def tangent_sub(q,th):
    """replace W1,W3,V1,V3 by linear upper bounds; th dict; returns quad dict over SIX (upper bounds of coefs)."""
    lin={n:{n:arb(1)} for n in SIX}
    for (w,a,b,c),t in zip(TANG,th):
        t=A(Fr(t)); cc=getattr(eiC,c)
        lin[w]={a:up((t+cc/t)/2),b:up(1/(2*t))}
    r={}
    for m,c in q.items():
        if len(m)==0: r[()]=r.get((),arb(0))+c; continue
        if len(m)==1:
            for a,x in lin[m[0]].items(): r[(a,)]=r.get((a,),arb(0))+c*x
        else:
            for a,x in lin[m[0]].items():
                for b,y in lin[m[1]].items():
                    k=tuple(sorted((a,b))); r[k]=r.get(k,arb(0))+c*x*y
    return r

def negdef(M,n):
    """interval LDL^T: -M positive definite?"""
    a=[[-M[i][j] for j in range(n)] for i in range(n)]
    for k in range(n):
        if not a[k][k]>0: return False
        for i in range(k+1,n):
            f=a[i][k]/a[k][k]
            for j in range(i,n):
                a[i][j]=a[i][j]-f*a[k][j]
            for j in range(k+1,i): a[i][j]=a[j][i]
    return True

from scipy.optimize import minimize
SEV=SIX+['1']
def build(q,neg,sc,hi):
    """float pieces: scaled quad monomials list (i,j,c) over NAMES+1 for the optimiser"""
    s={n:float(sc[n]) for n in SIX}; h=float(hi)
    return s,h
def float_matrix(q,neg,p,box,sc,lo,hi,U,F0,lyapmul=True):
    pass
class Node:
    """one box: float optimisation of (theta, multipliers) and an arb verdict."""
    def __init__(N,q,neg,box,sc,lo,hi,U,const,const0=None):
        # inequality to prove on the box:  q(x) - neg(x) + const - U*lyap(x) <= 0
        N.q=q;N.neg=neg;N.box=box;N.sc=sc;N.lo=lo;N.hi=hi;N.U=U;N.const=const
        s=N.s=np.array([float(sc[n]) for n in SIX]+[1.0]); h=N.h=float(hi)
        N.Q={k:float(v)/h for k,v in q.items()}
        N.base=np.zeros((7,7))
        for k,v in neg.items():
            i=IX[k[0]]; N.base[i,i]-=float(v)*s[i]**2/h
        for n in SIX:
            i=IX[n]; N.base[i,i]-=float(U)*float(LY[n])*s[i]**2/h
        N.base[6,6]=float(const)/h
        N.ly=np.array([float(LY[n])*s[IX[n]]**2/h for n in SIX])
        N.l=np.array([float(box[n][0]) for n in SIX])/s[:6]; N.u=np.array([float(box[n][1]) for n in SIX])/s[:6]
        N.lr=float(lo)/h
        N.cc=[float(getattr(eiC,t[3])) for t in TANG]
        # assemble tensors: for speed, list by structure
        N.terms=[(k,v) for k,v in N.Q.items()]
    def lin(N,th):
        v={n:np.eye(7)[IX[n]]*N.s[IX[n]] for n in SIX}; d={}
        for (w,a,b,c),t,cc in zip(TANG,th,N.cc):
            r=np.zeros(7); g=np.zeros(7)
            r[IX[a]]=(t+cc/t)/2*N.s[IX[a]]; r[IX[b]]=1/(2*t)*N.s[IX[b]]
            g[IX[a]]=(t-cc/t)/2*N.s[IX[a]]; g[IX[b]]=-1/(2*t)*N.s[IX[b]]   # d/dlog t
            v[w]=r; d[w]=g
        v['1']=np.eye(7)[6]
        return v,d
    def f(N,p,grad=True):
        th=np.exp(p[:4]); v,d=N.lin(th)
        M=N.base.copy(); ALL=NAMES+['1']
        V=np.array([v[n] for n in ALL])            # 11x7
        if not hasattr(N,'C'):
            C=np.zeros((11,11)); ix={n:i for i,n in enumerate(ALL)}
            for k,c in N.terms:
                k=tuple(k)+('1',)*(2-len(k)); i,j=ix[k[0]],ix[k[1]]
                C[i,j]+=c/2; C[j,i]+=c/2
            N.C=C;N.ix=ix
        M=M+V.T@N.C@V
        m1,m2=p[4],p[5]; lam=p[6:12]
        for i in range(6): M[i,i]+=(m1-m2)*N.ly[i]-lam[i]; M[i,6]+=lam[i]*(N.l[i]+N.u[i])/2; M[6,i]=M[i,6]
        M[6,6]+=-m1*N.lr+m2-np.dot(lam,N.l*N.u)
        w,X=np.linalg.eigh(M); x=np.abs(X[:,-1]); e=w[-1]
        g=np.zeros(12); y=N.C@(V@x)
        for a,(t,_,_,_) in enumerate(TANG): g[a]=2*y[N.ix[t]]*np.dot(d[t],x)
        ly=np.dot(N.ly,x[:6]**2); g[4]=ly-N.lr*x[6]**2; g[5]=x[6]**2-ly
        g[6:]=-x[:6]**2+(N.l+N.u)*x[:6]*x[6]-N.l*N.u*x[6]**2
        N.M=M; N.x=x
        return e,g
    def optimise(N,p0=None,it=200,early=-1e-7):
        if p0 is None:
            um=(N.l+N.u)/2+1e-9; r=[um[IX[b]]*N.s[IX[b]]/(um[IX[a]]*N.s[IX[a]]) for _,a,b,_ in TANG]
            p0=np.array([0.5*np.log(max(q,1e-6)+c) for q,c in zip(r,N.cc)]+[0,0]+[0]*6)
        best=[1e9,p0]
        def F(p):
            e,g=N.f(p)
            if e<best[0]: best[0]=e;best[1]=p.copy()
            if e<early: raise StopIteration
            return e,g
        bd=[(-12,12)]*4+[(0,None)]*8
        try:
            for k in range(3):
                b0=best[0]; minimize(F,best[1],jac=True,method='L-BFGS-B',bounds=bd,options={'maxiter':it})
                if best[0]>b0-1e-6*abs(b0): break
        except StopIteration: pass
        N.p=best[1];N.val=best[0]; return best[0]
    def certify(N):
        p=N.p; th=[Fr(float(np.exp(z))) for z in p[:4]]; r=tangent_sub(N.q,th)
        m1,m2=A(Fr(float(p[4]))),A(Fr(float(p[5]))); lam=[A(Fr(float(z))) for z in p[6:12]]
        s=[arb(fmpq(*float(z).as_integer_ratio())) for z in N.s]; h=arb(fmpq(*N.h.as_integer_ratio()))   # scaling constants (any positive numbers)
        M=[[arb(0)]*7 for _ in range(7)]
        def add(i,j,c):
            if i==j: M[i][i]=M[i][i]+c
            else: M[i][j]=M[i][j]+c/2; M[j][i]=M[i][j]
        for k,c in r.items():
            ii=[IX[a] for a in k]+[6]*(2-len(k)); add(ii[0],ii[1],c*s[ii[0]]*s[ii[1]]/h)
        for k,c in N.neg.items():
            ii=[IX[a] for a in k]; assert len(ii)==2 and ii[0]==ii[1]; add(ii[0],ii[0],-A(c)*s[ii[0]]**2/h)
        for n in SIX:
            i=IX[n]; add(i,i,(m1-m2-A(N.U))*LY[n]*s[i]**2/h)
            lo,hi=N.box[n]; add(i,i,-lam[i]); add(i,6,lam[i]*(lo+hi)/s[i]); add(6,6,-lam[i]*lo*hi/s[i]**2)
        add(6,6,A(N.const)/h-m1*A(N.lo)/h+m2*A(N.hi)/h)
        N.metz=all(not (M[i][j]<0) for i in range(7) for j in range(7) if i!=j)
        return negdef(M,7)

def prove(aup,lo,hi,U,const,mode='tot',cap=16,maxn=4000,verbose=False,early=-1e-7,roots=None):
    """prove  (mode expression)(a,x) + const <= U*lyap(x) for 0<=a<=aup, x>=0, lo<=lyap<=hi, with D4,V4 <= cap*scale."""
    sc=SC(hi); root={n:(arb(0),up(sc[n]*(cap if n in('D4','V4') else 1))) for n in SIX}
    st=[(dict(root,**{k:(up(sc[k])*A(Fr(l)),up(sc[k])*A(Fr(h))) for k,(l,h) in r.items()}),None) for r in (roots or [{}])]; nn=0; leaves=0; und=[]
    while st:
        box,p=st.pop(); nn+=1
        # quick infeasibility
        if sum((LY[n]*box[n][0]**2 for n in SIX),arb(0))>A(hi): continue
        if sum((LY[n]*box[n][1]**2 for n in SIX),arb(0))<A(lo): continue
        q,neg,un=frozen(aup,box,mode)
        N=Node(q,neg,box,sc,lo,hi,U,const); v=N.optimise(None,early=early)
        if v<0 and N.certify(): leaves+=1; continue
        if nn>maxn: und.append(({n:(float(a),float(b)) for n,(a,b) in box.items()},v)); break
        # choose split: try upper-corner shrink in float
        bestv=None
        for n in SIX:
            lo_,hi_=box[n]
            if float(hi_)/float(sc[n])<1e-4: continue
            b2=dict(box); mid=arb((lo_+hi_).mid()/2) if float(lo_)>0 or float(hi_)/float(sc[n])<0.02 else arb((hi_/4).mid()); b2[n]=(lo_,mid)
            b3=dict(box); b3[n]=(mid,hi_)
            vs=[]
            for b in (b2,b3):
                q2,neg2,_=frozen(aup,b,mode); M=Node(q2,neg2,b,sc,lo,hi,U,const); vs.append(M.optimise(N.p,it=25,early=early))
            sco=max(vs[0],0)+max(vs[1],0) 
            if bestv is None or sco<bestv[0]: bestv=(sco,b2,b3,n,vs)
        if verbose and nn%20==1: print(nn,len(st),leaves,'v',v,'split',bestv[3],bestv[4],{n:(round(float(a/sc[n]),4),round(float(b/sc[n]),4)) for n,(a,b) in box.items()},flush=True)
        st.append((bestv[1],N.p)); st.append((bestv[2],N.p))
    return dict(ok=not und and not st,nodes=nn,leaves=leaves,und=und)

def cell_full(aup,lo,hi,U,F0,cap=256,**kw):
    """MarchCellBound / AnchorBound for all x>=0"""
    a=prove(aup,lo,hi,U,F0,cap=cap,**kw)
    R=cap
    b=prove(aup,lo,hi,A(0),A(F0)+abs(A(U))*A(hi),mode='rad',cap=cap,roots=[{'D4':(R,R),'V4':(0,R)},{'D4':(0,R),'V4':(R,R)}],**kw)
    return a,b
if __name__=='__main__':
    out={'group':'CellsCert+HJWCertN','rows':[]}; t0=time.time()
    out['degree_H']=str(degree_check('totS_H')); out['degree_L']=str(degree_check('totS_L'))
    assert degree_check('totS_H')<=2 and degree_check('totS_L')<=2
    assert not has_minus(NS+'Cells.totS_H',set()) and not has_minus(NS+'Cells.totS_L',set())
    def row(field,ok,own,lit,**k):
        r=dict(field=field,own=own,lean=lit,status='PASS' if ok else 'UNDECIDED',**k); out['rows'].append(r); print(r,round(time.time()-t0,1),flush=True)
    def sharp(fn,U,scale):
        """largest slack s (absolute in rate) such that the bound U-s is still proved: information only"""
        s=0
        for k in (2e-4,4e-4,5e-4):
            if fn(U-A(Fr(k)))['ok']: s=k
            else: break
        return s
    for tb in ('A15',)+(('A125',) if '--all' in sys.argv else ()):
        T=E[NS+f'Cells.{tb}.table']
        for i,s in enumerate(T.steps):
            c=s.cell; a,b=cell_full(c.aup,c.lo,c.hi,c.U,T.F0)
            sl=sharp(lambda u:prove(c.aup,c.lo,c.hi,u,T.F0,maxn=150),A(c.U),1) if a['ok'] else None
            row(f'CellsCert {tb} march[{i}] MarchCellBound',a['ok'] and b['ok'],f'proved also at U-{sl}',float(c.U),nodes=a['nodes'],outer_nodes=b['nodes'])
        t=T.tail; a,b=cell_full(t.astar,t.lo,t.hi,t.Us,A(0))
        sl=sharp(lambda u:prove(t.astar,t.lo,t.hi,u,A(0),maxn=150),A(t.Us),1) if a['ok'] else None
        row(f'CellsCert {tb} AnchorBound',a['ok'] and b['ok'],f'proved also at Us-{sl}',float(t.Us),nodes=a['nodes'],outer_nodes=b['nodes'])
    for nm in ('U','T'):
        c=E[NS+f'HJWN.cell{nm}Q']; r1=amax(c.r1,0); q=Fr(c.qs) if isinstance(c.qs,(int,Fr)) else Fr(256)
        assert (A(c.qs)-A(q)).contains(0)
        assert (E[NS+'HJWN.HJWCellQ.Q2'](c)/A(c.hi)-A(q)**2).contains(0)
        def bx(r): return prove(c.aup,c.hi,c.hi,A(0),-amax(r,0)*A(c.hi),mode='hpart',cap=int(q))
        a=bx(A(c.r1)); s=0
        if a['ok'] and A(c.r1)>0:
            for k in (2e-4,4e-4,5e-4):
                if bx(A(c.r1)-A(Fr(k)))['ok']: s=k
                else: break
        row(f'HJWCertN {"march" if nm=="U" else "anchor"}Box',a['ok'],f'proved also at r1-{s}',float(r1),nodes=a['nodes'])
        l=Fr(181,256)*q    # 181/256 < 1/sqrt2, so {rad2=Q2} is covered by the two faces
        assert 2*l*l<=q*q
        a=prove(c.aup,c.hi,c.hi,A(0),A(0),mode='hH',cap=int(q),roots=[{'D4':(l,q),'V4':(0,q)},{'D4':(0,q),'V4':(l,q)}])
        row(f'HJWCertN {"march" if nm=="U" else "anchor"}Rad',a['ok'],'proved',None,nodes=a['nodes'])
    out['args']=dict(argv=sys.argv,env={'prec':ctx.prec},inputs={f:hashlib.sha256(open(leanx.ROOT+f,'rb').read()).hexdigest() for f in L.files})
    out['seconds']=time.time()-t0; import chk; out['versions']=chk._versions()
    json.dump(out,open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','out','cells.json'),'w'),indent=1)
