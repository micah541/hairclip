"""REDUX3 item 5, gate 2: same test as box5.py, but the quadratic upper form is built with the product rule that the Lean checker uses
(graded: degree 0,1,2; products of degree > 2 are cut by bounding the LEFT factor (for 1*2, 2*2) or the right one (2*1) by its sup on the box).
env LEAVES=1: store the leaves (rational data) in out/leaves.json"""
import sys,os; D=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,D)
src=open(D+'/box5.py').read(); pre,post=src.split('OUT=[]; t0=time.time()')
exec(compile(pre,'box5','exec'))
CNT=[0]
class Gr:
    __slots__=('a','b','c','n')
    def __init__(s,a,b,c,n=1): s.a,s.b,s.c,s.n=a,b,c,n
    @staticmethod
    def k(x): return x if isinstance(x,Gr) else Gr(A(x),{},{})
    def __add__(s,o):
        o=Gr.k(o); return Gr(s.a+o.a,mrg(s.b,o.b),mrg(s.c,o.c),s.n+o.n)
    __radd__=__add__
    def sb(s): return sum((v*UB[k[0]] for k,v in s.b.items()),arb(0))
    def sc(s): return sum((v*UB[k[0]]*UB[k[1]] for k,v in s.c.items()),arb(0))
    def sup(s): return up(s.a+s.sb()+s.sc())
    def __mul__(s,o):
        o=Gr.k(o); c=mrg(scl(o.c,s.a+s.sb()+s.sc()),scl(s.c,o.a+o.sb())); d={}
        for k,v in s.b.items():
            for l,w in o.b.items(): z=tuple(sorted(k+l)); d[z]=d.get(z,arb(0))+v*w
        n=(s.n if len(o.b)+len(o.c)==0 or 1 else 0)*max(1,o.n); return Gr(s.a*o.a,mrg(scl(o.b,s.a),scl(s.b,o.a)),mrg(c,d),n)
    __rmul__=lambda s,o:Gr.k(o)*s
    def __truediv__(s,o): return s*(1/A(o))
    def __pow__(s,n):
        r=s
        for _ in range(n-1): r=r*s
        return r
def mrg(a,b):
    r=dict(a)
    for k,v in b.items(): r[k]=r[k]+v if k in r else v
    return r
def scl(a,x): return {k:v*x for k,v in a.items()}
_s=C.psqrt
def psq(x): return x.sup().sqrt() if isinstance(x,Gr) else _s(x)
E2=leanx.Ev(L,A,prims,psq,amax,amin,abs,cmp_unsup,lambda a,b:A(a)**A(b)); NG=Rec(**{n:Gr(arb(0),{(n,):arb(1)},{}) for n in NAMES}); F_=C.frozen
def frozen(aup,box,mode,extra=None):
    q,neg,un=F_(aup,box,mode,extra)        # sets UB; neg as before
    ub=Rec(**{n:box[n][1] for n in SIX}); Nu=E[NS+'Cells.normsOfVState'](ub); P=E[NS+'EIS.supsV'](eiC,Nu); R=E[NS+'E02S.ssetSup'](e02C,eiC,Nu)
    H=E2[NS+'Cells.totS_H'](aup,NG,P,R)
    if mode in('tot','rad'): H=H+E2[NS+'Cells.totS_L'](aup,NG)
    q2={():H.a}; q2.update({tuple(k):v for k,v in H.b.items()})
    for k,v in H.c.items(): q2[k]=q2.get(k,arb(0))+v
    return {k:up(v) for k,v in q2.items() if not v==0},neg,un
C.frozen=frozen; globals()['frozen']=frozen
OUT=[]; t0=time.time()
exec(compile(post.replace('box5.json','box5g.json'),'box5','exec'))
