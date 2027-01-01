"""REDUX3 items 3 and 4: the rows of NumD1/NumD1L2 that used a reduction, evaluated from the Lean definitions.
 iint : I_int = 28 * int_14^700 y^(2 pExp - 2) dy by quadrature (no closed form)
 feps i: for all |alpha| <= alpha1 (both signs): int_{log 14}^{log 700} om(s) (d^i/ds^i RepsF alpha s)^2 ds with alpha an interval;
         RepsF = -(e^{-4s} Lop(slopeG V)), V = cU alpha (e^s)^pExp, slopeG V = coefA V (V'' - V') + coefB V V'^2, Lop g = g'' - 5g' + 6g, as in SA/Defs.lean, SAD1/UEq.lean, SAD1/NumD1.lean; end points are balls of log 14, log 700
 q22  : NumRamp2.q_2_2 with |.| itself (no majorant (x^2/d+d)/2)
NEG=1: literal times NEGF (default 9999/10000)."""
import sys,os; D=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,os.path.join(D,'..','..','S1FINE','scripts')); A_=sys.argv[1:]; sys.argv=sys.argv[:1]
import nd1 as N; from nd1 import *
NEG=os.environ.get('NEG'); f9=Fr(os.environ.get('NEGF','9999/10000')) if NEG else Fr(1); tx=lambda f,n:Fr(re.search(r'\b'+n+r' :.*≤ (\S+)$',strip_comments(open(ROOT+f,encoding='utf-8').read()),re.M)[1])*f9
SUF='_neg' if NEG else ''
def iint():
    R=Rep('iint'+SUF); e=Fr(5123,2500)-2; l=tx('SAD1/NumD1.lean','I_int'); n=400; g=[arb(14)*Q(Fr(50)**0) if j==0 else arb(700) if j==n else Q(Fr(float(14*50**(j/n)))) for j in range(n+1)]
    v=sum((tint(lambda y:rpow(y,e),u,w,16) for u,w in zip(g,g[1:])),arb(0))*28; R.row('NumForc.I_int',v.lower(),v.upper(),l,note='quadrature, %d cells'%n)
class Du:
    """value and alpha-derivative (automatic differentiation in alpha), components = arb_series in s"""
    __slots__=('v','d')
    def __init__(s,v,d): s.v,s.d=v,d
    def __add__(s,o): return Du(s.v+o.v,s.d+o.d) if isinstance(o,Du) else Du(s.v+o,s.d)
    __radd__=__add__
    def __neg__(s): return Du(-s.v,-s.d)
    def __sub__(s,o): return s+(-o)
    def __mul__(s,o): return Du(s.v*o.v,s.v*o.d+s.d*o.v) if isinstance(o,Du) else Du(s.v*o,s.d*o)
    __rmul__=__mul__
    def inv(s): r=1/s.v; return Du(r,-(s.d*r*r))
def DD(f,j):
    """j-th s-derivative of a Du-valued function of the identity series"""
    import math
    def g(x):
        y=f(arb_series([x[0],1],x.prec+j)); return Du(*[arb_series([c[i+j]*(math.factorial(i+j)//math.factorial(i)) for i in range(x.prec)],x.prec) for c in (y.v,y.d)])
    return g
def feps(i):
    """mean value form in alpha: on a cell [a,b] with middle c, I <= I(c) + (b-a)/2 * sup_[a,b] |dI/dalpha|"""
    i=int(i); f='SAD1/NumD1L2.lean' if i==2 else 'SAD1/NumD1.lean'; R=Rep('feps%d'%i+SUF); l=tx(f,'Feps2_%d'%i); a1=Fr(3,20000); p_=Q(Fr(5123,5000)); cU=Q(Fr(816,625)); M=60; l0,l1=arb(14).log(),arb(700).log(); pt=[l0]+[l0+(l1-l0)*j/M for j in range(1,M)]+[l1]
    def I(al):
        V=lambda s:Du(cU*al*(s*p_).exp(),cU*(s*p_).exp())                       # (e^s)^p = e^{ps}
        cA=lambda p:((1+p*p)*(1+p*p)).inv(); cB=lambda p:-3*p*((1+p*p)*(1+p*p)*(1+p*p)).inv()
        G=lambda s:(lambda v,v1,v2:cA(v)*(v2-v1)+cB(v)*(v1*v1))(V(s),DD(V,1)(s),DD(V,2)(s))
        L=lambda s:DD(G,2)(s)+(-5)*DD(G,1)(s)+6*G(s); F=lambda s:-((-4*s).exp()*L(s)); H=DD(F,i) if i else F
        def g(s): h=H(s); y=28*(-s).exp(); return [y*h.v*h.v,2*y*h.v*h.d]
        o=[arb(0),arb(0)]
        for u,w in zip(pt,pt[1:]): z=tint(g,u,w,10); o=[o[0]+z[0],o[1]+z[1]]
        return o
    lo=I(Q(a1))[0].lower(); hi=arb(0); n=0; st=[(Fr(0),a1),(-a1,Fr(0))]; bad=None; L_=Q(l)
    while st:
        a,b=st.pop(); n+=1; d=I(hull(Q(a),Q(b)))[1]; w=(I(Q((a+b)/2))[0]+abs(d)*Q((b-a)/2)).upper()
        if bool(w<=L_): hi=hi.max(arb(w)); continue
        if b-a<a1/2**40 or bool(lo>L_): bad=1; break
        m=(a+b)/2; st+=[(a,m),(m,b)]
        n%200==0 and print(n,len(st),float(a/a1),float(b/a1),flush=True)
    R.row('NumForc%s.Feps2_%d'%('2' if i==2 else '',i),lo,None if bad else hi,l,status=('FAIL' if bool(lo>L_) else 'UNDECIDED') if bad else None,note='alpha cells %d, both signs'%n)
def q22():
    N.supq=lambda f,cells,lit,n=8:sup1(f,cells,Q(lit)*Q(f9),n=8); N.ONLY=['q_2_2']; N.run('SAD1/NumD1L2.lean',N.N0+'NumD1L2','q22'+SUF)
globals()[A_[0]](*A_[1:]); print('done',flush=True)
