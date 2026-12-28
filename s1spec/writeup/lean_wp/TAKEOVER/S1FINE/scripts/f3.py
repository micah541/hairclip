"""Groups that involve f3: NumMod, NumModE0, NumModFF (integrals), NumSpectral without theta.
f3 := f3Of S F with F = W/rho the original solution used in steps 3 and 4 (f3orig.py), bumps included. INDEP_F3=own: F = SC*W/rho from adj.py."""
import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import bx,pickle,itertools
from bx import *
from eit2 import djet,dser
from flint import arb_mat,arb_poly
Lm=leanx.Lean().load('E02S/Defs.lean','E02S/Const.lean','ModM/Const.lean'); E_=mkE(Lm); C=E_['CWFlow.Hairclip.ModM.modC']; C2=E_['CWFlow.Hairclip.E02S.e02C']
S2=lambda a:pw(a,2)
def topw(c):
    """last (remainder) coefficients: hull with the neighbour pieces, for balls that overhang a piece"""
    t=[w[-1] for w in c]
    for i,w in enumerate(c):
        for o in t[max(i-1,0):i+2]: w[-1]=w[-1].union(o)
    return [arb_poly(w) for w in c]
class Adj:
    def __init__(s):
        d=pickle.load(open(SCR+'adj.pkl','rb')); s.lam=arb(d['lam']); op=ctx.prec; ctx.prec=300
        s.c=topw([[arb(m,r) for m,r in w] for w in d['pieces']]); ctx.prec=op; s.cache={}
    def __call__(s,x):
        ss=isinstance(x,arb_series); x0=const(x); n=x.prec if ss else 1; i=min(int(float(x0.mid())*16),len(s.c)-1); a=arb(fmpq(i,16)); m=arb(x0.mid()); key=(i,m.str(50,radius=False))
        if key not in s.cache:
            if len(s.cache)>500: s.cache.clear()
            s.cache[key]=s.c[i](arb_poly([m-a,1]))
        pz=s.cache[key]
        if x0.rad()!=0: pz=pz(arb_poly([arb(0,x0.rad()),1]))
        return arb_series([pz[j] for j in range(n)],n) if ss else pz[0]
class Orig(Adj):
    """the f3 of steps 3 and 4 (f3orig.py): F=W/rho; value returned: rho*(F-a eta1-b eta3) for x<LF, W beyond (chi=1 on [0,LF], so f3 = chi*AD/rho in both cases; SC=1)"""
    def __init__(s):
        d=pickle.load(open(SCR+os.environ.get('INDEP_ADJ','adj_A.pkl'),'rb')); s.lam=Q(d['lam']); op=ctx.prec; ctx.prec=300
        s.c=topw([[arb(m,r) for m,r in w] for w in d['pieces']]); F1,F3=[arb(*d[z]) for z in ('F1','F3')]; ctx.prec=op; s.cache={}
        T0=Q(Fr(2884857583980813,281474976710656)); assert Q(d['T0'])==T0       # Lean F3Def.T0
        c=(8-sig)/T0; s.LF=4*c; s.a=c*F1; s.b=c*c*c*F3+c*F1*Q(Fr(24,16)); base.BALLS.append(s.LF)
    def __call__(s,x):
        w=Adj.__call__(s,x)
        if not bool(arb(const(x).mid())<s.LF): return w
        u=x/s.LF; z=pw(1-u*u,4); return w-rho(x)*(s.a*4*u*z+s.b*Q(Fr(32,3))*u*u*u*z)
OWN=os.environ.get('INDEP_F3')=='own'      # own: the other admissible F (adj.py), kept as a second instance
AD=Adj() if OWN else Orig(); IN=grid(0,xChi0,1/16)+grid(xChi0,xChi1,1/16); CORE=grid(0,xChi0,1/16); STR=grid(xChi0,xChi1,1/16)
irho=lambda x:rho(x) if False else 1/rho(x)
f3u=lambda x:AD(x)/rho(x)
f1=lambda x:chi(x)*p(x); f2=lambda x:-chi(x)*sinTh(x)
g33u=sum((tint(lambda x:chi(x)*chi(x)*psi3(x)*AD(x),a,b,10) for a,b in IN),arb(0))
SC=arb(((Q(C.g33Plo)+Q(C.g33Phi))/2/g33u).mid().str(25,radius=False)) if OWN else arb(1)   # own: exact decimal; step 4: its own normalisation
f3=lambda x:chi(x)*AD(x)/rho(x)*SC
g0=lambda x:chi(x)*psi3(x)
gA=lambda x:chi(x)*(psi3(x)-q(x)*D_(psi3)(x)); gB=lambda x:chi(x)*D_(psi3)(x)*cosTh(x)
def Lad(f):
    """L^T(rho f)/rho"""
    def g(x):
        d=djet(lambda y:rho(y)*f(y),x,5); K=k(x); return (-d[4]-K*K*d[2]+(K*m(x)+q(x)/4)*d[1]+d[0]/2)/rho(x)
    return g
def Dr(f): return lambda x:D_(lambda y:rho(y)*D_(f,2)(y),2)(x)/rho(x)
lamt=Q(LAMT); r1,r2,s1,s2=Lad(f1),Lad(f2),Dr(f1),Dr(f2); _r3=Lad(f3); u3=lambda x:_r3(x)-f3(x)*lamt; cH=lambda x:chi(x)*h2(x)
FS=dict(f1=f1,f2=f2,f3=f3,g0=g0,gA=gA,gB=gB,r1=r1,r2=r2,s1=s1,s2=s2,u3=u3,cH=cH); NM=list(FS); G={}
def gram():
    P=[(a,b) for i,a in enumerate(NM) for b in NM[i:]]; T=[arb(0)]*len(P)
    for a,b in IN:
        def F(x):
            v={n:f(x) for n,f in FS.items()}; w=rho(x); return [w*v[i]*v[j] for i,j in P]
        for i,z in enumerate(tint(F,a,b,12)): T[i]+=z
    for (i,j),z in zip(P,T): G[i,j]=G[j,i]=z
def sub(names,cons):
    """Gram of the projections of names onto the orthogonal complement of cons"""
    A=arb_mat([[G[i,j] for j in cons] for i in cons]); B=arb_mat([[G[i,j] for j in names] for i in cons]); X=A.inv()*B
    return arb_mat([[G[i,j]-sum((B[l,a]*X[l,b] for l in range(len(cons))),arb(0)) for b,j in enumerate(names)] for a,i in enumerate(names)])
def pd(M):
    n=M.nrows(); L=[[None]*n for _ in range(n)]
    for i in range(n):
        for j in range(i+1):
            s=(M[i,j]+M[j,i])/2-sum((L[i][l]*L[j][l] for l in range(j)),arb(0))
            if i==j:
                if not bool(s>0): return False
                L[i][i]=s.sqrt()
            else: L[i][j]=s/L[j][j]
    return True
def fmax(Gm,K):
    """sup over v of sum K_ij <v,b_i><v,b_j>/|v|^2 (K symmetric, any sign): smallest mu with mu G^-1 - K > 0; returns [lo,hi]"""
    GKG=Gm*K*Gm; lo,hi=arb(0),arb(1); tst=lambda u:pd(Gm*u-GKG)      # congruence with G
    while not tst(hi): hi=hi*2; assert float(hi)<1e30
    a,b=0.0,float(hi)
    for _ in range(60):
        c=(a+b)/2
        if tst(arb(c)): b=c
        else: a=c
    return arb(a),arb(b)
def mem(nm,v,lo,hi):
    lo,hi=Q(lo),Q(hi); R.row(nm,v.lower(),v.upper(),hi,status='PASS' if bool(v>=lo) and bool(v<=hi) else 'FAIL' if bool(v<lo) or bool(v>hi) else 'UNDECIDED',note='Lean interval [%.12g, %.12g]'%(float(lo),float(hi)))
def absv(v): return (abs(v).lower(),abs(v).upper())
def absint(f,a,b,n=6,dep=0):
    a,b=Q(a),Q(b); v=tm(f,a,b,n); v=v[0] if isinstance(v,list) else v
    if bool(v>0) or bool(v<0): return abs(tint(f,a,b,n+2))
    if dep>=9: return arb(0).union(abs(v))*(b-a)
    c=arb(((a+b)/2).mid()); return absint(f,a,c,n,dep+1)+absint(f,c,b,n,dep+1)
def main():
    global R
    R=Rep('f3_mod'); print('own F: lam',AD.lam.str(18),'scale',SC.str(12),'g33/unscaled',g33u.str(10),flush=True); gram(); print('gram',round(time.time()-R.t),flush=True)
    N='NumMod.'
    mem(N+'m00',G['f1','f1'],C.m00lo,C.m00hi); mem(N+'m01',G['f1','f2'],C.m01lo,C.m01hi); mem(N+'m11',G['f2','f2'],C.m11lo,C.m11hi)
    R.row(N+'c0',*absv(G['f1','f3']),C.g13); R.row(N+'c1',*absv(G['f2','f3']),C.g23)
    mem(N+'r0',G['g0','f1'],C.r0lo,C.r0hi); mem(N+'r1',G['g0','f2'],C.r1lo,C.r1hi); mem(N+'g33L',G['g0','f3'],C.g33Llo,C.g33Lhi); mem(N+'g33P',G['g0','f3'],C.g33Plo,C.g33Phi)
    z=G['f3','f3'].sqrt(); R.row(N+'nf3',z.lower(),z.upper(),C.nf3); mem(N+'gA',G['gA','f3'],C.gAlo,C.gAhi); mem(N+'gB',G['gB','f3'],C.gBlo,C.gBhi)
    P=sub(['r1','r2'],['f1','f2']); mem(N+'gb G11',P[0,0],C.gp00lo,C.gp00hi); mem(N+'gb G12',P[0,1],C.gp01lo,C.gp01hi); mem(N+'gb G22',P[1,1],C.gp11lo,C.gp11hi)
    z=G['u3','u3'].sqrt(); R.row(N+'u3 / NumSpectral.u3res EPS1',z.lower(),z.upper(),C2.EPS1,note='u3 := L^T(rho f3)/rho - lamt f3 (own)')
    R.row('NumSpectral.u3res XU3',*absv(G['u3','g0']),C2.XU3)
    Sg=sub(['g0'],['f1','f2','f3']); z=Sg[0,0].sqrt(); R.row('NumSpectral.proj123',z.lower(),z.upper(),C2.N3P,note='sharp: norm of the projection of g0'); z=G['g0','g0'].sqrt(); R.row('NumSpectral.g0norm',z.lower(),z.upper(),C2.N3E2)
    a,b,c=G['f1','f1'],G['f1','f2'],G['f2','f2']; z=((a+c)/2+(S2((a-c)/2)+b*b).sqrt()).sqrt(); R.row('NumSpectral.nf12',z.lower(),z.upper(),C2.NF12)
    M=arb_mat([[a,b],[b,c]]).inv()
    def form(B1,B2,cons):
        """<v,B1>y1+<v,B2>y2 with y=M^-1(<v,r1>,<v,r2>)"""
        nm=['r1','r2',B1,B2]; Gm=sub(nm,cons); K=arb_mat(4,4)
        for i in range(2):
            for j in range(2): K[i,2+j]=M[j,i]/2; K[2+j,i]=M[j,i]/2
        return Gm,K
    Gm,K=form('s1','s2',['f1','f2']); lo,hi=fmax(Gm,-K); R.row('NumSpectral.q2lead',lo,hi,C2.MODE2,note='largest eigenvalue of the projected rank-4 form')
    lo=arb(0);hi=arb(0)
    for ca in (C.c13lo,C.c13hi):
        for cb in (C.c23lo,C.c23hi):
            for nm in NM: 
                G['a1',nm]=G[nm,'a1']=-G['gA',nm]+Q(ca)*G['g0',nm]; G['a2',nm]=G[nm,'a2']=G['gB',nm]+Q(cb)*G['g0',nm]
            G['a1','a1']=-G['gA','a1']+Q(ca)*G['g0','a1']; G['a1','a2']=G['a2','a1']=-G['gA','a2']+Q(ca)*G['g0','a2']; G['a2','a2']=G['gB','a2']+Q(cb)*G['g0','a2']
            Gm,K=form('a1','a2',['f1','f2','f3'])
            for sg in (1,-1): x,y=fmax(Gm,K*sg); lo=lo.max(x); hi=hi.max(y)
    R.row('NumModE0.qfull',lo,hi,C.Qfull,note='corners of the (c13,c23) box'); R.row('NumModE0.h2c',*absv(G['cH','f3']),C.h2chi)
def ff():
    global R; R=Rep('f3_ff'); A=Q(E_['CWFlow.Hairclip.ModM.AGL'] if 'CWFlow.Hairclip.ModM.AGL' in Lm.d else getattr(C,'AGL') if hasattr(C,'AGL') else Fr('0.983055791092600994574013384408317506313323974609375')); e=arb(1)/1000
    d1=lambda f:D_(f); J=[('f1',f1),('f2',f2),('f3',f3)]
    pcs=lambda f,cells:sum((absint(f,a,b) for a,b in cells),arb(0))
    for j,(n,f) in enumerate(J):
        # |f| G_a = sum of three/four absolute products, each integrated separately (they are the summands of the Lean integrand)
        T=lambda gs:sum((c*pcs(lambda x:rho(x)*f(x)*g(x),IN) for c,g in gs),arb(0))
        v=T(((1,psi3),(e,h2),(1/A,lambda x:q(x)*D_(psi3)(x)),(e/A,lambda x:q(x)*D_(h2)(x)))); R.row('NumModFF.e1[%d]'%j,v.lower(),v.upper(),getattr(C,'e1_%d'%j))
        v=T(((1/A,lambda x:cosTh(x)*D_(psi3)(x)),(e/A,lambda x:cosTh(x)*D_(h2)(x)))); R.row('NumModFF.e2[%d]'%j,v.lower(),v.upper(),getattr(C,'e2_%d'%j))
        for nm,g,l in (('pq1',q,'Pq1_%d'),('pc1',cosTh,'Pc1_%d')):
            v=(sum((tint(lambda x:rho(x)*S2(g(x)*f(x)),a,b,10) for a,b in CORE),arb(0))).sqrt()/A; R.row('NumModFF.%s[%d]'%(nm,j),v.lower(),v.upper(),getattr(C,l%j))
        for nm,g,l in (('isq',q,'ISq_%d'),('isc',cosTh,'ISc_%d')):
            v=pcs(lambda x:rho(x)*g(x)*f(x),STR)/A; R.row('NumModFF.%s[%d]'%(nm,j),v.lower(),v.upper(),getattr(C,l%j))
        cc=[lambda x:(lambda c:c[4]+c[1]*(q(x)/4+5*k(x)*m(x))+c[2]*k(x)*k(x))(djet(chi,x,5)),lambda x:(lambda c:4*c[3]+2*c[1]*k(x)*k(x))(djet(chi,x,5)),lambda x:6*D_(chi,2)(x),lambda x:4*D_(chi)(x)]
        for i in range(4): v=pcs(lambda x:rho(x)*f(x)*cc[i](x),STR); R.row('NumModFF.kap[%d,%d]'%(j,i),v.lower(),v.upper(),getattr(C,'kap%d_%d'%(j,i)))
        v=pcs(lambda x:rho(x)*(2*f(x)*D_(chi,2)(x)-4*D_(f)(x)*D_(chi)(x)+4*dphi(x)*f(x)*D_(chi)(x)),STR); R.row('NumModFF.kapR[%d]'%j,v.lower(),v.upper(),getattr(C,'kapR%d_2'%j))
if __name__=='__main__':
    if len(sys.argv)<2 or 'mod' in sys.argv: main()
    if len(sys.argv)<2 or 'ff' in sys.argv: ff()
