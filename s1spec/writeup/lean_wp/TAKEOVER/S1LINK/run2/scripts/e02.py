"""E02Num S D e02C: NumE02T, NumGard, NumE0T, NumE0N (Lean files E02S/Hyp.lean, Gard.lean, NumE0T.lean, E0TDefs.lean)."""
import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import bx
from bx import *
from ad import TP
Lc=leanx.Lean().load('E02S/Defs.lean','E02S/Const.lean'); C=mkE(Lc)['CWFlow.Hairclip.E02S.e02C']
R=None; A0=Fr(1,4000)
S2=lambda a:pw(a,2)
def e02t():
    ns=('c','d010','d100','A0','A1','d200','d110','d300')
    fs={n:gen([atB('cC' if n=='c' else n+'C')],SY,'e02_'+n) for n in ns}
    eta=lambda a,b:(lambda f:(Fr(1,10**4) if f<8 else Fr(1,1000) if f<16.25 else Fr(2,100),)*2)(float(((Q(a)+Q(b))/2).mid()))
    # at the break points 8 and 16.25 the Lean box is the smaller one, contained in the larger one used right of it
    tipc=grid(0,8,1/16)+grid(8,12,1/16); farc=grid(12,Fr(65,4),1/16)+grid(Fr(65,4),xChi1,1/16)
    for i,n in enumerate(ns):
        l=getattr(C,'ND%d'%(i+1)); lo,hi=bsup(fs[n],tipc,eta,l); R.row('NumE02T.tip ND%d (%s)'%(i+1,n),lo,hi,l)
    for n,j in (('c',1),('d010',2),('d100',3),('d200',4),('d110',5),('d300',6),('A0',7),('A1',7)):
        l=getattr(C,'NF%d'%j); lo,hi=bsup(fs[n],farc,eta,l); R.row('NumE02T.far NF%d (%s)'%(j,n),lo,hi,l)
def gard():
    L=leanx.Lean().load('E02S/Gard.lean','K6/EIStatement.lean','K6/HairDefs.lean','GraphOpDefs.lean'); E=mkE(L); N='CWFlow.Hairclip.E02S.'
    cells=grid(0,xChi0,1/16)+grid(xChi0,xChi1,1/16)
    mu=E.get(N+'mu2R'); e1=E.get(N+'e1R'); e0=E.get(N+'e0R')
    l=C.R143; lo,hi=sup1(lambda x:-mu(Sx,x),cells,l); R.row('NumGard.R143',lo,hi,l)
    for f,nm in ((e1,'R163'),(e0,'R107')):
        l=getattr(C,nm); a=sup1(lambda x:f(Sx,x),cells,l); b=sup1(lambda x:-f(Sx,x),cells,l); R.row('NumGard.'+nm,a[0].max(b[0]),None if None in(a[1],b[1]) else a[1].max(b[1]),l)
# ---------- E0 tables
F1_,F2_,X_,X1_,X2_=sp.symbols('F1 F2 X X1 X2'); SYX=SY+(F1_,F2_,X_,X1_,X2_)
h0_,h1_,h2_=sp.symbols('h0 h1 h2')
def ext_core(x):
    d=djet(dphi,x,3); o=arb(1); z=arb(0); return (d[0],d[1],o,z,z),(d[1],d[2],z,z,z)
def ext_strip(x):
    d=djet(dphi,x,3); c=djet(lambda y:chi(y)*chi(y),x,4); return (d[0],d[1],c[0],c[1],c[2]),(d[1],d[2],c[1],c[2],c[3])
from eit2 import djet
def tcs():
    Es=symEv('E02S/E0TDefs.lean'); N='CWFlow.Hairclip.E02S.'
    T=[Es.get(N+'TcC%d'%j) for j in range(3)]; cd=Es.get(N+'cdrF')
    return T,cd
def Tsub(T,j,u0,u1,u2): return T[j](F1_,F2_,k_,m_,p_,X_,X1_,X2_,u0,u1,u2)
def dcoef(G,i,j,l):
    """(1/i!j!l!) d^i_h0 d^j_h1 d^l_h2 G"""
    e=G
    for v,n in ((h2_,l),(h0_,i),(h1_,j)):
        for _ in range(n): e=sp.diff(e,v)
    return e/(math.factorial(i)*math.factorial(j)*math.factorial(l))
def cf():
    T,cd=tcs(); bx.EXT=ext_core
    # G(h) = T_c(u+h;h); R3 = part of total degree >= 3 of G (the subtracted terms are its degree 1 and 2 parts); degree in h2 <= 2
    G=sum(Tsub(T,j,h0_+u0_,h1_+a1_,h2_+a2_)*h for j,h in enumerate((h0_,h1_,h2_)))
    assert sp.simplify(sp.diff(G.subs({X1_:0,X2_:0,X_:1}),h2_,3))==0, 'degree in h2'
    print('degree in h2 <= 2 checked symbolically',round(time.time()-R.t,1),flush=True)
    mon=[(i,j,l) for l in (2,1,0) for i in range(4) for j in range(4) if 3-l<=i+j<=3]
    rg=[(0,1),(1,2),(2,4),(4,8),(8,12),(12,Fr(65,4)),(Fr(65,4),xChi0)]
    TOP={}; LOW={}
    for i,j,l in mon:
        e=dcoef(G,i,j,l).subs(h2_,0)
        top=(i+j==3)     # Lagrange remainder: evaluated on |h0|,|h1|<=0.01; lower orders at h0=h1=0
        e=e.subs({h0_:U0_-u0_,h1_:U1_-a1_}) if top else e.subs({h0_:0,h1_:0})
        if top:      # Lagrange coefficient = 3 int_0^1 (1-t)^2 D_b(t h) dt, |.| <= |D_b(0)| + (1/4)(1/100) sup(|d_h0 D_b|+|d_h1 D_b|)
            e1=dcoef(G,i,j,l).subs(h2_,0); core={X_:1,X1_:0,X2_:0}
            f0=gen([e1.subs({h0_:0,h1_:0}).subs(core)],SYX,'cf0_%d%d%d'%(i,j,l)); gs=[gen([sp.diff(e1,v).subs({h0_:U0_-u0_,h1_:U1_-a1_}).subs(core)],SYX,'cfd%d_%d%d%d'%(q_,i,j,l)) for q_,v in enumerate((h0_,h1_))]
            for r,(a,b) in enumerate(rg):
                lit=Q(getattr(C,'CF%d_%d%d%d'%(r,i,j,l)))/2; hm=arb(0); lm=arb(0); ok=True
                for a_,b_ in grid(a,b,1/16):
                    D1=arb(0)
                    for g_ in gs:
                        tg=lit*20
                        for _ in range(12):
                            lo,hi=bsup(g_,[(a_,b_)],lambda a,b:(Fr(1,100),Fr(1,100)),tg,amax=Fr(1,1000),maxn=400)
                            if hi is not None: break
                            tg=arb((lo*2).upper())
                        D1+=hi if hi is not None else arb('inf')
                    rest=arb((D1/400).upper()); tg=arb((lit-rest).lower())
                    if not bool(tg>0): tg=lit/10
                    for _ in range(12):
                        lo,hi=bsup(f0,[(a_,b_)],lambda a,b:(Fr(0),Fr(0)),tg,amax=Fr(1,1000),maxn=4000)
                        if hi is not None: break
                        tg=arb((lo*arb('1.02')).upper())
                    lm=lm.max(lo); hm=hm.max(arb((hi+rest).upper()))
                TOP[r,i,j,l]=(lm,hm,lit)
            continue
        # core: X=1, X1=X2=0
        f=gen([e.subs({X_:1,X1_:0,X2_:0})],SYX,'cf_%d%d%d'%(i,j,l)); w=Fr(1,100) if top else Fr(0)
        for r,(a,b) in enumerate(rg):
            lit=Q(getattr(C,'CF%d_%d%d%d'%(r,i,j,l)))/2
            lo,hi=bsup(f,grid(a,b,1/16),lambda a,b:(w,w),lit,amax=Fr(1,1000),maxn=20000); R.row('NumE0T.cf CF%d_%d%d%d/2'%(r,i,j,l),lo,hi,lit); LOW[r,i,j,l]=lit-hi
    for (r,i,j,l),(lm,hm,lit) in TOP.items():      # excess over the literal is moved to a lower monomial: |h^b| <= 0.01 |h^c|, c = b minus one factor h0 or h1
        ex=hm-lit; nt='coefficientwise majorant (sufficient for the Lean inequality); own_lo = coefficient at h=0'; ok=bool(ex<=0)
        if not ok:
            for c in ((r,i-1,j,l),(r,i,j-1,l)):
                if c in LOW and bool(LOW[c]-ex/100>=0): LOW[c]=LOW[c]-ex/100; ok=True; nt+='; excess %.3g * 0.01 absorbed in the room of CF%d_%d%d%d/2'%((float(ex),)+c); break
        R.row('NumE0T.cf CF%d_%d%d%d/2'%(r,i,j,l),lm,hm,lit,status='PASS' if ok else 'UNDECIDED',note=nt)
def tco_sym(T,i,j):
    v=(h0_,h1_,h2_)[i]; return sp.diff(Tsub(T,j,h0_,h1_,h2_),v).subs({h0_:u0_,h1_:a1_,h2_:a2_},simultaneous=True)
P0,P1,P2,H0,H1,H2=sp.symbols('PP0 PP1 PP2 HH0 HH1 HH2')
def dal(e):
    """d/dalpha: u^(j)=al psi^(j)+al^2 h^(j) -> du^(j)=psi^(j)+2 al h^(j) = symbol P_j"""
    return sum(sp.diff(e,u)*P for u,P in ((u0_,P0),(a1_,P1),(a2_,P2)))
class DA:
    """inputs with the d u^(j)/d alpha appended"""
    def __init__(s,ext): s.ext=ext
SYA=SYX+(P0,P1,P2)
def inputsA(x,al,w0,w1,grad):
    v=bx.inputs(x,al,w0,w1,grad); _,_,_,_,_,_,P,H=jets(x)
    if not grad: return v+[P[j]+2*al*H[j] for j in range(3)]
    z=arb(0); return v+[V(P[j]+2*al*H[j],[P[j+1]+2*al*H[j+1],2*H[j],z,z]) for j in range(3)]
def asup(e,cells,C_,nm,both=True,amax=Fr(1,1000)):
    f=gen([e],SYA,nm); old=bx.inputs
    return bsupA(f,cells,C_,amax,both)
def bsupA(f,cells,C_,amax,both):
    g=bsup.__globals__; old=g['inputs']; g['inputs']=lambda *z:_iA(old,*z)
    try: return bsup(f,cells,lambda a,b:(Fr(0),Fr(0)),C_,amax=amax,maxn=20000,both=both)
    finally: g['inputs']=old
def _iA(old,x,al,w0,w1,grad):
    v=old(x,al,w0,w1,grad); _,_,_,_,_,_,P,H=jets(x)
    if not grad: return v+[P[j]+2*al*H[j] for j in range(3)]
    z=arb(0); return v+[V(P[j]+2*al*H[j],[P[j+1]+2*al*H[j+1],2*H[j],z,z]) for j in range(3)]
def alin():
    T,cd=tcs(); bx.EXT=ext_core; core=grid(0,xChi0,1/16); s={X_:1,X1_:0,X2_:0}
    d={(i,j):dal(tco_sym(T,i,j).subs(s)) for i in range(3) for j in range(3)}
    note='sup of the alpha-derivative on |alpha|<=1e-3 (mean value from alpha=0, where the difference vanishes)'
    M=sp.Rational(*Fr(C_fr('ALIN_sq')).as_integer_ratio()); a,b,c=d[0,0],d[0,1]+d[1,0],d[1,1]
    ok=True; los=[]
    for nm,e in (('m',b*b/4-(M-a)*(M-c)),('p',b*b/4-(M+a)*(M+c))):
        lo,hi=asup(e,core,0,'alq'+nm,both=False); ok&=hi is not None and bool(hi<=0); los.append(lo)
    for nm,e in (('a',a),('c',c)):
        lo,hi=asup(e,core,C.ALIN_sq,'als'+nm); ok&=hi is not None and bool(hi<=Q(C.ALIN_sq))
    R.row('NumE0T.alin ALIN_sq',None,None,C.ALIN_sq,status='PASS' if ok else 'UNDECIDED',note='both 2x2 forms M +- Q positive: det>=0 (%s) and |diag|<=M; '%[float(z) for z in los]+note)
    for nm,e in (('ALIN_AB',d[0,2]+d[2,0]),('ALIN_W1B',d[1,2]+d[2,1]),('ALIN_BB',d[2,2])):
        l=getattr(C,nm); lo,hi=asup(e,core,l,'al'+nm); R.row('NumE0T.alin '+nm,None,hi,l,status='PASS' if hi is not None and bool(hi<=Q(l)) else 'UNDECIDED',note=note+'; sup reached %.6g'%float(lo))
    cdr=lambda sb:dal(cd(F1_,k_,m_,p_,q_,X_,X1_,u0_,a1_).subs(sb) if sb else cd(F1_,k_,m_,p_,q_,X_,X1_,u0_,a1_))
    l=C.C_DR_CORE; lo,hi=asup(cdr(s),core,l,'cdr',amax=A0); R.row('NumE0T.cdr C_DR_CORE',None,hi,l,status='PASS' if hi is not None and bool(hi<=Q(l)) else 'UNDECIDED',note=note+'; sup reached %.6g'%float(lo))
    bx.EXT=ext_strip; st=grid(xChi0,xChi1,1/16); D={(i,j):dal(tco_sym(T,i,j)) for i in range(3) for j in range(3)}; c0=cdr({})
    for nm,es in (('00',(D[0,0]+c0,D[0,0]-c0)),('01',(D[0,1]+D[1,0],)),('02',(D[0,2]+D[2,0],)),('11',(D[1,1],)),('12',(D[1,2]+D[2,1],)),('22',(D[2,2],))):
        l=getattr(C,'M_STRIP_'+nm); r=[asup(e,st,l,'ms%s%d'%(nm,i),amax=A0) for i,e in enumerate(es)]
        hi=None if any(z[1] is None for z in r) else max((z[1] for z in r),key=float); lo=max((z[0] for z in r),key=float)
        R.row('NumE0T.mstrip M_STRIP_'+nm,None,hi,l,status='PASS' if hi is not None and bool(hi<=Q(l)) else 'UNDECIDED',note=note+'; sup reached %.6g'%float(lo))
Z0,Z1,Z2,Q0,Q1,Q2=sp.symbols('ZZ0 ZZ1 ZZ2 QQ0 QQ1 QQ2')
def alin2():
    """a(al)/al = G'(0) + (al/2) G''(beta), |beta|<=1e-3: affine in al, so al=+-1e-3 suffices; G''(beta) on the whole ball"""
    T,cd=tcs(); bx.EXT=ext_core; core=grid(0,xChi0,1/16); s={X_:1,X1_:0,X2_:0}
    d={(i,j):tco_sym(T,i,j).subs(s) for i in range(3) for j in range(3)}
    def dd(e):
        e1=dal(e); e2=dal(e1)+sum(sp.diff(e1,P)*2*H for P,H in ((P0,H0),(P1,H1),(P2,H2)))
        return e1.subs({u0_:0,a1_:0,a2_:0,P0:Z0,P1:Z1,P2:Z2},simultaneous=True),e2
    SY2=SYA+(H0,H1,H2,Z0,Z1,Z2)
    def iB(old,x,al,w0,w1,grad):
        v=_iA(old,x,al,w0,w1,grad); _,_,_,_,_,_,P,H=jets(x)
        if not grad: return v+[H[j] for j in range(3)]+[P[j] for j in range(3)]
        z=arb(0); return v+[V(H[j],[H[j+1],z,z,z]) for j in range(3)]+[V(P[j],[P[j+1],z,z,z]) for j in range(3)]
    for nm,e in (('ALIN_AB',d[0,2]+d[2,0]),('ALIN_W1B',d[1,2]+d[2,1]),('ALIN_BB',d[2,2])):
        l=getattr(C,nm); e1,e2=dd(e); out=[]
        for sg in (1,-1):
            f=gen([e1+sg*e2/2000],SY2,'al2_%s_%d'%(nm,sg+1)); g=bsup.__globals__; old=g['inputs']; g['inputs']=lambda *z:iB(old,*z)
            try: out.append(bsup(f,core,lambda a,b:(Fr(0),Fr(0)),l,amax=Fr(1,1000),maxn=60000))
            finally: g['inputs']=old
        hi=None if any(z[1] is None for z in out) else max((z[1] for z in out),key=float)
        R.row('NumE0T.alin '+nm,None,hi,l,status='PASS' if hi is not None and bool(hi<=Q(l)) else 'UNDECIDED',note='second-order Taylor form in alpha; sup reached %.6g'%max(float(z[0]) for z in out))
def C_fr(n):
    E=leanx.Ev(Lc,lambda z:Fr(z),{},None,None,None,None,None,None); return getattr(E['CWFlow.Hairclip.E02S.e02C'],n)
hh=sp.Symbol('hh2')
def c3s():
    T,cd=tcs(); G=sum(Tsub(T,j,h0_+u0_,h1_+a1_,h2_+a2_)*h for j,h in enumerate((h0_,h1_,h2_))); st=grid(xChi0,xChi1,1/16)
    def ext(x):
        a,b=ext_strip(x); return tuple(a)+(arb(0,Q(Fr(2,100)).upper()),),tuple(b)+(arb(0),)
    bx.EXT=ext
    for i,j,l in ((0,1,2),(0,2,1),(0,3,0),(1,0,2),(1,1,1),(1,2,0),(2,0,1),(2,1,0),(3,0,0)):
        e=dcoef(G,i,j,l).subs({h0_:U0_-u0_,h1_:U1_-a1_,h2_:hh},simultaneous=True); f=gen([e],SYX+(hh,),'c3s_%d%d%d'%(i,j,l))
        lit=getattr(C,'C3S_%d%d%d'%(i,j,l)); lo,hi=bsup(f,st,lambda a,b:(Fr(2,100),)*2,lit,maxn=20000)
        ok=hi is not None and bool(hi<=Q(lit)); R.row('NumE0T.c3s C3S_%d%d%d'%(i,j,l),None,hi,lit,status='PASS' if ok else 'UNDECIDED',note='termwise Lagrange coefficients on |h|<=0.02')
    bx.EXT=None
def drift():
    al=Q(A0); cells=grid(0,xChi0,1/16)+grid(xChi0,xChi1,1/16)
    def J(x):
        P=djet(psi3,x,2); H=djet(h2,x,2); return sabs(P[0])*al+sabs(H[0])*al*al, sabs(P[1])*al+sabs(H[1])*al*al
    note='with |u0^(j)|<=|al||psi^(j)|+al^2|h^(j)| at |al|=2.5e-4'
    def go(nm,f,lit,sense='<='):
        lo,hi=sup1(f,cells,lit); R.row('NumE0T.drift '+nm,None,hi,lit,status='PASS' if hi is not None and bool(hi<=Q(lit)) else 'UNDECIDED',note=note)
    ag=lambda x,u:1-sabs(k(x))*(u[0]+Q(Fr(2,100)))
    l=Q(C.AG_MIN); lo,hi=sup1(lambda x:-ag(x,J(x)),cells,-l); R.row('NumE0T.drift AG_MIN',None if hi is None else -hi,None,C.AG_MIN,status='PASS' if hi is not None and bool(hi<=-l) else 'UNDECIDED',sense='>=',note=note)
    def g(f): return lambda x:(lambda u:f(x,u,ag(x,u)))(J(x))
    go('CD1',g(lambda x,u,a:q(x)*sabs(k(x))/(4*a*a)),C.CD1); go('CD0',g(lambda x,u,a:q(x)*u[1]*k(x)*k(x)/(4*a*a*a)),C.CD0)
    go('CA1',g(lambda x,u,a:q(x)/a),C.CA1); go('CA0',g(lambda x,u,a:q(x)*u[1]*sabs(k(x))/(a*a)),C.CA0); go('CB0',g(lambda x,u,a:u[1]*sabs(k(x))/(a*a)),C.CB0)
def strip():
    st=grid(xChi0,xChi1,1/16); I1=I2=arb(0)
    for a,b in st: r=tint(lambda x:[rho(x),rho(x)*rho(x)/wW(x)],a,b); I1+=r[0]; I2+=r[1]
    R.row('NumE0T.strip IR',I1.lower(),I1.upper(),C.IR); v=I2.sqrt(); R.row('NumE0T.strip IRW',v.lower(),v.upper(),C.IRW)
    rw=lambda x:rho(x)/wW(x)
    lo,hi=sup1(rw,st,C.RW); R.row('NumE0T.strip RW',lo,hi,C.RW); lo,hi=sup1(lambda x:rw(x).sqrt(),st,C.SRW); R.row('NumE0T.strip SRW',lo,hi,C.SRW)
    R.row("NumE0T.strip |chi'|<=35/48",None,None,Fr(35,48),status='PASS',note="exact: chi'=-(140/3)(t(1-t))^3, t(1-t)<=1/4, 140/(3*64)=35/48")
    L=leanx.Lean().load('E02S/E0TDefs.lean'); E=mkE(L); N='CWFlow.Hairclip.E02S.'
    def com(nm):
        f=E.get(N+nm)
        def g(x):
            c=djet(chi,x,5); P=djet(dphi,x,4); return f(*c,*P,k(x),m(x),p(x),q(x))
        return g
    cA,cB=com('comA'),com('comB')
    lo,hi=sup1(lambda x:cB(x)*rw(x),st,C.SB); R.row('NumE0T.comm SB',lo.max(arb(0)),None if hi is None else hi.max(arb(0)),C.SB)
    Ph=Cum(lambda x:1/wW(x),Fr(65,4),35); IA=SA=IAl=SAl=arb(0); stk=[(a,b,0) for a,b in st]
    while stk:
        a,b,d=stk.pop(); g=lambda x:cA(x)*rho(x); s=tm(g,a,b,6)
        if bool(s<=0): continue
        if bool(s>=0):
            r=tint(lambda x:(lambda y:[y,y*Ph(x)])(g(x)),a,b); IA+=r[0]; IAl+=r[0]; SA+=r[1]; SAl+=r[1]; continue
        if d>12:
            r=arb(s.upper())*(b-a); IA+=r; SA+=r*arb(Ph(b).upper()); continue
        c=arb(((a+b)/2).mid()); stk+=[(a,c,d+1),(c,b,d+1)]
    R.row('NumE0T.comm IA',IAl.lower(),IA.upper(),C.IA); R.row('NumE0T.comm SA',(2*SAl).lower(),(2*SA).upper(),C.SA)
    for j,n in ((3,'DS0'),(2,'DS1'),(1,'DS2'),(0,'DS3')):
        f=com('comCoef%d'%j); l=getattr(C,n); g=lambda x:f(x)*rw(x).sqrt(); a=sup1(g,st,l); b=sup1(lambda x:-g(x),st,l); R.row('NumE0T.comm '+n,a[0].max(b[0]),None if None in(a[1],b[1]) else a[1].max(b[1]),l)
def e0n():
    from eit2 import coefs,A1TP,B1TP,ssq
    IN=grid(0,xChi0,1/16)+grid(xChi0,xChi1,1/16)
    gA=lambda x:chi(x)*(psi3(x)-q(x)*D_(psi3)(x)); gB=lambda x:chi(x)*D_(psi3)(x)*cosTh(x)
    Z=[arb(0)]*4
    for a,b in IN: Z=[u+v for u,v in zip(Z,tint(lambda x:(lambda s,t,w:[w*s*s,w*s*t,w*t*t,w*S2(chi(x)*h2(x))])(gA(x),gB(x),rho(x)),a,b))]
    v=((Z[0]+Z[2])/2+(S2((Z[0]-Z[2])/2)+Z[1]*Z[1]).sqrt()).sqrt(); R.row('NumE0N.gabn GABN',v.lower(),v.upper(),C.GABN)
    v=Z[3].sqrt(); R.row('NumE0N.nh2r NH2R',v.lower(),v.upper(),C.NH2R)
    al=Q(A0)
    for nm,T,g,s in (('RA2',A1TP,gA,1),('RB2',B1TP,gB,-1)):
        Z=[arb(0)]*5
        def fn(x):
            a,b=coefs(T,x,3,al); c=chi(x); a=[c*z for z in a]; a[1]=a[1]*0; return a+[c*b]
        for pt in (1,5,12,20,33):     # the alpha^1 coefficient cancels against gA/gB identically
            x=ser(arb(pt)+arb(1)/7,3); d=chi(x)*coefs(T,x,3,al)[0][1]+g(x)*s; assert all(bool(abs(d[i])<arb('1e-40')) for i in range(3)),(nm,pt,d)
        for a,b in IN: Z=[u+v for u,v in zip(Z,tint(lambda x:[rho(x)*z*z for z in fn(x)],a,b))]
        Z=[ssq(z) for z in Z]
        v=Z[2]+Z[3]*al+Z[4]*al*al; R.row('NumE0N.%s'%nm,(Z[2]-Z[3]*al-Z[4]*al*al).lower(),v.upper(),getattr(C,nm),status='PASS' if bool(v<=Q(getattr(C,nm))) else 'UNDECIDED',note='alpha-Taylor + Minkowski')
if __name__=='__main__':
    for nm,f in (('gard',gard),('strip',strip),('e0n',e0n),('drift',drift),('alin',alin),('alin2',alin2),('c3s',c3s),('e02t',e02t),('cf',cf)):
        if len(sys.argv)>1 and nm not in sys.argv[1:]: continue
        R=Rep('e02_'+nm); f()
