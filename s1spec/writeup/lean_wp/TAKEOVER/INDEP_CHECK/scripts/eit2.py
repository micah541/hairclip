"""NumEIT (BU1 S) eiC, integral clauses: C0Hb C0P NP3 NH2 NP12 NAB FN FNW FNWd and the envelopes hd_A0 hd_B0 hd_EA1."""
import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from bx import *
import eit
from ad import TP
EG=mkE(leanx.Lean().load('GraphOpDefs.lean')); G='CWFlow.Hairclip.GraphOp.'
Fgr=EG.get(G+'Fgr'); gA1=EG.get(G+'A1'); gB1=EG.get(G+'B1'); gc0=EG.get(G+'c0')
C=eit.C
R=None
FULL=grid(Fr(41,4),60,1/16)
def djet(f,x,J):
    """[f, f', ..., f^(J-1)] as series of the same order as x (or values)"""
    ss=isinstance(x,arb_series); n=x.prec if ss else 1; s=f(arb_series([const(x),1],n+J-1)); o=[]
    for j in range(J):
        c=[s[i+j]*(math.factorial(i+j)//math.factorial(i)) for i in range(n)]; o.append(arb_series(c,n) if ss else c[0])
    return o
def aTP(x,N,ball,J=5):
    """u0^(j) = alpha psi^(j)+alpha^2 h^(j) as polynomials in t, alpha = ball + t, truncated at degree N"""
    P=djet(psi3,x,J); H=djet(h2,x,J); z=P[0]*0; al=ball
    return [TP([p_*al+h_*(al*al),p_+h_*(2*al),h_]+[z]*(N-2)) for p_,h_ in zip(P,H)]
def coefs(fun,x,N,A):
    """alpha-Taylor coefficients c_0..c_N at 0 and the Lagrange coefficient c_{N+1}(|alpha|<=A)"""
    a=fun(aTP(x,N,arb(0)),x).c; b=fun(aTP(x,N+1,arb(0,A)),x).c[N+1]; return a,b
def cst(x,N): return None
def PhiTP(u,x):
    n=len(u[0].c); kk,mm,pp,qq=k(x),m(x),p(x),q(x); z=u[0].c[0]*0; K=lambda v:TP([v+z]+[z]*(n-1))
    F=Fgr(K(kk),K(mm),K(pp),K(qq),*u)
    # lamt(alpha psi+2 alpha^2 h): alpha = ball + t
    return F
def A1TP(u,x): n=len(u[0].c); z=u[0].c[0]*0; K=lambda v:TP([v+z]+[z]*(n-1)); return gA1(K(k(x)),K(q(x)),u[0],u[1])
def B1TP(u,x): n=len(u[0].c); z=u[0].c[0]*0; K=lambda v:TP([v+z]+[z]*(n-1)); return gB1(K(k(x)),K(cosTh(x)),u[0],u[1])
def dser(s):
    """derivative of a series (loses one order)"""
    return arb_series([s[i+1]*(i+1) for i in range(s.prec-1)],s.prec-1)
def up1(x): return arb_series([x[0],1],x.prec+1)
lam=Q(LAMT)
def phi_coefs(x,N,A):
    a,b=coefs(PhiTP,x,N,A); a=list(a); a[1]=a[1]-psi3(x)*lam; a[2]=a[2]-h2(x)*(2*lam); return a,b
def ssq(z):
    """sqrt of a nonnegative quantity known by the enclosure z"""
    if bool(z>0): return z.sqrt()
    return arb(0).union(arb(z.upper()).max(arb(0)).sqrt())
def norms(fn,cells,wt,nc,n=8):
    Z=[arb(0)]*nc
    for a,b in cells: Z=[u+v for u,v in zip(Z,tint(lambda x:[wt(x)*g*g for g in fn(x)],a,b,n))]
    return [ssq(z) for z in Z]
def ipoly(nm,fn,cells,wt,A,lits,n=8):
    """||f(alpha)|| <= l0|a|+l1 a^2+l2|a|^3 by Minkowski from the alpha-Taylor coefficients"""
    Z=norms(fn,cells,wt,5,n)   # c0(must be 0),c1,c2,c3,c4(ball)
    r=[Z[1],Z[2],Z[3]+Z[4]*A]
    for pt in (1,5,12,20):
        c0=const(fn(ser(arb(pt)+arb(1)/7,2))[0]) ; assert bool(abs(Q(c0))<arb('1e-40')),(pt,c0)
    print('  Taylor norms',[float(z) for z in Z],flush=True)
    for i,(v,l) in enumerate(zip(r,lits)): R.row('NumEIT.%s%d (|alpha|^%d part)'%(nm,i,i+1),v.lower(),v.upper(),l,status=None if bool(v<=Q(l)) else 'UNDECIDED')
    # joint test: polynomial difference over |alpha|<=A
    ok=True; am=Q(A); 
    d=[Q(l)-v for l,v in zip(lits,r)]
    # g(a)=d0+d1 a+d2 a^2 >=0 on [0,A]
    st=[(arb(0),am)]
    while st and ok:
        a,b=st.pop(); h=hull(a,b); g=d[0]+d[1]*h+d[2]*h*h
        if bool(g>=0): continue
        if float(b-a)<1e-9: ok=False; break
        st+=[(a,(a+b)/2),((a+b)/2,b)]
    R.row('NumEIT.%s'%nm,None,None,None,status='PASS' if ok else 'UNDECIDED',note='joint polynomial inequality on |alpha|<=2.5e-4; alpha^0 coefficient = F(0) = 0 (checked at points)')
def rep():
    global R; R=Rep('eit2')
def ints():
    S2=lambda a:pw(a,2)
    def ii(nm,terms,cells,lit,n=8):
        v=arb(0)
        for a,b in cells: v=v+sum(tint(lambda x:[t(x) for t in terms],a,b,n),arb(0))
        v=v.sqrt(); R.row('NumEIT.'+nm,v.lower(),v.upper(),lit)
    c0x=lambda x:gc0(k(x),m(x),p(x)); dc0=D_(c0x)
    ii('C0P',[lambda x:wW(x)*S2(zeta(x)*dc0(x))],FULL,C.C0P); ii('NP3',[lambda x:wW(x)*S2(zeta(x)*D_(psi3)(x))],FULL,C.NP3); ii('NH2',[lambda x:wW(x)*S2(zeta(x)*D_(h2)(x))],FULL,C.NH2)
    ii('NP12',[lambda x:wW(x)*S2(zeta(x)*D_(p)(x)),lambda x:wW(x)*S2(zeta(x)*D_(sinTh)(x))],FULL,C.NP12)
    Ph=Cum(lambda x:1/wW(x),Fr(65,4),57); P34=Ph(Q(Fr(137,4)))
    ii('C0Hb',[lambda x:wW(x)*S2(dc0(x))*(Ph(x)-P34)],grid(Fr(137,4),57,1/8),C.C0Hb)
    return Ph
def fnn():
    # NAB: f(alpha)=c1 a+c2 a^2+..., |a|<=1e-3 ; bound over alpha cells of ||f/a||
    A=arb(1)/1000
    def fab(x):
        X=up1(x); o=[]
        for T in (A1TP,B1TP):
            a,b=coefs(T,X,3,A); cs=a[1:]+[b]
            o+=[zeta(x)*dser(c) for c in cs]
        return o
    Z=arb(0); W=[arb(0)]*4
    wz=lambda x:wW(x)
    # Gram of (c1,c2) kept exactly, the rest by Minkowski
    G11=G12=G22=T3=T4=arb(0)
    for a,b in FULL:
        def f(x):
            o=fab(x); w=wW(x); r=[]
            r.append(w*(o[0]*o[0]+o[4]*o[4])); r.append(w*(o[0]*o[1]+o[4]*o[5])); r.append(w*(o[1]*o[1]+o[5]*o[5])); r.append(w*(o[2]*o[2]+o[6]*o[6])); r.append(w*(o[3]*o[3]+o[7]*o[7])); return r
        r=tint(f,a,b,8); G11+=r[0];G12+=r[1];G22+=r[2];T3+=r[3];T4+=r[4]
    v=(G11+2*A*abs(G12)+A*A*G22).sqrt()+A*A*T3.sqrt()+A*A*A*T4.sqrt(); lo=(G11+2*A*abs(G12)+A*A*G22).sqrt()-A*A*T3.sqrt()-A*A*A*T4.sqrt()
    R.row('NumEIT.NAB',lo.lower(),v.upper(),C.NAB,note='value at |alpha|=1e-3')
    A=Fr(1,4000)
    ipoly('FNW',lambda x:(lambda ab:list(ab[0])+[ab[1]])(phi_coefs(x,3,Q(A))),FULL,wW,Q(A),(C.FNW0,C.FNW1,C.FNW2))
    ipoly('FNWd',lambda x:(lambda ab:[zeta(x)*dser(c) for c in list(ab[0])+[ab[1]]])(phi_coefs(up1(x),3,Q(A))),FULL,wW,Q(A),(C.FNWd0,C.FNWd1,C.FNWd2))
    IN=grid(0,xChi0,1/16)+grid(xChi0,xChi1,1/16)
    ipoly('FN',lambda x:(lambda ab:[chi(x)*c for c in list(ab[0])+[ab[1]]])(phi_coefs(x,3,Q(A))),IN,rho,Q(A),(C.FN0,C.FN1,C.C3),n=16)
def envl(Ph):
    e=eit.ex(); cells=grid(Fr(65,4),30,1/64)+grid(30,57,1/16)
    for nm,l1,l2 in (('A0','hA0','HA0'),('B0','hB0','HB0'),('EA1','hEA1','HEA1')):
        f=gen([e[nm]],SY,'eit_'+nm); I1=arb(0);I2=arb(0);top=arb(0)
        for a,b in cells:
            wb=eit.wF(a,b); x0=arb(((a+b)/2).mid()); am=Q(Fr(1,4000)); W0,W1=Q(wb[0]),Q(wb[1]); best=arb(0)
            for sa in (am,-am):
                for s0 in (W0,-W0):
                    for s1 in (W1,-W1):
                        for x_ in (arb(a.mid()),arb(b.mid())): best=best.max(abs(f(*inputs(x_,sa,s0,s1,False))[0]))
            top=top.max(best); tgt=arb((best*4).max(top/3000).upper())      # far cells: a cruder envelope is enough
            for _ in range(20):
                lo,hi=bsup(f,[(a,b)],lambda a,b:wb,tgt,both=nm!='EA1',maxn=3000)
                if hi is not None: break
                tgt=arb((tgt*2).upper())
            f2=hi if nm=='EA1' else hi*hi
            I=hull(a,b); w=tint(lambda x:wW(x),a,b,8); (a==cells[0][0] or float(a)%1==0) and print('envl',nm,float(a),float(hi),round(time.time()-R.t),flush=True); I1+=f2*w; I2+=f2*w*arb(Ph(b).upper())
        for l,I in ((l1,I1),(l2,I2)):
            v=I.sqrt(); R.row('NumEIT.hd_%s.%s'%(nm,l),None,v.upper(),getattr(C,l),status='PASS' if bool(v<=Q(getattr(C,l))) else 'UNDECIDED',note='step-function envelope f; upper bound only')
if __name__=='__main__':
    w=sys.argv[1:] or ['ints','fnn','envl']; rep()
    if 'fnn' in w: Ph=ints(); fnn()
    else: Ph=Cum(lambda x:1/wW(x),Fr(65,4),57)
    if 'envl' in w: R=Rep('eit2_envl'); envl(Ph)
