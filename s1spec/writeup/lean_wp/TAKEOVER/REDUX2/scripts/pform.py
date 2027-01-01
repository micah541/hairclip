"""Class P rows: the Lean expression itself (abs, sqrt, inverse, alpha, J, J', mt as interval variables) is evaluated; no majorant, corner or sign argument.
supP: branch and bound over an x cell and a parameter box; Taylor form in x with the parameters as balls, and the plain order-0 enclosure; smaller one counts.
Integrals for all |alpha|<=A: alpha cells, integrand with alpha as a ball.  NEG=1: every literal times 0.999 (0.9 where the room is large): rows must not pass."""
import sys,os; D=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,os.path.join(D,'..','..','S1FINE','scripts'))
from chk import *
import chk,glob,re
NEG=os.environ.get('NEG')
def ev(fn,a,b,P,n):
    o=[]
    try: h=tm(lambda x:fn(x,*P),a,b,n); o.append(h[0] if isinstance(h,arb_series) else h)
    except Exception: pass
    h=const(fn(ser(hull(a,b),1),*P)); o.append(h)
    o=[arb(z.upper()) for z in o if z.is_finite()]
    return min(o,key=float) if o else arb('inf')
mid=lambda z:arb(z.mid())
def supP(fn,cells,box,lit,n=4,maxit=400000):
    """sup of fn(x,*params) over cells x box; box: list of (lo,hi) exact rationals"""
    L=Q(lit); lo=arb('-inf'); hi=arb('-inf'); st=[(Q(a),Q(b),tuple((Q(u),Q(v)) for u,v in box)) for a,b in cells]; it=0
    while st:
        a,b,B=st.pop(); it+=1; P=[hull(u,v) for u,v in B]; h=ev(fn,a,b,P,n)
        if bool(h<=L): hi=arb(h) if not bool(hi>h) else hi; continue
        xm=mid((a+b)/2)
        for C in [[mid((u+v)/2) for u,v in B]]+([[u for u,_ in B],[v for _,v in B]] if B else []):
            v=const(fn(ser(xm,1),*[mid(c) for c in C]))
            if v.is_finite():
                v=arb(v.lower()); lo=v if not bool(lo>v) else lo
        if bool(lo>L) or it>maxit: return lo,None
        c=[float(ev(fn,a,b,[mid((u+v)/2) for u,v in B],n))]+[float(ev(fn,xm,xm,[P[i] if i==j else mid((u+v)/2) for i,(u,v) in enumerate(B)],1)) for j in range(len(B))]
        c=[-1e300 if z!=z else z for z in c]; j=max(range(len(c)),key=lambda i:c[i])
        if j==0 and float(b-a)<1e-9: hi=h; return lo,None
        if j==0: st+=[(a,xm,B),(xm,b,B)]
        else: u,v=B[j-1]; m_=mid((u+v)/2); st+=[(a,b,B[:j-1]+((u,m_),)+B[j:]),(a,b,B[:j-1]+((m_,v),)+B[j:])]
    return lo,hi
R=None
def low(l,big=False): return Q(l)*Q(Fr(9,10) if big else Fr(999,1000))*Q(Fr(os.environ.get('NEGF','1'))) if NEG else Q(l)
def row(nm,fn,cells,lit,box=(),ab=False,ge=False,big=False,n=4):
    lit=Q(lit)
    if ge: g=lambda x,*p:-fn(x,*p); l=-(lit*Q(Fr(1001,1000)) if NEG else lit)
    else: g=(lambda x,*p:sabs(fn(x,*p))) if ab else fn; l=low(lit,big)
    lo,hi=supP(g,cells,box,l,n)
    if ge: R.row(nm,None if hi is None else -hi,-lo,-l,sense='>=')
    else: R.row(nm,lo,hi,l)
def rowint(nm,F,cells,A,lit,n=8,big=False):
    """int over cells of F(x,al) <= lit for all |al|<=A: alpha cells (both signs), adaptive"""
    L=Q(low(lit,big)); st=[(Fr(0),A),(-A,Fr(0))]; hi=arb('-inf'); lo=arb('-inf'); k_=0
    I=lambda al:sum((tint(lambda x:F(x,al),a,b,n) for a,b in cells),arb(0))
    for s in (A,-A): v=arb(I(Q(s)).lower()); lo=v if not bool(lo>v) else lo
    while st:
        a,b=st.pop(); k_+=1; v=arb(I(hull(Q(a),Q(b))).upper())
        if bool(v<=L): hi=v if not bool(hi>v) else hi; continue
        if bool(lo>L) or k_>400 or not b-a>A/2**24: hi=None; break
        m_=(a+b)/2; st+=[(a,m_),(m_,b)]
    R.row(nm,lo,hi,arb(L),note='%d alpha cells'%k_)
SAF=['SA/'+os.path.basename(x) for x in glob.glob(leanx.ROOT+'SA/Const*.lean')]
def gs2():
    row('GS2Cells',lambda x:sabs(k(x))*(Q(Fr(1,10**4))+Q(Fr(1,4000))*sabs(psi3(x))+Q(Fr(1,16*10**6))*sabs(h2(x))),grid(0,8,1/32),Fr(540,10**6),big=False)
def dprof():
    L=leanx.Lean().load('Defs2Far.lean','DefsEnergy.lean',*SAF); EE=mkE(L); NS='CWFlow.Hairclip.Step3.SA.'; A=Fr(3,20000); ws=Q(EE[NS+'ws19']); cU=Q(Fr(816,625)); pE=Fr(5123,5000)
    dR=EE[NS+'dRamp'];dC=EE[NS+'dCore'];dW=EE[NS+'dWram']
    for gnm,c in (('DProfFacts',Q(Fr(22490776515,10**10))),('DProfFactsC(-sigmaTip)',-sig)):
        d=lambda al:(lambda y:al*(D_(psi3)(y+c)-rpow(y,pE)*cU)+al*al*D_(h2)(y+c))
        def th(f,j):
            for _ in range(j): f=(lambda g:(lambda y:y*D_(g)(y)))(f)
            return f
        yg=lambda a,b,h:[(u-c,v-c) for u,v in grid(a+c,b+c,h)]
        rc=yg(14-ws,28+ws,1/16); cc=yg(Q(28),Q(60),1/16)
        for reg,cells,ls in (('ramp',rc,dR),('core',cc,dC)):
            for j in range(4): row('%s.%s[%d]'%(gnm,reg,j),lambda y,al:th(d(al),j)(y),cells,ls[j],[(-A,Fr(0)),][:0]+[(-A,A)],ab=True)
        for j in range(4): rowint('%s.wnorm[%d]'%(gnm,j),lambda y,al:wW(y+c)*pw(D_(d(al),j)(y) if j else d(al)(y),2),rc,A,dW[j],8,big=j>1)
def eiw():
    import eiw as W; C=W.C; IR,ALL,T34=W.IR,W.ALL,W.T34; S2=lambda a:pw(a,2); z1=D_(zeta)
    for nm,c in (('T0',1),('T2',5)): row('NumEIW.'+nm,lambda x:(S2(dpsi(x)*q(x)/2+c*(1+k(x)*p(x))/2-1)+S2(dpsi(x)/2+c*sabs(k(x))/2)).sqrt(),ALL,getattr(C,nm))
    row('NumEIW.TC0',lambda x:(S2(q(x))+1).sqrt()*zeta(x)*sabs(z1(x))*(wW(x)/rho(x)),IR,C.TC0,big=True)
    row('NumEIW.TC2',lambda x:(S2(q(x))+1).sqrt()*sabs(z1(x))*W.sq(x),IR,C.TC2,big=True)
    row('NumEIW.Q2B',lambda x:(S2(m(x)*p(x)-S2(k(x))*q(x))+S2(-(m(x)*sinTh(x))-S2(k(x))*cosTh(x))).sqrt(),ALL,C.Q2B,big=True)
    for nm,cl in (('KAP_IR',IR),('KAP_Z1',W.Z1),('KAP',ALL)):
        t=W.L.d; row('NumEIW.'+nm,lambda x:sabs(z1(x))+dpsi(x)*zeta(x),cl,getattr(C,nm),big=True)
def drift():
    import bx,e02; C=e02.C; cells=grid(0,xChi0,1/16)+grid(xChi0,xChi1,1/16); A=Q(Fr(1,4000))
    U=lambda x,j:A*sabs(D_(psi3,j)(x) if j else psi3(x))+A*A*sabs(D_(h2,j)(x) if j else h2(x)); ag=lambda x:1-sabs(k(x))*(U(x,0)+Q(Fr(2,100))); K=lambda x:sabs(k(x)); q_=lambda x:sabs(q(x)); S2=lambda a:pw(a,2)
    row('NumE0T.drift AG_MIN',ag,cells,C.AG_MIN,ge=True)
    row('NumE0T.drift CD1',lambda x:q_(x)*K(x)/(4*S2(ag(x))),cells,C.CD1,big=True); row('NumE0T.drift CD0',lambda x:q_(x)*U(x,1)*S2(k(x))/(4*pw(ag(x),3)),cells,C.CD0,big=True)
    row('NumE0T.drift CA1',lambda x:q_(x)/ag(x),cells,C.CA1,n=6); row('NumE0T.drift CA0',lambda x:q_(x)*U(x,1)*K(x)/S2(ag(x)),cells,C.CA0,big=True); row('NumE0T.drift CB0',lambda x:U(x,1)*K(x)/S2(ag(x)),cells,C.CB0)
    st=grid(xChi0,xChi1,1/16); row('NumE0T.strip SRW',lambda x:(rho(x)/wW(x)).sqrt(),st,C.SRW,big=True); row('NumE0T.strip RW',lambda x:rho(x)/wW(x),st,C.RW,big=True)
    v=sum((tint(lambda x:rho(x)*rho(x)/wW(x),a,b) for a,b in st),arb(0)); l=low(C.IRW,True)**2; R.row('NumE0T.strip IRW^2',v.lower(),v.upper(),l)
def shell():
    import shell as W; E=W.E_; NF=W.NF; lit=W.lit; OR=W.OR; z=lambda j:(lambda x:D_(zeta,j)(x)); tc=E[NF+'FSL.t_c']; c1=E[NF+'c1F']; kU=E[NF+'FSL.t_kU']; tc,c1,kU=Q(tc),Q(c1),Q(kU)
    J=(1-tc,1+tc); Jp=(-c1,c1); one=(Fr(-1),Fr(1)); mT=lambda x:Q(Fr(1,10**6))*(sabs(q(x))+1)/(1-Q(kU)); cH=E.get(NF+'ccH') if NF+'ccH' in E.L.d else None; ff=lambda n:Q(E[NF+'FSL.'+n])
    cH=cH or (lambda S_,x:7*k(x)*m(x)+q(x)/4)
    row('FluxShellNum.G20',lambda x,a,b:E.get(NF+'pc20')(x,a,b),OR,ff('G20'),[J,Jp],ab=True); row('FluxShellNum.G21',lambda x,a:E.get(NF+'pc21')(x,a),OR,ff('G21'),[J],ab=True)
    row('FluxShellNum.G10',lambda x,a,b:E.get(NF+'pc10')(Sx,x,a,b),OR,ff('G10'),[J,Jp],ab=True)
    row('FluxShellNum.G00',lambda x,a,b,s:E.get(NF+'pc00')(Sx,x,a,b,cH(Sx,x)-s*mT(x)),OR,ff('G00'),[J,Jp,one])       # mt = s mTb(x), |s|<=1 (mTb>0): the same set of mt
    row('FluxShellNum.X0lin',lambda x,s:(1+Q(tc))*sabs(z(4)(x))+sabs((cH(Sx,x)-s*mT(x))*z(1)(x)),OR,ff('X0lin'),[one])
    for i in range(4):
        L0=E.L.d.get(NF+'coefD2')
    A=Fr(1,4000); cU=Q(Fr(816,625)); pE=Fr(5123,5000); c=-sig; dI=['8.31165e-10','2.84762e-9','1.0725e-8','4.26808e-8','1.7588e-7']; PI=['2.82572e-15','4.40497e-19','5.3376e-22']; ys=[(u-c,v-c) for u,v in OR]
    d=lambda al:(lambda y:al*(D_(psi3)(y+c)-rpow(y,pE)*cU)+al*al*D_(h2)(y+c))
    def th(f,j):
        for _ in range(j): f=(lambda g:(lambda y:y*D_(g)(y)))(f)
        return f
    Pj=lambda al,j:(lambda x:al*D_(psi3,j+1)(x)+al*al*D_(h2,j+1)(x))
    for j in range(5): rowint('ShellProfNum.dDint[%d]'%j,lambda y,al:pw(th(d(al),j)(y),2)/y,ys,A,Fr(dI[j]),10,big=False if j>9 else True)
    for i in range(3): rowint('ShellProfNum.Pint[%d]'%i,lambda x,al:pw(Pj(al,i+2)(x),2)/(x+sig),OR,A,Fr(PI[i]),10,big=True)
    rowint('ShellProfNum.P2sq',lambda x,al:pw(Pj(al,2)(x),4)/(x+sig),OR,A,Fr('1.49258e-28'),10,big=True)
def zone():
    """NumZone.Ycoef_250_350_lvl1/2 with the literal square roots of chiA = cos^2, chiB = sin^2 of the Lean text"""
    import nd1 as N
    from leanx import P,tokenize,strip_comments,ROOT
    for f,nm,fld in (('SAD1/NumD1.lean','Yz','Ycoef_250_350_lvl1'),('SAD1/NumD1L2.lean','Yz2','Ycoef_250_350_lvl2')):
        src=strip_comments(open(ROOT+f,encoding='utf-8').read()); lit=Fr(re.search(fld+r' : ∀ t ∈ Icc \(0 : ℝ\) 1, '+nm+r' t ≤ (\S+)',src)[1])
        for n,d in N.Ld.d.items():
            if n.split('.')[-1] in ('Yz','Yz2','gZ2') and d.file==f:
                b=src.split('def '+n.split('.')[-1]+' ',1)[1].split(':=',1)[1]; b=re.split(r'\n(?=def |structure |\n)',b)[0]; d.body=P(tokenize(b)).term(); assert '√' in b
        def rsq(z):  # Real.sqrt: 0 for negative arguments; at order 0 an enclosure touching 0 is clipped, higher orders are not used there
            c=const(z) if isinstance(z,arb_series) else z
            if bool(c>0): return z.sqrt()
            if isinstance(z,arb_series) and z.prec>1: raise ValueError
            r=hull(arb(0),arb(c.upper()).sqrt()) if bool(arb(c.upper())>0) else arb(0); return ser(r,1)*0+r if isinstance(z,arb_series) else r
        N.E_.sqrt=rsq; N.E_.ab=sabs; N.AM[0]=None; g=N.E_.get([n for n in N.Ld.d if n.split('.')[-1]==nm][0]); row('NumD1.'+fld+' (literal text)',lambda t:g(t),[(Fr(i,40),Fr(i+1,40)) for i in range(40)],lit)
if __name__=='__main__':
    for t in sys.argv[1:] or ['gs2','dprof','eiw','drift','shell']:
        R=Rep('pform_'+t+('_neg' if NEG else '')); globals()[t](); print(t,round(time.time()-R.t,1),'s',flush=True)
