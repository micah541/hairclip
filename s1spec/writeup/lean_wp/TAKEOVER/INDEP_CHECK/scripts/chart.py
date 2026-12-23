"""ChartNum S D at D=slowData6F: ramp_chi, ramp_jet, core, shell.  Own route: formal power series in the arclength shift (order 4) of the base jet,
every number carried as (flat part, deviation), flat = value for k=0, rY=1, rH=0, Y=sigma; E_k flat = D^k b exactly, so A_k, B_k2.. are the deviation parts (no cancellation).
Gradients in (sigma, alpha, w0, w1, w2) give mean-value enclosures over whole parameter boxes.  `selftest` compares with a literal port of the CE derivation of TipRay/Jets.lean."""
import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
os.environ['INDEP_PROF']='prof2.pkl' if os.path.exists('/home/claude/s1spec/indep_check_scratch/prof2.pkl') else 'prof.pkl'
from chk import *
import numu
from numu import J,sq
ctx.prec=300
Lc=leanx.Lean().load('SA/Consts.lean','Defs2Far.lean','HandOff.lean','TipRay/RampBoxDefs.lean','TipRay/ChartNum.lean'); Ec=mkE(Lc)
C=lambda n:(lambda v:Q(v) if isinstance(v,int) else v)(Ec.get(next(x for x in ('CWFlow.Hairclip.Step3.SA.'+n,'CWFlow.Hairclip.Step3.'+n,'CWFlow.Hairclip.'+n,'CWFlow.Hairclip.Step3.LemmaU.'+n) if x in Lc.d))); CT=lambda n:(lambda v:v if isinstance(v,list) else Q(v) if isinstance(v,int) else v)(Ec.get('CWFlow.Hairclip.TipRay.'+n))
pE=Q(Fr(5123,5000)); cU=Q(Fr(816,625)); FAC=[1,1,2,6,24,120]
class D2:
    __slots__=('f','d')
    def __init__(s,f,d): s.f=f;s.d=d
    def __add__(a,b): return D2(a.f+b.f,a.d+b.d)
    def __sub__(a,b): return D2(a.f-b.f,a.d-b.d)
    def __mul__(a,b): return D2(a.f*b.f,a.f*b.d+a.d*(b.f+b.d)) if isinstance(b,D2) else D2(a.f*b,a.d*b)
    def tot(a): return a.f+a.d
def smul(a,b,n): return [sum((a[i]*b[j-i] for i in range(1,j+1)),a[0]*b[j]) for j in range(n)]
def sinv(p,n):       # 1/p; flat of p0 is 1 with zero higher flat part here
    i0=1/p[0].tot(); one=J(arb(1),[numu.Z0]*len(i0.g)); z=J(arb(0),[numu.Z0]*len(i0.g)); r=[D2(one,-(p[0].d*i0))]; 
    for j in range(1,n):
        s=sum((p[i]*r[j-i] for i in range(2,j+1)),p[1]*r[j-1]); s=s*r[0]; r.append(D2(-s.f,-s.d))
    return r
class Cell:
    """data on a sigma-cell; x=sigma-sigmaTip"""
    def __init__(c,x,al,w0,w1,w2):       # x: J
        X=x.v; g=lambda f:f(arb_series([X,1],2))
        def lift(f,i=0):
            s=(D_(f,i) if i else f)(arb_series([X,1],2)); return J(s[0],[s[1]*y for y in x.g])
        s=psi_ang(arb_series([X,1],2)); hs=(s/2).sin(); rh=s.sin(); ry=s.cos()
        c.k=[lift(k,i) for i in range(5)]
        c.rY1=J((-2*hs*hs)[0],[ry[1]*y for y in x.g]); c.rH=J(rh[0],[rh[1]*y for y in x.g])
        e0=rayGy(X)-X-sig if X.rad()==0 else rayGy(arb(X.mid()))-arb(X.mid())-sig+(-2*hs*hs)[0]*arb(0,arb(X.rad()).upper())
        dY=J(e0,[(-2*hs*hs)[0]*y for y in x.g])
        ps=[lift(psi3,i) for i in range(5)]; hh=[lift(h2,i) for i in range(5)] if True else None
        al2=sq(al) if al.g else al*al
        c.P=[al*ps[j+1]+al2*hh[j+1] for j in range(4)]
        c.u=w0+al*ps[0]+al2*hh[0]; c.b0=w1+c.P[0]; c.b1=w2+c.P[1]; c.e=dY-c.u*c.rH; c.al=al; c.w2=w2; c.x=x; c.s=x+sig
        c.z=J(arb(0),[numu.Z0]*len(x.g)); c.one=J(arb(1),c.z.g)
    def E(c,t2=0,t3=0,t4=0,K=4,aux=False):
        """dev parts of E_0..E_K with b2,b3,b4 = t2,t3,t4"""
        n=K+1; z,o=c.z,c.one; con=lambda v:D2(o*v,z)
        b=[D2(c.b0,z),D2(c.b1,z),con(arb(t2)/2),con(arb(t3)/6),con(arb(t4)/24)][:n]
        ks=[D2(z,c.k[i]*(arb(1)/FAC[i])) for i in range(n)]
        u=[D2(z+c.u,z)]+[b[i]*(arb(1)/(i+1)) for i in range(n-1)]
        rY=[D2(o,c.rY1)]; rH=[D2(z,c.rH)]
        for i in range(n-1):
            a=sum((ks[q]*rH[i-q] for q in range(1,i+1)),ks[0]*rH[i]); d=sum((ks[q]*rY[i-q] for q in range(1,i+1)),ks[0]*rY[i])
            rY.append(a*(arb(-1)/(i+1))); rH.append(d*(arb(1)/(i+1)))
        ku=smul(ks,u,n); ag=[D2(o,-ku[0].d)]+[D2(z-q.f,-q.d) for q in ku[1:]]
        N=[a+d for a,d in zip(smul(ag,rH,n),smul(b,rY,n))]; P_=[a-d for a,d in zip(smul(ag,rY,n),smul(b,rH,n))]
        c.P0=P_[0]
        Y=[D2(c.s,c.e)]+[P_[i]*(arb(1)/(i+1)) for i in range(n-1)]
        iq=sinv(P_,n); r=smul(Y,iq,n); F=smul(N,iq,n)
        if aux:      # d/deps of r^2 c_B, c_B=rY iq + N rH iq^2
            cB=[a+d for a,d in zip(smul(rY,iq,2),smul(smul(N,rH,2),smul(iq,iq,2),2))]; v=smul(smul(r,r,2),cB,2); return v
        out=[F[0].d]
        for j in range(K):
            dF=[F[i+1]*(i+1) for i in range(len(F)-1)]; F=smul(r,dF,len(dF)); out.append(F[0].d)
        return out
    def U(c):      # Uprof(sigma)-Uprof(Y) = cU al sigma^p (1-(1+e/sigma)^p)
        s=c.s; q=c.e/s; Sg=rpow(s.v,pE); sp=J(Sg,[Sg*pE/s.v*y for y in s.g]); v=q.v; d=rpow(1+hull(0,v) if v.rad()==0 else 1+v.union(arb(0)),pE-1)*pE; t=J(v*d,[rpow(1+v,pE-1)*pE*y for y in q.g])
        return -(c.al*sp*t)*cU
    def B(c,K):
        E0=c.E(0,0,0,K); c.EA=E0; ep=c.E(1,0,0,K); em=c.E(-1,0,0,K); c.B2=[(a-b)/2 for a,b in zip(ep,em)]; c.EQ=[(a+b)/2-d for a,b,d in zip(ep,em,E0)]
        if K>=3: c.B3=[a-b for a,b in zip(c.E(0,1,0,K),E0)]
        else: c.B3=[c.z]*(K+1)
        if K>=4: c.B4=[a-b for a,b in zip(c.E(0,0,1,K),E0)]
    def chi(c,k_):
        s=c.s; r=c.EA[k_]+c.U()*pw(pE,k_)
        if k_>=2: r=r+c.B2[k_]*c.P[2]-c.B2[k_]/s*c.w2
        if k_>=3: r=r+c.B3[k_]*c.P[3]+c.B3[k_]/(s*s)*c.w2*2
        return r
def enc(f,x,bx,cen=None):
    """mean-value enclosure of the list f(cell) over x-cell and parameter box bx=[r_alpha,r0,r1,r2] (centred at 0)"""
    a,b=x; m_=arb(((a+b)/2).mid()); I=hull(a,b); rad=arb(0,arb(I.rad()).upper()); zs=[numu.Z0]*5
    cen=cen or [arb(0)]*4; c0=Cell(J(m_),*[J(z) for z in cen]); v0=f(c0)
    H=[I]+[arb(0,arb(r).upper()) for r in bx]; Bx=Cell(*[J(H[i] if i==0 else cen[i-1]+H[i],[arb(1) if j==i else numu.Z0 for j in range(5)]) for i in range(5)]); v1=f(Bx)
    o=[]
    for p_,q_ in zip(v0,v1):
        v=p_.v+q_.g[0]*rad+sum((q_.g[i]*H[i] for i in range(1,5)),arb(0))
        o.append((v.intersection(q_.v) if v.is_finite() and q_.v.is_finite() else v,p_.v,q_))
    return o
class CEx:
    """literal port of the CE derivation (Jets.lean) for the self test"""
    @staticmethod
    def d(e,R):
        t=e[0]
        if t=='a': return R(e[1])
        if t=='c': return ('c',0)
        if t=='+': return ('+',CEx.d(e[1],R),CEx.d(e[2],R))
        return ('+',('*',CEx.d(e[1],R),e[2]),('*',e[1],CEx.d(e[2],R)))
    @staticmethod
    def ev(e,v):
        t=e[0]
        return v(e[1]) if t=='a' else arb(e[1]) if t=='c' else CEx.ev(e[1],v)+CEx.ev(e[2],v) if t=='+' else CEx.ev(e[1],v)*CEx.ev(e[2],v)
def selftest():
    a=lambda *n:('a',n if len(n)>1 else n[0]); neg=lambda e:('*',('c',-1),e); sub=lambda e,f:('+',e,neg(f)); mul=lambda *z:z[0] if len(z)==1 else ('*',mul(*z[:-1]),z[-1])
    al=sub(('c',1),mul(a('k',0),a('u')))
    def RB(t):
        if t=='Y': return sub(mul(al,a('rY')),mul(a('b',0),a('rH')))
        if t=='rY': return neg(mul(a('k',0),a('rH')))
        if t=='rH': return mul(a('k',0),a('rY'))
        if t=='u': return a('b',0)
        return a(t[0],t[1]+1)
    N=[('+',mul(al,a('rH')),mul(a('b',0),a('rY')))]; P_=[RB('Y')]
    for _ in range(4): N.append(CEx.d(N[-1],RB)); P_.append(CEx.d(P_[-1],RB))
    def RM(t):
        if t=='Y': return a('P',0)
        if t=='iq': return neg(mul(a('iq'),a('iq'),a('P',1)))
        return a(t[0],t[1]+1)
    F=[mul(a('N',0),a('iq'))]; R_=[mul(a('Y'),a('iq'))]
    for _ in range(4): F.append(CEx.d(F[-1],RM)); R_.append(CEx.d(R_[-1],RM))
    c=lambda n:('c',n); r=R_
    ECE=[F[0],mul(r[0],F[1]),('+',mul(mul(r[0],r[0]),F[2]),mul(mul(r[0],r[1]),F[1])),
      ('+',('+',mul(mul(r[0],r[0],r[0]),F[3]),mul(mul(c(3),mul(r[0],r[0],r[1])),F[2])),mul(('+',mul(r[0],r[0],r[2]),mul(r[0],r[1],r[1])),F[1])),
      ('+',('+',('+',mul(mul(r[0],r[0],r[0],r[0]),F[4]),mul(mul(c(6),mul(r[0],r[0],r[0],r[1])),F[3])),mul(('+',mul(c(4),mul(r[0],r[0],r[0],r[2])),mul(c(7),mul(r[0],r[0],r[1],r[1]))),F[2])),
        mul(('+',('+',mul(r[0],r[0],r[0],r[3]),mul(c(4),mul(r[0],r[0],r[1],r[2]))),mul(r[0],r[1],r[1],r[1])),F[1]))]
    for s0 in (3,16,30):        # x=3 is outside the use range but gives order-one values, a stronger test
        x=arb(s0)+arb(1)/7; ce=Cell(J(x),J(arb('1e-3')),J(arb('0.3')),J(arb('0.05')),J(arb('-0.2'))); s=x+sig
        for t in ((0,0,0),(1,0,0),(-1,0,0),(0,1,0),(0,0,1)):
            E=ce.E(*t); bv=[ce.b0.v,ce.b1.v]+[arb(z) for z in t]
            Yv=s+ce.e.v
            def v(n):
                if n=='Y': return Yv
                if n=='rY': return rayTy(x)
                if n=='rH': return rayTh(x)
                if n=='u': return ce.u.v
                return bv[n[1]] if n[0]=='b' else (D_(k,n[1])(arb_series([x,1],1))[0] if n[1] else k(x))
            Pv=[CEx.ev(e,v) for e in P_[:5]]; Nv=[CEx.ev(e,v) for e in N[:5]]
            mv=lambda n:Yv if n=='Y' else 1/Pv[0] if n=='iq' else (Nv if n[0]=='N' else Pv)[n[1]]
            Dk=[bv[0],s*bv[1],s*bv[1]+s**2*bv[2],s*bv[1]+3*s**2*bv[2]+s**3*bv[3],s*bv[1]+7*s**2*bv[2]+6*s**3*bv[3]+s**4*bv[4]]
            for k_ in range(5):
                d=CEx.ev(ECE[k_],mv)-Dk[k_]; err=abs(d-E[k_].v); assert bool(err<=arb('1e-20')*(1+abs(d))) and (d-E[k_].v).contains(0),(s0,t,k_,d,E[k_].v)
    print('selftest: deviation series = literal CE derivation, k<=4, 3 points x 5 variants',flush=True)
def cells(s0,s1,h): return grid(Q(s0)-sig,Q(s1)-sig,h)
def ab(v): return arb(abs(v).upper())
def supn(names,f,cl,bx,lits,signed=None):
    """each component |f_i|<=lit_i (or f_i<=lit_i if i in signed) with cell refinement"""
    hi=[arb(0)]*len(lits); lo=[arb(0)]*len(lits); st=[(a,b,0,None,bx) for a,b in cl]; bad=set(); n=0
    while st:
        a,b,d,cen,bb=st.pop(); n+=1; R_=enc(f,(a,b),bb,cen); need=False; gr=[0]*5
        for i,(v,m0,q_) in enumerate(R_):
            if i in bad: continue
            l=arb(abs(m0).lower()) if not(signed and i in signed) else m0; lo[i]=lo[i].max(l)
            w=ab(v) if not(signed and i in signed) else arb(v.upper())
            if bool(w<=lits[i]): hi[i]=hi[i].max(w)
            elif d<24:
                need=True; gr=[max(g,float((abs(q_.g[z])*r_/lits[i]).upper())) for z,(g,r_) in enumerate(zip(gr,[(b-a)/2]+list(bb)))]
            else: bad.add(i)
        if need:
            z=max(range(5),key=lambda y:gr[y])
            if z==0 or not all(y==y and y<1e200 for y in gr): m_=(a+b)/2; m_=arb(m_.mid()); st+=[(a,m_,d+1,cen,bb),(m_,b,d+1,cen,bb)]
            else:
                c_=cen or [arb(0)]*4; h_=bb[z-1]/2
                for sg in (1,-1): st.append((a,b,d+1,[y+(sg*h_ if e==z-1 else 0) for e,y in enumerate(c_)],[h_*(1+arb('1e-20')) if e==z-1 else y for e,y in enumerate(bb)]))
    for i,nm in enumerate(names):
        R.row(nm,lo[i],None if i in bad else hi[i],lits[i],status='UNDECIDED' if i in bad else None,note='own_lo = largest midpoint value; %d boxes'%n)
def ramp_jet(): ramp(False)
def ramp(first=True):
    w19=Q(Fr(1,524288)); a1=C('alpha1'); bx=[a1,CT('wR0'),CT('wR1'),CT('wR2')]; cl=cells(14-Fr(1,524288),28+Fr(1,524288),1/256)
    chl=[C('chiR%d'%i) for i in range(4)] if first else []; X=[arb(0)]*4; hi=[arb(0)]*4; lo=[arb(0)]*4
    for n,(a,b) in enumerate(cl if first else []):
        def f(c): c.B(3); return [c.chi(i) for i in range(4)]
        W=arb(wW(a).upper()); 
        st=[(a,b)]; M=[arb(0)]*4
        while st:
            u,v=st.pop(); r=enc(f,(u,v),bx); w=[ab(z[0]) for z in r]
            if any(bool(w[i]>chl[i]) for i in range(4)) and float((v-u).upper())>1e-7: m_=arb(((u+v)/2).mid()); st+=[(u,m_),(m_,v)]; continue
            M=[p_.max(q_) for p_,q_ in zip(M,w)]
        for i in range(4): X[i]+=W*M[i]*M[i]*(b-a); hi[i]=hi[i].max(M[i])
        if n%400==0: print('ramp cell',n,len(cl),[float(z) for z in M],round(time.time()-R.t),flush=True)
    # lower bound of the sup: corner values at sigma=14-ws19 (linear part)
    for i in range(4 if first else 0):
        R.row('ChartNum.ramp_chi.sup%d'%i,None,hi[i],chl[i],status='PASS' if bool(hi[i]<=chl[i]) else 'UNDECIDED'); R.row('ChartNum.ramp_chi.int%d'%i,None,X[i].upper(),C('XR%d'%i),status='PASS' if bool(X[i]<=C('XR%d'%i)) else 'UNDECIDED',note='M = own cell step function (1/256)')
    def f(c):
        c.B(3); s=c.s; b2=c.B2; b3=c.B3; v=c.E(aux=True,K=1)
        b22=b2[2]/(s*s); out=[b22,b2[3]/(s*s)-b3[3]*3/(s*s*s),b3[3]/(s*s*s),v[1].d/s-b2[2]*2/(s*s),c.e]
        P1=c.P0.d; q=c.e/s; out.append((q-P1)*(P1+1).inv())
        X_=c.x.v; ds=dpsi(arb_series([X_,1],2)); e=c.e; psd=J(e.v*ds[0]+e.v*e.v*ds[1]*hull(0,1)/2*(arb(1,arb('1e-3'))),[(ds[0]+ds[1]*e.v*arb(0,2))*ge+e.v*ds[1]*arb(1,1)*gx for ge,gx in zip(e.g,c.x.g)])
        w=(-psd).exp()
        for m_ in range(4):
            t=w*(P1+1); qq=(q+1).inv(); 
            for _ in range(2*m_): t=t*qq
            out.append(t-1)
        return out
    supn(['ChartNum.ramp_jet.'+z for z in('beta22','beta32','beta33','dbeta22','Y-sigma','Y/(sigma P0)-1','weight m=0','weight m=1','weight m=2','weight m=3')],f,cl,bx,[C(z) for z in('b22R','b32R','b33R','db22R','eR','epsR','rhoR','rhoR','rhoR','rhoR')],signed={6,7,8,9})
def core():
    a1=C('alpha1'); f=lambda c:(c.B(1),[c.e,c.chi(0),c.chi(1)])[1]; L_=[C('eC'),C('chiC0'),C('chiC1')]; nm=['Y-sigma','chi0','chi1']
    supn(['ChartNum.core.'+z+' (sigma<=32)' for z in nm],f,cells(28,32,1/64),[a1,CT('wR0'),CT('wR1'),CT('wR2')],L_)
    supn(['ChartNum.core.'+z+' (sigma>=32)' for z in nm],f,cells(32,60,1/16),[a1,Q(Fr(1,2)),Q(Fr(2,100)),Q(Fr(6,310))],L_)
def shell():
    ax=Q(Fr(25,100000)); Ash=[Q(z) if not isinstance(z,arb) else z for z in CT('AshK')]
    def f(c):
        c.B(4); out=[c.EA[i]+c.U()*pw(pE,i) for i in range(5)]; out+=[c.B2[2],c.B2[3],c.B3[3],c.B2[4],c.B3[4],c.B4[4],c.EQ[4],c.e]
        P1=c.P0.d; q=c.e/c.s; out.append((q-P1)*(P1+1).inv())
        a=(P1+1); d=(P1+1).inv(); i=(q+1).inv(); o=[a-1,d-1]
        for m_ in range(8): a=a*i; d=d*(q+1); o+=[a-1,d-1]
        return out+o
    nm=['A%d'%i for i in range(5)]+['B22','B32','B33','B42','B43','B44','EQ4','Y-sigma','Y/(sigma P0)-1']+[z%m_ for m_ in range(9) for z in('P0(s/Y)^%d-1','(Y/s)^%d/P0-1')]
    supn(['ChartNum.shell.'+z for z in nm],f,cells(Fr(5475,100),Fr(5776,100),1/64),[ax,Q(Fr(1,2)),Q(Fr(153,10000)),Q(Fr(6,547)) if False else Q(Fr(60,5475))],Ash+[CT(z) for z in('Bsh22','Bsh32','Bsh33','Bsh42','Bsh43','Bsh44','Bsh422','eSh','epsSh')]+[CT('rhoSh')]*18,signed=set(range(14,32)))
if __name__=='__main__':
    selftest()
    for t in sys.argv[1:] or ['core','shell','ramp']: R=Rep('chart_'+t); globals()[t]()
