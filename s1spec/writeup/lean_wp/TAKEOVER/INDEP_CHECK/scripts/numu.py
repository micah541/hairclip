"""NumUCanonOL = (NumUHair QHair /\ QLinkL QHair) /\ QLinkOuter QoHair: launch, weight, A-coefficient, inner/outer kernel, sweep, integral fields.
Kernels: with P=A W, Q=B W (W=1/(A+1+B), A=e^{-4(sg+.3)}, B=e^{4(sg-l1-.3)}), R=g e^{-4s}/D, F=Kb e^{-s}: (ln Theta phi)'=4(P-Q)-4R-F, P'=P(-4+4(P-Q)), Q'=Q(4+4(P-Q)), R'=-4R(1-R), F'=-F.
u=e^{-4w} in [0,1] compactifies w>=0.  Checked against the literal Lean definitions by `selftest`."""
import sys,os,re; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from chk import *
from leanx import strip_comments,ROOT
ctx.prec=100
Z0=arb(0)
class J:
    __slots__=('v','g')
    def __init__(s,v,g=()): s.v=v;s.g=g
    def __add__(a,b):
        if isinstance(b,J): return J(a.v+b.v,[x+y for x,y in zip(a.g,b.g)])
        return J(a.v+b,a.g)
    __radd__=__add__
    def __neg__(a): return J(-a.v,[-x for x in a.g])
    def __sub__(a,b): return a+(-b)
    def __rsub__(a,b): return (-a)+b
    def __mul__(a,b):
        if isinstance(b,J): return J(a.v*b.v,[x*b.v+a.v*y for x,y in zip(a.g,b.g)])
        return J(a.v*b,[x*b for x in a.g])
    __rmul__=__mul__
    def inv(a): i=1/a.v; d=-i*i; return J(i,[x*d for x in a.g])
    def __truediv__(a,b): return a*b.inv() if isinstance(b,J) else a*(1/Q(b))
    def __rtruediv__(a,b): return a.inv()*b
    def exp(a): e=a.v.exp(); return J(e,[x*e for x in a.g])
    def __abs__(a):
        if bool(a.v>=0): return a
        if bool(a.v<=0): return -a
        return J(abs(a.v),[x.union(-x) for x in a.g])
def sq(x):
    v=x.v; lo,hi=abs(v).lower(),abs(v).upper(); w=arb(hi*hi) if False else (v*v).intersection(hull(0,(hi*hi).upper())) if bool(v.contains(0)) else v*v
    return J(w,[2*v*y for y in x.g])
def bnb(f,box,C,maxit=200000):
    """is f<=C on the box? returns (lower bound of sup, upper bound or None)."""
    C=Q(C); n=len(box); W0=[abs(Q(b)-Q(a))+arb('1e-30') for a,b in box]; st=[[(Q(a),Q(b)) for a,b in box]]; lo=None; hi=None; it=0; one=arb(1)
    while st:
        bx=st.pop(); it+=1
        mid=[arb(((a+b)/2).mid()) if not bool(a==b) else a for a,b in bx]
        fm=f([J(m) for m in mid]).v; l=fm.lower(); lo=l if lo is None or bool(l>lo) else lo
        if bool(lo>C): return arb(lo),None,it
        H=[hull(a,b) if not bool(a==b) else a for a,b in bx]
        v=f([J(H[i],[one if j==i else Z0 for j in range(n)]) for i in range(n)])
        h=v.v.upper(); mv=(fm+sum((v.g[i]*(H[i]-mid[i]) for i in range(n)),Z0)).upper()
        if not h.is_finite() or bool(mv<h): h=mv
        if bool(h<=C): hi=h if hi is None or bool(h>hi) else hi; continue
        if it>maxit: return arb(lo),None,it
        # monotone collapse
        col=False
        for i in range(n):
            if not bool(bx[i][0]==bx[i][1]):
                if bool(v.g[i]>=0): bx[i]=(bx[i][1],bx[i][1]); col=True
                elif bool(v.g[i]<=0): bx[i]=(bx[i][0],bx[i][0]); col=True
        if col: st.append(bx); continue
        w=[float((abs(v.g[i])*(bx[i][1]-bx[i][0])).upper()) if not bool(bx[i][0]==bx[i][1]) else -1 for i in range(n)]
        w=[z if z==z and z<1e299 else 1e290*float((abs(bx[i][1]-bx[i][0])/W0[i]).upper()) for i,z in enumerate(w)]
        i=max(range(n),key=lambda q:w[q]); a,b=bx[i]; m=arb(((a+b)/2).mid()); b1=list(bx); b2=list(bx); b1[i]=(a,m); b2[i]=(m,b); st+=[b1,b2]
    return arb(lo),arb(hi),it
EE=(arb(-6)/5).exp(); BB=EE*Q(Fr(16,81)); L2=arb(2).log(); LL=(arb(3)/2).log(); GU=361147; KB=Q(Fr(1,1000))
def S(t): return pw(t,3)*10-pw(t,4)*15+pw(t,5)*6
def S1(t): return pw(t,2)*30-pw(t,3)*60+pw(t,4)*30
def S2(t): return t*60-pw(t,2)*180+pw(t,3)*120
def S3(t): return pw(t,2)*360-t*360+60
def RP(P_,Q_,R,F):
    d=(P_-Q_)*4; L1=d-R*4-F; P1=P_*(d-4); Q1=Q_*(d+4); R1=R*(R*4-4); d1=(P1-Q1)*4; L1d=d1-R1*4+F
    P2=P1*(d-4)+P_*d1; Q2=Q1*(d+4)+Q_*d1; R2=R1*(R*4-4)+R*R1*4; L1dd=(P2-Q2)*4-R2*4-F
    r1=L1; r2=L1d+sq(L1); r3=L1dd+L1*L1d*3+L1*sq(L1); return r1,r2,r3
def cut(h,l):          # h=[h,h',h'',h'''] in t; returns s-derivatives of h^2 and of h (order<=2)
    i=1/l; H=[h[0],h[1]*i,h[2]*(i*i),h[3]*(i*i*i)]
    return H,[None,H[0]*H[1]*2,(sq(H[1])+H[0]*H[2])*2,(H[1]*H[2]*3+H[0]*H[3])*2]
def rems(e,r): r1,r2,r3=r; return {0:None,1:e[1],2:e[1]*r1*2+e[2],3:e[1]*r2*3+e[2]*r1*3+e[3]}
def ker(cs,Y,H,e,r):
    m=rems(e,r); t=0
    for k_,c in cs:
        if k_: t=t+abs(m[k_])*c
    if Y is not None: t=t+abs(e[2]+(r[0]-4)*e[1]*2)*(Y/2)
    return t
def inner(t,u,g):
    x=(t*(-4*L2)).exp(); A0=x*(EE*16); B0=(BB/16)/x; de=(A0+u+B0*u*u).inv(); P_=A0*de; Q_=B0*u*u*de
    G=g*x*(1/arb(28**4)); R=G*(G+1).inv() if isinstance(G,J) else None; F=(t*(-L2)).exp()*(KB/28); return P_,Q_,R,F
def outer(t,u,g,c):
    x=(t*(-4*LL)).exp(); A0=x*EE; B0=BB/x; uu=u*u; de=(A0*uu+u+B0).inv(); P_=A0*uu*de; Q_=B0*de
    c2=c*c; G=g*x*c2*c2*(1/arb(253**4)); R=G*(G+1).inv(); F=(t*(-LL)).exp()*c*(KB/253); return P_,Q_,R,F,x
def etaj(t): return [S(t),S1(t),S2(t),S3(t)]
def chij(t): return [1-S(t),-S1(t),-S2(t),-S3(t)]
Lu=leanx.Lean().load('LemmaO/Defs.lean','HandOff.lean','SA/Consts.lean','Defs2Far.lean','LemmaU/NumUHairBasis.lean','LemmaU/NumUHairComps.lean','LemmaU/NumUHair.lean','LemmaU/Profile.lean','LemmaU/Weight.lean','LemmaU/LaunchDefs.lean','LemmaU/QHDefs.lean','LemmaU/QHLink.lean','LemmaU/NumUOuter.lean','LemmaU/QLinkOuter.lean')
Eu=mkE(Lu,**{'Real.log':lambda x:x.log() if isinstance(x,arb_series) else Q(x).log(),'Finset.Icc':lambda a,b:range(a,b+1),'Finset.range':range}); NS='CWFlow.Hairclip.Step3.LemmaU.NumUHair.'
def L_(n): return Eu.get(NS+n)
def comps(n): return [(int(a),Q(b) if isinstance(b,int) else b) for a,b in L_(n)]
def rows(f,st):
    s=strip_comments(open(ROOT+f,encoding='utf-8').read()); b=s.split('structure '+st+' ',1)[1].split('where',1)[1]; b=re.split(r'\n(?=\S)',b)[0]
    return [(a,' '.join(c.split())) for a,c in re.findall(r'^  (\w+) :\s*(.*?)(?=^  \w+ :|\Z)',b,re.S|re.M)]
QH=L_('QHair'); QO=L_('QoHair')
def lit(o,n): v=getattr(o,n); return Q(v) if isinstance(v,int) else v
def rw(nm,r,l,note=''):
    st=None if r[1] is not None else ('FAIL' if bool(r[0]>Q(l)) else 'UNDECIDED'); R.row(nm,r[0],r[1],l,status=st,note=note+(' boxes %d'%r[2] if len(r)>2 else ''))
def selftest():
    import random; random.seed(5); E2=Eu
    for q in range(3):
        t,w,g,v=[random.random() for _ in range(4)]; w*=.6; g=3e5+3e5*g
        s=arb(28).log()+t*L2; P_=inner(J(arb(t)),J((-4*arb(w)).exp()),J(arb(g))); r=RP(*P_); H,e=cut(etaj(J(arb(t))),L2)
        for c,y in (('comps_Kraw_22','lit_Ynext_2'),('comps_Kz_2_123',None)):
            a=ker(comps(c),L_(y) if y else None,H,e,r).v; b=L_('kerK')(L_(c),L_(y) if y else 0,arb(w),arb(g),s)
            print('selftest inner',c,float(a),float(const(b)),float(abs(a-const(b)).upper())); assert float(abs(a-const(b)).upper())<1e-12*float(a)
        s=arb(253).log()+t*LL+v; O=outer(J(arb(t)),J((-4*arb(w)).exp()),J(arb(g)),J((-arb(v)).exp())); r=RP(*O[:4]); H,e=cut(chij(J(arb(t))),LL)
        for c,y in (('comps_Ko_22','lit_Ynext_2'),('comps_Kzo_2_123',None)):
            a=(ker(comps(c),L_(y) if y else None,H,e,r)*O[4]).v; b=L_('kerKO')(L_(c),L_(y) if y else 0,arb(w),arb(g),arb(v),s)
            print('selftest outer',c,float(a),float(const(b)),float(abs(a-const(b)).upper())); assert float(abs(a-const(b)).upper())<1e-12*float(a)
        a=cxi(O,H,r).v; b=L_('cxiOut')(arb(w),arb(g),arb(v),s)*L_('decO')(arb(v),s); assert float(abs(abs(a)-abs(const(b))).upper())<1e-12
        sr=arb(56).log()+w; s=arb(28).log()+3*t; X=wt(J((-s).exp()*56),J((sr-s).exp()/ (arb(56)*(-s).exp()))) if False else None
        rr=RP(*wtpq(J((-4*(s-sr)).exp()),J((-s).exp())))
        for m in (1,2,3):
            b=const(L_('kGamThetaPhi')(m,(s,sr))); assert float(abs(abs(rr[m-1].v)-b).upper())<1e-10,(m,rr[m-1].v,b)
        b=const(L_('kKap2Xi')((s,sr))) if False else None
    print('selftest ok',flush=True)
def cxi(O,H,r): return abs((r[0]-4)*H[0]*H[1]+sq(H[1])+H[0]*H[2])*O[4]
def wtpq(z,e):     # z=e^{-4 sigma}, e=e^{-s}
    A=z*EE; B=BB/z; de=(A+B+1).inv(); e4=sq(sq(e)); G=e4*GU; return A*de,B*de,G*(G+1).inv(),e*KB
def link():
    Fk={}
    for nm,s in rows('LemmaU/PUQLinkL.lean','QLinkL'):
        if nm=='launch' or not s.startswith('PwLe'): continue
        l=lit(QH,nm); m=re.match(r'PwLe \(?(kK|kFa|kFb|kLmax|kCeta|kGam1Theta|kGamThetaPhi|kKapXi|kKap2Xi|c2Fun|kCprime)\b ?([^()]*)\)? ',s)
        k_,ar=m[1],m[2].split()
        if k_=='kK':
            cs=comps(ar[0]); Y=None if ar[1]=='0' else L_(ar[1])
            def f(x):
                H,e=cut(etaj(x[0]),L2); return ker(cs,Y,H,e,RP(*inner(*x)))
            rw('QLinkL.'+nm,bnb(f,[(0,1),(0,1),(300000,640000)],l),l)
        elif k_=='kLmax': rw('QLinkL.'+nm,bnb(lambda x:abs(RP(*inner(x[0],x[1],J(arb(GU),[Z0]*len(x[0].g))))[0]-4),[(0,1),(0,1)],l),l)
        elif k_=='kCeta':
            def f(x):
                H,e=cut(etaj(x[0]),L2); r=RP(*inner(*x)); return abs((r[0]-4)*H[0]*H[1]+sq(H[1])+H[0]*H[2])
            rw('QLinkL.'+nm,bnb(f,[(0,1),(0,1),(300000,640000)],l),l)
        elif k_ in('kFa','kFb'):
            n=int(ar[0]); M=Fr(3,20) if '(3 / 20)' in s else Fr(11,100); assert ('11 / 100' in s)==(M==Fr(11,100))
            h=Eu.get('CWFlow.Hairclip.LemmaO.coef'+('A' if k_=='kFa' else 'B'))
            b=[sup1(lambda x:sg*(D_(h,n)(x) if n else h(x)),[(-M+2*M*i/64,-M+2*M*(i+1)/64) for i in range(64)],l,n=8) for sg in(1,-1)]
            rw('QLinkL.'+nm,(b[0][0].max(b[1][0]),None if None in(b[0][1],b[1][1]) else b[0][1].max(b[1][1])),l)
        elif k_=='kGam1Theta' or nm in('G1_Theta_phi','kap_Theta_phi'):
            ok=bool(GU*BB/arb(56)**4<=1); top={'kGam1Theta':arb(4)}.get(k_,(arb(4) if nm[0]=='G' else arb(8))+KB/28)
            R.row('QLinkL.'+nm,None,top,l,note='closed form: P-Q-R<=1 and Q+R<=1 (from g b0/56^4<=1: %s), F<=Kb/28; |4(P-Q-R)-F [-4]|'%ok) if ok else None
        elif k_ in('kGamThetaPhi','kKap2Xi'):
            n=int(ar[0]) if k_=='kGamThetaPhi' else 0
            def val(q):
                r=RP(*q)
                if n: return abs(r[n-1])
                return r[1]-r[0]*8+16
            # chart I: sigma<=0-ish: z=e^{4sigma}=u in[0,1/16], e<=1/28;  chart II: r=e^{-sigma} in [0,2], e=c r/56
            def c1(x):
                A=x[0]*0+EE; de=(A+x[0]+sq(x[0])*BB).inv(); e4=sq(sq(x[1])); G=e4*GU; return val((A*de,sq(x[0])*BB*de,G*(G+1).inv(),x[1]*KB))
            def c2(x):
                z=sq(sq(x[0])); de=(sq(z)*EE+z+BB).inv(); e=x[1]*x[0]*(1/arb(56)); G=sq(sq(e))*GU; return val((sq(z)*EE*de,de*BB,G*(G+1).inv(),e*KB))
            a=bnb(c1,[(0,Fr(1,16)),(0,Fr(1,28))],l); b=bnb(c2,[(0,2),(0,1)],l)
            rw('QLinkL.'+nm,(a[0].max(b[0]),None if None in(a[1],b[1]) else a[1].max(b[1]),a[2]+b[2]),l)
        elif k_=='c2Fun': rw('QLinkL.'+nm,bnb(lambda x:c2f(J(arb(56),[Z0]*len(x[0].g)),x[0]),[(28,350)],l),l)
        elif k_=='kCprime':
            # odd rational function: Phi/U = psi(U^2); (D-c)(U f)=U(p f+pU f'-c f)
            pp=Q(Fr(5123,5000)); n=int(ar[0])
            P_=Fr(5123,5000); co={2:P_*P_-P_-3*P_*P_,3:3*P_*P_}       # exact coefficients in t=1/(1+U^2)
            for c in [3,2]+[4]*n:
                q={}
                for j_,v in co.items(): q[j_]=q.get(j_,0)+(P_-c-2*P_*j_)*v; q[j_+1]=q.get(j_+1,0)+2*P_*j_*v
                co=q
            def cpt(t): return sum((pw(t,j_)*Q(v) for j_,v in co.items()),arb(0))
            cpf=lambda u:cpt(1/(1+u*u))
            u0=arb('0.07'); fl=L_('DopSub')(2,L_('DopSub')(3,L_('PhiF')))
            for _ in range(n): fl=(lambda g:L_('DopSub')(4,g))(fl)
            assert float(abs(const(fl(ser(u0,1)))/u0-cpf(u0)).upper())<1e-15
            b=[sup1(lambda x:sg*cpt(x),[(1/Q(Fr(101,100))+(1-1/Q(Fr(101,100)))*i/16,1/Q(Fr(101,100))+(1-1/Q(Fr(101,100)))*(i+1)/16) for i in range(16)],l,n=6) for sg in(1,-1)]
            rw('QLinkL.'+nm,(b[0][0].max(b[1][0]),None if None in(b[0][1],b[1][1]) else b[0][1].max(b[1][1])),l)
def c2f(yc,y):
    r=y/yc; z=sq(sq(r)); y4=sq(sq(y)); return z*(z*z*BB+z+EE).inv()*(GU/y4+1)*(KB/y).exp()*y/28
def Wr(a,b):         # sup of W(ln r) on [a,b]
    f=lambda z:1/(EE/z+1+BB*z); z0,z1=Q(a)**4,Q(b)**4; zs=(EE/BB).sqrt()
    if bool(zs<=z0): return f(z0)
    if bool(zs>=z1): return f(z1)
    return f(zs)
def launch():
    s=open(ROOT+'LemmaU/LaunchDefs.lean',encoding='utf-8').read().split('def LaunchLink',1)[1]
    for w,a,b,nm in re.findall(r'(c[23])True \(([^:]+) : ℝ\) \(([^:]+) : ℝ\) ≤ Q\.(\w+)',s):
        a,b=[Fr(z.replace(' ','')) for z in(a,b)]; l=lit(QH,nm)
        if w=='c2': rw('LaunchLink.'+nm,bnb(lambda x:c2f(*x),[(a,b),(28,60)],l),l)
        else:
            t=arb(0)
            for k_ in range(5):
                y=50*Fr(3,2)**k_; t+=Wr(y/b,Fr(3,2)*y/a)*Q(Fr(3,2)*y/28)*(1+GU/Q(y)**4)*(KB/Q(y)).exp()
            R.row('LaunchLink.'+nm,t.lower(),t.upper(),l)
def ints():
    p_=Q(Fr(5123,5000)); W=lambda s:1/((-4*(s+Q(Fr(3,10)))).exp()+1+(4*(s-LL-Q(Fr(3,10)))).exp())
    DP=lambda y:(1+GU/y**4)*(KB/y).exp()
    t=arb(0); s0=(arb(350)/56).log()
    for i in range(80): t+=W(s0+i*LL)
    tail=(-4*(s0+80*LL-LL-Q(Fr(3,10)))).exp()/(1-Q(Fr(16,81))); tt=hull(t.lower(),(t+tail).upper()); v=DP(arb(350))*tt/Q(Fr(73492,100000)); l=lit(QH,'qD'); R.row('QLinkL.qD',v.lower(),v.upper(),l)
    cdU=Eu.get('CWFlow.Hairclip.Step3.LemmaU.cdU'); cdU=Q(cdU) if not isinstance(cdU,arb) else cdU; print('cdU',cdU)
    a,b=arb(28).log(),arb(350).log(); N=40; I=arb(0); c=arb(56).log()
    f=lambda s:1/((-4*(s-c+Q(Fr(3,10)))).exp()+1+(4*(s-c-LL-Q(Fr(3,10)))).exp())*(1+GU*(-4*s).exp())*(KB*(-s).exp()).exp()*(2*p_*s).exp()
    ed=[a]+[arb((a+(b-a)*i/N).mid()) for i in range(1,N)]+[b]
    for i in range(1,N-1): I+=tint(f,ed[i],ed[i+1],10)
    I+=f(hull(a,ed[1]))*(ed[1]-a) if False else tint(f,arb(a.mid()),ed[1],10)+tint(f,ed[N-1],arb(b.mid()),10)+f(ser(a,1))[0]*(arb(0,arb(a.rad())))*2+f(ser(b,1))[0]*(arb(0,arb(b.rad())))*2
    for j in range(3): v=p_**(2*j)*cdU*cdU*I; R.row('QLinkL.Delta_in_%d'%j,v.lower(),v.upper(),lit(QH,'Delta_in_%d'%j))
    f=lambda s:1/((-4*(s+Q(Fr(3,10)))).exp()+1+(4*(s-LL-Q(Fr(3,10)))).exp())*(-2*s).exp(); I=arb(0)
    for i in range(-192,192): I+=tint(f,Q(Fr(i,16)),Q(Fr(i+1,16)),12)
    I+=hull(0,((arb(-24)+Q(Fr(6,5))).exp()/2+(arb(-72)+4*LL+Q(Fr(6,5))).exp()/6).upper()); R.row('QLinkL.int_W_em2s',I.lower(),I.upper(),lit(QH,'int_W_em2s'))
    R.row('QLinkL.int_W_integrable',None,None,None,status='HAND',note='[hand] 0<W e^{-2s}<=e^{2s+1.2} (s<0), <=e^{-6s+4l1+1.2} (s>0), continuous')
def hair():
    for nm,s in rows('LemmaU/NumUHair.lean','NumUHair'):
        m=re.fullmatch(r'Q\.(\w+) ≤ (\S+)',s)
        if m: v=lit(QH,m[1]); R.row('NumUHair.'+nm,v.lower(),v.upper(),Fr(m[2]),status='PASS' if lean_eq(m[1],m[2]) else None,note='literal identity'); continue
        m=re.fullmatch(r'(\S+) ≤ Q\.(\w+)',s)
        if m: v=lit(QH,m[2]); R.row('NumUHair.'+nm,v.lower(),v.upper(),Fr(m[1]),status='PASS' if lean_eq(m[2],m[1]) else 'FAIL',note='literal identity',sense='>=')
_q=None
def lean_eq(f,l):
    global _q
    if _q is None: _q=dict(re.findall(r'^  (\w+) := (\S+)$',strip_comments(open(ROOT+'LemmaU/QHLink.lean',encoding='utf-8').read()).split('def QHair ')[1].split('\ntheorem')[0].split('\ndef ')[0].split('\nstructure')[0],re.M))
    return Fr(_q[f])==Fr(l)
def sweeps():
    grid=[Fr(0)]; txt=lambda n:[Fr(z) for z in re.findall(r'[-\d.e]+',re.search(r'def '+n+r' : List ℝ := \[(.*?)\]',strip_comments(open(ROOT+'LemmaU/NumUHairSweeps.lean',encoding='utf-8').read()),re.S)[1])]
    grid=txt('uGrid'); ab=Eu.get('CWFlow.Hairclip.Step3.SA.abar'); ab=Q(ab) if not isinstance(ab,arb) else ab; print('abar',ab,'grid',len(grid),flush=True)
    assert all(a<b for a,b in zip(grid,grid[1:]))
    c28=1/arb(28)
    def base(t): y=(t*L2).exp()*28; return y,(GU/sq(sq(y))+1),(KB/y).exp()
    def fI(t): y,d,p=base(t); return S(t)*S1(t)*(2/L2)*d*p*y*c28
    def fE(t): y,d,p=base(t); z=28/y; return z*z*z*d*p
    def fX(t): y,d,p=base(t); return d*p*y*c28
    def frs(G):
        def f(t):
            y,d,p=base(t); m_=d*G-(1-4*ab)*GU
            if not bool(m_.v>=0): m_=J(m_.v.union(Z0+0) if not bool(m_.v<=0) else Z0+0,[x.union(Z0) for x in m_.g])
            return m_*sq(S(t))*p*y*c28/sq(sq(y))
        return f
    for sw,tl,f in (('SW_inn','ST_inn',fI),('SW_E','ST_E',fE),('SW_X','ST_X',fX),('SW_rs','ST_rs',frs(Q(Fr('3.4276835e5'))))):
        d=dict(rows('LemmaU/NumUHair.lean','NumUHair')); st=d[sw]; lst=st.split()[-1]; G=txt(lst); T=Fr(d[tl].split()[-1])
        assert len(G)+1==len(grid) and ('3.4276835e5' in st)==(sw=='SW_rs')
        # two-level sup: f enclosed on t-cells (mean value form, arb), W(z)=z/(z^2 BB+z+EE), z=(y/Y)^4, unimodal with maximum at z*=sqrt(EE/BB); float products with a 1e-12 outward factor
        import numpy as np
        bad=[];fail=[];mn=9;tot=0; bf,ef=float(BB),float(EE); zs=(ef/bf)**.5; W_=lambda z:z/(z*z*bf+z+ef); up=1+1e-12; N0_=4096; cache={}
        def fc(n,i):         # upper bound of f on [i/n,(i+1)/n]
            if (n,i) not in cache:
                c=arb((2*i+1))/(2*n); B=f(J(c+arb(0,1)/(2*n),[arb(1)])); m0=f(J(c,[Z0])).v; u=(m0+arb(0,1)*abs(B.g[0])/(2*n)).upper(); v=B.v.upper(); cache[n,i]=(float(u if not bool(v<u) else v)*up,float(m0))
            return cache[n,i]
        F0=np.array([fc(N0_,i)[0] for i in range(N0_)]); M0=np.array([fc(N0_,i)[1] for i in range(N0_)])
        def wsup(ylo,yhi,a_,b_): zl=(ylo/b_)**4/up; zh=(yhi/a_)**4*up; return W_(np.clip(zs,zl,zh))*up
        ye=28*2.0**(np.arange(N0_+1)/N0_); print(sw,'table',round(time.time()-R.t),flush=True)
        for i,C in enumerate(G):
            a_,b_,Cf=float(grid[i])*(1-1e-15),float(grid[i+1])*(1+1e-15),float(C)*(1-1e-15); g=F0*wsup(ye[:-1],ye[1:],a_,b_); ii=list(np.nonzero(~(g<=Cf))[0]); mx=float((M0*W_(((ye[:-1]+ye[1:])/2/((a_+b_)/2))**4)).max()); n=N0_; dep=0; Yc=[(a_,b_)]
            st=[(N0_,int(j),a_,b_) for j in ii]; done=True
            while st:
                n,j,u,v=st.pop(); tot+=1; y0,y1=28*2.0**(j/n)/up,28*2.0**((j+1)/n)*up; F_,M_=fc(n,j); mx=max(mx,M_*W_(((y0+y1)/2/v)**4),M_*W_(((y0+y1)/2/u)**4))
                if F_*wsup(y0,y1,u,v)<=Cf: continue
                if mx>Cf*(1+1e-9) or n>=N0_<<14: done=False; break
                if (v-u)/u>0.5/n: m=(u+v)/2; st+=[(n,j,u,m),(n,j,m,v)]
                else: st+=[(2*n,2*j,u,v),(2*n,2*j+1,u,v)]
            if len(cache)>200000: cache.clear()
            if not done: (fail if mx>Cf*(1+1e-9) else bad).append(i)
            mn=min(mn,1-mx/float(C))
            if i%200==0: print(sw,i,tot,mn,round(time.time()-R.t),flush=True)
        R.row('NumUHair.'+sw,None,None,None,status='FAIL' if fail else 'UNDECIDED' if bad else 'PASS',note='%d entries, %d failed, %d undecided %s; smallest (lit-value found)/lit %.2e; boxes %d'%(len(G),len(fail),len(bad),(fail+bad)[:5],mn,tot))
        YN=grid[-1]; YNL=[n for n in Lu.d if n.endswith('uYN')]; assert not YNL or bool(abs(Q(YN)-Q(Eu.get(YNL[0])))<1e-20); print('YN',YN,YNL)
        # W(ln(y/Y))<= e^{1.2}(y/Y)^4 , so f W (Y/YN)^4 <= f(y) e^{1.2} y^4/YN^4
        r=bnb(lambda x:f(x[0])*sq(sq((x[0]*L2).exp()*28))*(1/(EE*Q(YN)**4)),[(0,1)],T); rw('NumUHair.'+tl,r,T,'W<=e^{1.2}(y/Y)^4')
def outerl():
    for nm,s in rows('LemmaU/QLinkOuter.lean','QLinkOuter'):
        l=lit(QO,nm)
        if nm=='CXI':
            def f(x): O=outer(*x); H,e=cut(chij(x[0]),LL); return cxi(O,H,RP(*O[:4]))
        else:
            m=re.match(r'PwLe \(kKO (\w+) (\w+)\)',s); cs=comps(m[1]); Y=None if m[2]=='0' else L_(m[2])
            def f(x): O=outer(*x); H,e=cut(chij(x[0]),LL); return ker(cs,Y,H,e,RP(*O[:4]))*O[4]
        rw('QLinkOuter.'+nm,bnb(f,[(0,1),(0,1),(300000,600000),(0,1)],l),l)
if __name__=='__main__':
    todo=sys.argv[1:] or ['link','launch','ints','hair','outerl','sweeps']; selftest()
    for t in todo: R=Rep('numu_'+t); globals()[t]()
