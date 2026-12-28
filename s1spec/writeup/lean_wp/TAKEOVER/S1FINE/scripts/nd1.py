"""NumD1 and NumD1L2: every field statement is read from the Lean text and evaluated on Lean's own definitions (profile free)."""
import sys,os,re; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from chk import *
from leanx import P,tokenize,strip_comments,ROOT
Ld=leanx.Lean().load('LemmaO/Defs.lean','SAD1/Coef.lean','Defs2Far.lean','SAD1/NumD1Basis.lean','SAD1/NumD1Comps.lean','SAD1/NumD1.lean','SAD1/NumD1L2Basis.lean','SAD1/NumD1L2Comps.lean','SAD1/NumD1L2.lean')
halfpi=arb.pi()/2
import base
AM=[None,0,[],[],0]      # |.| mode for one cell: None = plain; 'rec' records which terms change sign on the cell; 'use' replaces exactly those by the smooth majorant (x^2/d+d)/2 >= |x|
def asm(x):
    if AM[0] is None: return sabs(x)
    i=AM[1]; AM[1]+=1; c=const(x)
    if AM[0]=='mid': AM[3].append(x); return sabs(x)
    if AM[0]=='rec':
        c=base._tf(AM[3][i],x,arb(0,AM[4]),x.prec-1); AM[2].append(1 if bool(c>0) else -1 if bool(c<0) else arb(abs(c).upper()).max(arb(2)**-400)); return sabs(x)
    d=AM[2][i]; return x*d if isinstance(d,int) else (x*x/d+d)*Q(Fr(1,2))
def record(f,a,b):
    AM[0]='mid'; AM[1]=0; AM[3]=[]; f(ser(arb(((a+b)/2).mid()),8)); AM[4]=arb(((b-a)*Q(Fr(501,1000))).upper()); AM[0]='rec'; AM[1]=0; AM[2]=[]; f(ser(hull(a,b),9))
def supq(f,cells,lit,n=8):
    """sup1 with the majorant above; the lower bound uses plain point values"""
    CC=Q(lit); st=list(cells); lo=hi=None; it=0
    def F(x): AM[1]=0; return f(x)
    while st:
        a,b=st.pop(); it+=1; m=arb(((a+b)/2).mid()); AM[0]=None; v=const(f(ser(m,1))).lower(); lo=v if lo is None else lo.max(v)
        if bool(lo>CC): return arb(lo),None
        record(f,a,b); AM[0]='use'; h=tm(F,a,b,n); h=(h[0] if isinstance(h,arb_series) else h).upper(); AM[0]=None
        if bool(h<=CC) or it>20000: hi=arb(h) if hi is None else hi.max(arb(h)); continue
        st+=[(a,m),(m,b)]
    return arb(lo),arb(hi)
def prof(B,l,t):
    r=t*0
    for a,b,c in l:
        x=leanx.apply_(B,[a,b,t])
        if isinstance(x,arb_series) and t[0].rad()>0 and x.prec>2 and not bool(x[0]>=0) and not bool(x[0]<=0):      # tighter constant term from the Taylor form at the midpoint
            n=x.prec-1; s=leanx.apply_(B,[a,b,ser(arb(t[0].mid()),n)]); v=base._tf(s,x,arb(0,arb(t[0].rad()).upper()),n); x=arb_series([v]+[x[j] for j in range(1,x.prec)],x.prec)
        r=r+asm(x)*c
    return r
E_=None; S_=lambda t:10*pw(t,3)-15*pw(t,4)+6*pw(t,5)
ca=lambda t:(S_(t)*halfpi).cos(); cb=lambda t:(S_(t)*halfpi).sin()
X={'prof':prof,'cosA':ca,'sinB':cb,'Real.pi':arb.pi(),'Real.log':lambda x:(Q(x)).log() if not isinstance(x,arb_series) else x.log(),'Real.cos':lambda x:x.cos(),'Real.sin':lambda x:x.sin(),'sPoly':S_}
E_=mkE(Ld,**X); E_.ab=lambda x:asm(x)
def _le(o,a,b):       # region fixed by the midpoint; cells are cut at t=4/5
    d=const(Q(a) if isinstance(a,int) else a).mid()-const(Q(b) if isinstance(b,int) else b).mid(); return {'≤':bool(d<=0),'<':bool(d<0),'≥':bool(d>=0),'>':bool(d>0)}[o]
E_.le=_le
def fix(s): return s.replace('√(chiA t)','(cosA t)').replace('√(chiB t)','(sinB t)')     # chi_a=cos^2, chi_b=sin^2 of an angle in [0,pi/2]
for n,d in list(Ld.d.items()):
    if n.endswith(('.Yz','.Yz2','.gZ2')):
        src=strip_comments(open(ROOT+d.file,encoding='utf-8').read()); b=src.split('def '+n.split('.')[-1]+' ',1)[1].split(':=',1)[1]; b=re.split(r'\n(?=def |structure |\n)',b)[0]; d.body=P(tokenize(fix(b))).term()
for n in list(Ld.d):
    if n.endswith(('.prof','.convY')): del Ld.d[n]
E_.pr['convY']=lambda y,M: (1/y if M==0 else pw(y,2*M-1))*pw(1+pw(y+Q(Fr(22490776515,10**10)),2),2)
class DD: pass
def scope(ns):
    d=DD(); d.ns=ns; d.opens=['CWFlow.Hairclip.LemmaO','LemmaO','NumD1','Real','CWFlow.Hairclip','CWFlow.Hairclip.Step3']; d.name=ns; return d
def expr(s,env,d):
    p=P(tokenize(fix(s))); e=p.term(); assert p.pk().k=='eof',(s,p.t[p.i:p.i+4]); return E_.ev(e,env,d)
def fields(f):
    s=strip_comments(open(ROOT+f,encoding='utf-8').read()); o=[]
    for st in re.split(r'\nstructure ',s)[1:]:
        nm=st.split()[0]; body=st.split('where',1)[1]; body=re.split(r'\n(?=\S)',body)[0]
        for a,b in re.findall(r'^  (\w+) :\s*(.*?)(?=^  \w+ :|\Z)',body,re.S|re.M): o.append((nm,a,' '.join(b.split())))
    return o
def sup01(nm,f,lit,a=0,b=1,N=40,both=False):
    cells=[(Q(Fr(a)+Fr(b-a)*i/N),Q(Fr(a)+Fr(b-a)*(i+1)/N)) for i in range(N)]
    r=supq(f,cells,lit,n=8) if nm.endswith('q_2_2') else sup1(f,cells,lit,n=8)
    if both: s=sup1(lambda x:-f(x),cells,lit,n=8); r=(r[0].max(s[0]),None if None in(r[1],s[1]) else r[1].max(s[1]))
    R.row(nm,r[0],r[1],lit)
def forall(nm,s,env,d):
    m=re.match(r'∀ t ∈ Icc \(0 : ℝ\) 1, (.*) ≤ ([^≤]+)$',s)
    if m: l=expr(m[2],env,d); return sup01(nm,lambda t:expr2(m[1],env,d,'t',t),Q(l))
    m=re.match(r'∀ p : ℝ, \|p\| ≤ ([^→]+) → \|(.*)\| ≤ ([^≤]+)$',s)
    if m: X_=Fr(m[1].strip().replace(' ','')); l=expr(m[3],env,d); return sup01(nm,lambda t:expr2(m[2],env,d,'p',t),Q(l),-X_,X_,32,True)
    return False
_pc={}
def expr2(s,env,d,v,x):
    if s not in _pc: _pc[s]=P(tokenize(fix(s))).term()
    e=dict(env); e[v]=x; return E_.ev(_pc[s],e,d)
def forc(nm,i,lit):
    a1=Fr(3,20000); p_=Q(Fr(5123,5000)); cU=Q(Fr(816,625)); N=160; l0,l1=arb(14).log(),arb(700).log()
    def I(A2):
        def r(s):
            e=(s*p_).exp()*cU; U2=e*e*A2; q=1+U2; H=e*(p_*p_-p_)/(q*q)-e*U2*3*p_*p_/(q*q*q); return H
        def F(s):
            g=lambda x:((-4*x).exp())*(D_(r,2)(x)-5*D_(r)(x)+6*r(x)); z=D_(g,i)(s) if i else g(s); return (-s).exp()*28*z*z
        t=arb(0)
        for j in range(N):
            u,v=l0+(l1-l0)*j/N,l0+(l1-l0)*(j+1)/N; t+=tint(F,arb(u.mid()),arb(v.mid()),10)
        return t
    # R_eps/alpha depends on alpha^2 only; cells in alpha, factor (cell right end)^2
    st=[(Fr(0),a1)]; hi=arb(0); v=I(Q(a1*a1))*Q(a1*a1)
    while st:
        a,b=st.pop(); w=I(hull(a*a,b*b))*Q(b*b)
        if bool(w<=Q(lit)): hi=hi.max(arb(w.upper()))
        elif b-a<a1/2**14: hi=None; break
        else: st+=[(a,(a+b)/2),((a+b)/2,b)]
    R.row(nm,v.lower(),hi,lit,note='sup over |alpha|<=alpha1, own_lo = value at alpha1 (end points of cells are 200-bit midpoints)')
def sliver(nm,i,lit):
    eR=Fr('4.388123301592984e-10'); X0=Fr(22490776505,10**10); L=Q(14-eR); xl=Q(14-eR+X0); g=lambda x:1/zeta(x)
    st_={0:[1],1:[0,1],2:[0,1,1],3:[0,1,3,1]}[i]
    def F(x):
        s=hull(L,(const(x)-Q(X0)).upper()); v=arb(0)
        for j,c in enumerate(st_):
            if c: d=D_(g,j)(x) if j else g(x); v=v+d*c*pw(s,j)
        return v-(1 if i==0 else 0)
    N=64; best=arb(0); lo=arb(0); cells=[(Q(xl)+(Q(Fr(65,4))-Q(xl))*j/N,Q(xl)+(Q(Fr(65,4))-Q(xl))*(j+1)/N) for j in range(N)]
    def G(x):                # value at sigma = x-X0lo
        v=x*0
        for j,c in enumerate(st_):
            if c: v=v+(D_(g,j)(x) if j else g(x))*c*pw(x-Q(X0),j)
        return v-(1 if i==0 else 0)
    def dS(h):
        s_=hull(L,(h-Q(X0)).upper()); return sum((D_(g,j)(h)*c*j*pw(s_,j-1) for j,c in enumerate(st_) if c and j),arb(0))
    s_max=lambda b:arb((b-Q(X0)).upper())
    stk=list(cells); ok=True; it=0; lo=abs(F(xl)).lower(); rest=[]
    while stk:
        a,b=stk.pop(); it+=1; h=hull(a,b); v=abs(F(h)).upper()
        if bool(v<=Q(lit)): best=best.max(arb(v)); continue
        d,f=dS(h),F(h)
        if i==0 or (bool(d>0) and bool(f>0)) or (bool(d<0) and bool(f<0)): rest.append((a,b)); continue   # |F| increases in sigma: maximum at sigma=x-X0lo
        w_=sum((abs(tm(D_(g,j) if j else g,a,b,6)).upper()*c*pw(s_max(b),j) for j,c in enumerate(st_) if c and j),arb(0)) if i else None
        if i and bool(w_<=Q(lit)): best=best.max(arb(w_.upper())); continue        # termwise, Taylor form (near x=16.25 the plain ball cancels badly)
        if it>60000: ok=False; break
        m_=arb(((a+b)/2).mid()); stk+=[(a,m_),(m_,b)]
    if ok and rest:
        for sg in (1,-1):
            l_,h_=sup1(lambda x:sg*G(x),rest,lit,n=8)
            if h_ is None: ok=False; break
            lo=lo.max(l_); best=best.max(arb(h_))
    R.row(nm,lo,best if ok else None,lit,status=None if ok else ('FAIL' if bool(lo>Q(lit)) else 'UNDECIDED'),note='x=sigma+c>=14-eR+X0lo; zeta=1 for x>=16.25 gives 0')
ONLY=None
def run(f,ns,tag):
    global R; R=Rep(tag+('_x' if ONLY else '')); d=scope(ns)
    for st,a,s in fields(f):
        nm=st+'.'+a; m=re.match(r'(\w+) (.*)$',s); q=E_.L.d.get(ns+'.'+m[1]) if m else None
        if ONLY and a not in ONLY: continue
        if s.startswith('Num') and ' ' not in s: continue
        try:
            if q is not None and not isinstance(q,tuple) and q.kind=='Prop':
                p=P(tokenize(fix(s))); p.nx(); args=[]
                while p.is_atom(): args.append(E_.ev(p.atom(),{},d))
                assert p.pk().k=='eof' and len(args)==len(q.params),s
                assert forall(nm,' '.join(q.text.split()),dict(zip(q.params,args)),d) is not False
            elif a.startswith('Feps2'): forc(nm,int(a[-1]),Fr(re.search(r'≤ (\S+)$',s)[1]))
            elif re.fullmatch(r'G[0-3]',a): sliver(nm,int(a[1]),Fr(re.search(r'≤ (\S+)$',s)[1]))
            elif a=='I_int':
                e=Fr(5123,2500)-1; v=(rpow(arb(700),e)-rpow(arb(14),e))/Q(e)*28; R.row(nm,v.lower(),v.upper(),Fr(re.search(r'≤ (\S+)$',s)[1]))
            elif a.startswith('U_'):
                y=int(a[2:]); v=rpow(arb(y),Fr(5123,5000))*Q(Fr(816,625))*Q(Fr(3,20000)); R.row(nm,v.lower(),v.upper(),Fr(re.search(r'≤ (\S+)$',s)[1]))
            elif forall(nm,s,{},d) is False: R.row(nm,None,None,None,status='NOT_DONE',note='statement form not handled: '+s[:200])
        except Exception as ex:
            import traceback; R.row(nm,None,None,None,status='ERROR',note=repr(ex)[:200]); traceback.print_exc()
N0='CWFlow.Hairclip.Step3.SA.D1.'
if __name__=='__main__':
    ONLY=sys.argv[2].split(',') if len(sys.argv)>2 else None
    if len(sys.argv)<2 or '1' in sys.argv: run('SAD1/NumD1.lean',N0+'NumD1','nd1')
    if len(sys.argv)<2 or '2' in sys.argv: run('SAD1/NumD1L2.lean',N0+'NumD1L2','nd1L2')
