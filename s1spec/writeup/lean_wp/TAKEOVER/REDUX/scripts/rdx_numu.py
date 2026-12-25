"""REDUX version of the rows of numu.py that used hand reductions: sweeps and tails (all variables by branch and bound in arb, tail = one compact cell in v=Y_N/Y),
sup of W by branch and bound (no unimodality), closed form rows by branch and bound.  Kernel formulas: id_kernel.py proves them equal to the Lean text.
usage: rdx_numu.py launch|closed|tails|sweep SW lo hi   ; NEG=1 : literal lowered by 1.5 percent (must fail)"""
import sys,os; os.environ.setdefault('INDEP_OUT','../REDUX/out'); H=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,os.path.join(H,'..','..','S1LINK','scripts'))
import numu; from numu import *
NEG=Fr(985,1000) if os.environ.get('NEG') else Fr(1); SUF='_neg' if os.environ.get('NEG') else ''
def rw(nm,r,l,note=''):
    st=None if r[1] is not None else ('FAIL' if bool(r[0]>Q(l)) else 'UNDECIDED'); R.row(nm,r[0],r[1],l,status=st,note=note+' boxes %d'%r[2])
_b=numu.bnb
def bnb(f,box,C,maxit=200000): return _b(f,[(arb(Q(a).lower()),arb(Q(b).upper())) for a,b in box],C,maxit)      # exact outward end points
def low(l): return (Fr(l)*NEG) if not isinstance(l,arb) else l*Q(NEG)
def launch():
    s=open(ROOT+'LemmaU/LaunchDefs.lean',encoding='utf-8').read().split('def LaunchLink',1)[1]; w=lambda x:(lambda z:z*(z*z*BB+z+EE).inv())(sq(sq(x[0])))
    for q,a,b,nm in re.findall(r'(c[23])True \(([^:]+) : ℝ\) \(([^:]+) : ℝ\) ≤ Q\.(\w+)',s):
        a,b=[Fr(z.replace(' ','')) for z in(a,b)]; l=low(lit(QH,nm))
        if q=='c2': rw('LaunchLink.'+nm,bnb(lambda x:c2f(*x),[(a,b),(28,60)],l),l); continue
        # c3: sum of five products; each wSup bounded by branch and bound to 1e-6 relative of a first bound
        t=arb(0);n=0
        for k_ in range(5):
            y=50*Fr(3,2)**k_; f=Q(Fr(3,2)*y/28)*(1+GU/Q(y)**4)*(KB/Q(y)).exp(); c=arb(0)
            u,v=Fr(y)/b,Fr(3,2)*y/a      # the ratio y/y_c ranges over [y0/b, y1/a]
            for i in range(65): z=(u+(v-u)*Fr(i,64))**4; c=c.max(arb((1/(EE/Q(z)+1+BB*Q(z))).lower()))
            while True:
                r=bnb(w,[(u,v)],c*(1+arb('1e-9'))+arb('1e-30')); n+=r[2]
                if r[1] is not None: break
                assert bool(r[0]>c); c=arb(r[0])
            t+=r[1]*f
        R.row('LaunchLink.'+nm,None,t.upper(),l,note='sup W by branch and bound, boxes %d'%n)
def closed():
    for nm in ('G1_Theta_phi','kap_Theta_phi'):
        l=low(lit(QH,nm)); sg={'Gamma1_Theta':0,'G1_Theta_phi':1,'kap_Theta_phi':2}[nm]
        def val(q):
            r=RP(*q); v={0:r[0]+q[3],1:r[0],2:r[0]-4}[sg]; return v
        def c1(x): de=(EE+x[0]+sq(x[0])*BB).inv(); G=sq(sq(x[1]))*GU; return val((de*EE,sq(x[0])*BB*de,G*(G+1).inv(),x[1]*KB))
        def c2(x): z=sq(sq(x[0])); de=(sq(z)*EE+z+BB).inv(); e=x[1]*x[0]*(1/arb(56)); G=sq(sq(e))*GU; return val((sq(z)*EE*de,de*BB,G*(G+1).inv(),e*KB))
        r=[bnb(lambda x:f(x)*s_,b,l) for f,b in ((c1,[(0,Fr(1,16)),(0,Fr(1,28))]),(c2,[(0,2),(0,1)])) for s_ in (1,-1)]
        rw('QLinkL.'+nm,(max((z[0] for z in r),key=float),None if any(z[1] is None for z in r) else max((z[1] for z in r),key=float),sum(z[2] for z in r)),l,'both signs, charts z=e^{4sigma} in [0,1/16], e<=1/28 and r=e^{-sigma} in [0,2]')
def gamma1():
    """|4(P-Q-R)| <= 4 with equality in the limit: 1-P+Q+R >= 0 since 0<P<=1; 1+P-Q-R >= 0 as follows.  Chart z=e^{4sigma}<=1/16, e^{-s}<=1/28: direct.
    Chart r=e^{-sigma}<=2, z=r^4, R <= G = GU (x r/56)^4 <= GU z/56^4 and 1+P-Q = z(2 z EE+1)/(z^2 EE+z+BB): h = GU/56^4 (z^2 EE+z+BB) - (2 z EE+1) <= 0 on [0,16]."""
    l=lit(QH,'Gamma1_Theta'); print('literal',l)
    def c1(x): de=(EE+x[0]+sq(x[0])*BB).inv(); G=sq(sq(x[1]))*GU; return sq(x[0])*BB*de+G*(G+1).inv()-de*EE
    r=bnb(c1,[(0,Fr(1,16)),(0,Fr(1,28))],1); s=bnb(lambda x:(sq(x[0])*EE+x[0]+BB)*(Q(GU)/arb(56)**4)-x[0]*EE*2-1,[(0,16)],0)
    ok=r[1] is not None and s[1] is not None; R.row('QLinkL.Gamma1_Theta',None,arb(4) if ok else None,l if NEG==1 else 3.94,note='sup = 4 is a limit; Q+R-P <= %.6f in chart I, h <= %.6f in chart II'%(float(r[1]),float(s[1])))
def setup():
    global grid,txt,ab; src=strip_comments(open(ROOT+'LemmaU/NumUHairSweeps.lean',encoding='utf-8').read()); txt=lambda n:[Fr(z) for z in re.findall(r'[-\d.e]+',re.search(r'def '+n+r' : List ℝ := \[(.*?)\]',src,re.S)[1])]
    grid=txt('uGrid'); ab=Eu.get('CWFlow.Hairclip.Step3.SA.abar'); ab=Q(ab) if not isinstance(ab,arb) else ab; assert all(a<b for a,b in zip(grid,grid[1:])) and grid[0]>0
il=1/L2
def lg(x): i=1/x.v; return J((x.v).log(),[z*i for z in x.g])
def SF(t): return sq(t)*t*(t*(t*6-15)+10)
def S1F(t): return sq(t*(1-t))*30
def F(nm,G=None):
    def base(y): return GU/sq(sq(y))+1,(KB/y).exp()
    def fI(y): d,p=base(y); t=lg(y/28)*il; return SF(t)*S1F(t)*(2*il)*d*p*y/28
    def fE(y): d,p=base(y); z=28/y; return z*z*z*d*p
    def fX(y): d,p=base(y); return d*p*y/28
    def fR(y):
        d,p=base(y); t=lg(y/28)*il; m=d*G-(1-4*ab)*GU
        if not bool(m.v>=0): m=J(m.v.union(Z0) if not bool(m.v<=0) else Z0+0,[x.union(Z0) for x in m.g])
        return m*sq(SF(t))*p*y/28/sq(sq(y))
    return dict(fInn=fI,fE=fE,fX=fX,fRs=fR)[nm]
def txt0(n): return Fr(re.search(r'def '+n+r' : ℝ := (\S+)',strip_comments(open(ROOT+'LemmaU/NumUHairSweeps.lean',encoding='utf-8').read()))[1])
def fields():
    d=dict(rows('LemmaU/NumUHair.lean','NumUHair')); o=[]
    for k_ in ('inn','E','X','rs'):
        a=re.fullmatch(r'SweepList (?:\((fRs) (\S+)\)|(\w+)) uGrid (\w+)',d['SW_'+k_]); b=re.fullmatch(r'SweepTail (?:\((fRs) (\S+)\)|(\w+)) (\S+) (\S+)',d['ST_'+k_]); assert a and b,(d['SW_'+k_],d['ST_'+k_])
        assert a[1]==b[1] and a[2]==b[2] and a[3]==b[3]; o.append((k_,F(a[1] or a[3],Q(Fr(a[2])) if a[2] else None),a[4],b[4],Fr(b[5])))
    return o
def tails():
    setup()
    for k_,f,_,yn,T in fields():
        YN=grid[-1]; e=txt0(yn); assert (e if isinstance(e,Fr) else Fr(e) if isinstance(e,int) else None)==YN or bool(e==Q(YN)) or bool(abs(e-Q(YN))<=arb('1e-20')); T=low(T); N4=1/Q(YN)**4
        # W(ln(y/Y)) (Y/YN)^4 = (y^4/YN^4) / (EE + z + BB z^2), z = v^4 y^4/YN^4, v = YN/Y in [0,1]; v=0 is the limit Y=infinity
        def g(x): w=sq(sq(x[0]))*N4; z=sq(sq(x[1]))*w; return f(x[0])*w*(EE+z+BB*z*z).inv()
        rw('NumUHair.ST_'+k_,bnb(g,[(28,56),(0,1)],T),T,'all y in [28,56], v=YN/Y in [0,1]')
def sweep(k0,lo,hi):
    setup(); lo,hi=int(lo),int(hi)
    for k_,f,nm,_,_2 in fields():
        if k_!=k0: continue
        G=txt(nm); assert len(G)+1==len(grid); hi=min(hi,len(G)); bad=[];mn=9;tot=0
        def g(x): z=sq(sq(x[0]/x[1])); return f(x[0])*z*(z*z*BB+z+EE).inv()
        for i in range(lo,hi):
            C=low(G[i]); r=bnb(g,[(28,56),(grid[i],grid[i+1])],C,20000); tot+=r[2]
            if r[1] is None: bad.append((i,'FAIL' if bool(r[0]>Q(C)) else 'UNDECIDED'))
            else: mn=min(mn,float(1-r[0]/Q(C)))
            if i%50==0: print(k_,i,tot,mn,len(bad),round(time.time()-R.t),flush=True)
            if NEG!=1 and len(bad)>5: break
        R.row('NumUHair.SW_%s[%d:%d]'%(k_,lo,hi),None,None,None,status='PASS' if not bad else bad[0][1],note='%d entries, %d not proved %s; smallest (literal - attained)/literal %.2e; boxes %d'%(hi-lo,len(bad),bad[:3],mn,tot))
if __name__=='__main__':
    a=sys.argv[1:]; R=numu.R=Rep('rdx_numu_'+'_'.join(a)+SUF); globals()[a[0]](*a[1:])
