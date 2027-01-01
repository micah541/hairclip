"""NumUFin (Redux2/NumUFin.lean): rows whose shape differs from S1FINE/scripts/numu.py.
 wt   : G2, G3, kap2 on the two compact charts of WtTab  (Gamma1, G1, kap are proved in Lean, KerGam.lean)
 cpr  : |P7 (cpC j) t| on [100/101,1], coefficients by the recursion stp of KerMisc.lean
 c3   : C3Tab: explicit w_k with Wz <= w_k on the cell, then the finite sum
 qd   : qD with n=80 terms of Wz and the exact geometric tail of the Lean text
 intw : int_W_em2s with R=12
 sw   : SweepList: sup over (y,Y) cells by interval evaluation of W only (no unimodality), f by the mean value form
The kernel rows (InnerTab, OuterTab, CetaTab, CxiTab, LmaxTab), c2, CA_D, Fa, Fb, Delta_in, ST_* have the shape of numu.py: rerun with it.  NEG=1: literals times 0.9999 (cpr, sw: 0.99)."""
import sys,os; D=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,os.path.join(D,'..','..','S1FINE','scripts'))
import numu as N; from numu import *
NEG=os.environ.get('NEG'); L=lambda n,f=Fr(9999,10000):(lambda v:v*Q(f) if NEG else v)(lit(QH,n)); lead=Q(1)
def row(nm,r,l,note=''): st=None if r[1] is not None else ('FAIL' if bool(r[0]>l) else 'UNDECIDED'); R.row('NumUFin.'+nm,r[0],r[1],l,status=st,note=note+' boxes %d'%r[2])
def wt():
    for nm,val in (('G2_Theta_phi',lambda r:abs(r[1])),('G3_Theta_phi',lambda r:abs(r[2])),('kap2_Theta_phi',lambda r:r[1]-r[0]*8+16)):
        def c1(x):
            A=x[0]*0+EE; b=sq(x[0])*BB; de=(A+x[0]+b).inv(); G=sq(sq(x[1]))*GU; return val(RP(A*de,b*de,G*(G+1).inv(),x[1]*KB))
        def c2(x):
            z=sq(sq(x[0])); a=sq(z)*EE; de=(a+z+BB).inv(); e=x[1]*x[0]*(1/arb(56)); G=sq(sq(e))*GU; return val(RP(a*de,de*BB,G*(G+1).inv(),e*KB))
        l=L(nm); a=bnb(c1,[(0,Fr(1,16)),(0,Fr(1,28))],l); b=bnb(c2,[(0,2),(0,1)],l)
        row(nm,(a[0].max(b[0]),None if None in(a[1],b[1]) else a[1].max(b[1]),a[2]+b[2]),l)
def cpr():
    p_=Fr(5123,5000)
    def stp(c,a): z=[(p_-c-2*p_*j)*a[j-2]+(2*p_*(j-1)*a[j-3] if j>2 else 0) for j in range(2,7)]; return z+[2*p_*6*a[4]]
    a=[p_**2-p_-3*p_**2,3*p_**2,Fr(0),Fr(0),Fr(0),Fr(0)]; a=stp(2,stp(3,a))
    for n in range(3):
        l=L('cprime_%d'%n,Fr(99,100)); f=lambda t:sum((pw(t,j+2)*Q(v) for j,v in enumerate(a)),arb(0)); g=[(Q(Fr(100,101)+Fr(i,101*16)),Q(Fr(100,101)+Fr(i+1,101*16))) for i in range(16)]
        b=[sup1(lambda x:sg*f(x),g,l,n=6) for sg in (1,-1)]; row('cprime_%d'%n,(b[0][0].max(b[1][0]),None if None in(b[0][1],b[1][1]) else b[0][1].max(b[1][1]),32),l); a=stp(4,a)
Wz=lambda z:sq(sq(z))*(sq(sq(sq(z)))*BB+sq(sq(z))+EE).inv()
WE=(arb(6)/5).exp()
def c3():
    s=open(ROOT+'LemmaU/LaunchDefs.lean',encoding='utf-8').read().split('def LaunchLink',1)[1]
    for w,a,b,nm in re.findall(r'(c[23])True \(([^:]+) : ℝ\) \(([^:]+) : ℝ\) ≤ Q\.(\w+)',s):
        if w=='c2': continue
        a,b=[Fr(z.replace(' ','')) for z in (a,b)]; l=L(nm); t=arb(0); tot=0; ws=[]
        for i in range(5):
            y=50*Fr(3,2)**i; box=[(y/b,Fr(3,2)*y/a)]; v=bnb(lambda x:Wz(x[0]),box,2)[0]; zs_=Fr(float((Q(EE)/Q(BB)).root(8))); m=max(float(Wz(J(Q(z),[Z0])).v) for z in list(box[0])+([zs_] if box[0][0]<zs_<box[0][1] else [])); w_=Fr(int(m*(1+2e-9)*2**60),2**60)
            r=bnb(lambda x:Wz(x[0]),box,w_); assert r[1] is not None,(nm,i,m); ws.append(w_); tot+=r[2]; t+=Q(w_*Fr(3,2)*y/28)*(1+Q(Fr(361147)/y**4))*(KB/Q(y)).exp()
        R.row('NumUFin.'+nm,None,t.upper(),l,note='w=%s boxes %d'%([float(z) for z in ws],tot))
def qd():
    t=sum((Wz(J(Q(Fr(350,56)*Fr(3,2)**i),[Z0])).v for i in range(80)),arb(0)); tail=WE*Q((Fr(56,350)*Fr(3,2))**4*Fr(16,81)**80/(1-Fr(16,81))); wm=Eu.get([z for z in Lu.d if z.split('.')[-1]=='wminU'][0]); wm=Q(wm) if not isinstance(wm,arb) else wm
    v=(1+Q(Fr(361147,350**4)))*(KB/350).exp()*(t+tail)/wm; R.row('NumUFin.qD',None,v.upper(),L('qD'),note='n=80; wminU=%s'%wm)
def intw():
    f=lambda s:1/((-4*(s+Q(Fr(3,10)))).exp()+1+(4*(s-LL-Q(Fr(3,10)))).exp())*(-2*s).exp(); I=sum((tint(f,Q(Fr(i,16)),Q(Fr(i+1,16)),12) for i in range(-192,192)),arb(0))
    v=I+(Q(Fr(6,5))-24).exp()/2+(4*LL+Q(Fr(6,5))-72).exp()/6; R.row('NumUFin.int_W_em2s',None,v.upper(),L('int_W_em2s'),note='R=12')
def sw():
    src=open(N.__file__,encoding='utf-8').read(); i=src.index('def sweeps():'); j=src.index('\ndef outerl'); s=src[i:j]
    a="def wsup(ylo,yhi,a_,b_): zl=(ylo/b_)**4/up; zh=(yhi/a_)**4*up; return W_(np.clip(zs,zl,zh))*up"; assert a in s
    s=s.replace(a,"def wsup(ylo,yhi,a_,b_): zl=(ylo/b_)**4/up; zh=(yhi/a_)**4*up; return up/(1+zl*bf/up+ef/up/zh)*up").replace("a_,b_,Cf=float(grid[i])*(1-1e-15),float(grid[i+1])*(1+1e-15),float(C)*(1-1e-15)","a_,b_,Cf=float(grid[i])*(1-1e-15),float(grid[i+1])*(1+1e-15),float(C)*(1-1e-15)*%s"%('.99' if NEG else '1')).replace("'NumUHair.'","'NumUFin.'")
    N.R=R; exec(s,N.__dict__); N.sweeps()
if __name__=='__main__':
    for t in sys.argv[1:] or ['wt','cpr','c3','qd','intw','sw']: R=Rep('ufin_'+t+('_neg' if NEG else '')); globals()[t]()
