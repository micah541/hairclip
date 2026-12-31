"""Certified row for NumD1.NumSliver G0..G3 as repaired (X0lo <= c <= 26).  Both intervals (c and sigma), the order and the literal are read from
SAD1/NumD1.lean; nothing about the domain is typed here.  Statement: |sum_j S(i,j) sigma^j g^(j)(sigma+c) - delta_i0| <= lit, g = 1/zeta (Lean: x^-1 = 0 at 0),
S(i,j) Stirling numbers (sDer i F (log sigma), sigma > 0).
x = sigma+c is split at the joints 16.25, 57, 60 of zeta.  [16.25,57]: zeta = 1, value 0.  Below 16.25: all sigma in [sa, min(sb, x-ca)] on every x-cell.
Beyond 57 the row can only FAIL or stay UNDECIDED.  usage: sliver_cert.py [neg]"""
import sys,os,re,json,hashlib
sys.path.insert(0,'/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/S1FINE/scripts')
from chk import *
from leanx import P,tokenize,strip_comments,ROOT
import base
FILE=ROOT+'SAD1/NumD1.lean'; SRC=open(FILE,encoding='utf-8').read()
Ld=leanx.Lean().load('SA/Consts.lean','TipRay/ChartNum.lean','SAD1/NumD1.lean') ; E=mkE(Ld)
class D: ns='CWFlow.Hairclip.Step3.SA.D1.NumD1'; opens=['CWFlow.Hairclip.Step3.SA','CWFlow.Hairclip.Step3','CWFlow.Hairclip']; name='sliver'
def val(s): v=E.ev(P(tokenize(s)).term(),{},D); return Q(v) if isinstance(v,int) else v
def clause(i):
    s=strip_comments(SRC); m=re.search(r'\n  G%d : (.*)'%i,s); t=m[1].strip()
    m=re.fullmatch(r"∀ c : ℝ, (\S+) ≤ c → c ≤ (\S+) → ∀ σ ∈ Icc \((.+?)\) \((.+?)\), \|sDer (\d) \(fun σ' => \(Step3\.zeta \(σ' \+ c\)\)⁻¹\) \(Real\.log σ\) - \(if (\d) = 0 then 1 else 0\)\| ≤ (\S+)",t)
    assert m and m[5]==m[6]==str(i),t
    return t,val(m[1]),val(m[2]),val(m[3]),val(m[4]),Fr(m[7])
ST={0:[1],1:[0,1],2:[0,1,1],3:[0,1,3,1]}
J1,J2,J3=Q(Fr(65,4)),Q(57),Q(60)
g=lambda x:1/zeta(x)
def row(i,ca,cb,sa,sb,lit):
    st=ST[i]; L=Q(lit); assert bool(sa>0) and bool(sa<=sb) and bool(ca<=cb)
    xl,xr=sa+ca,sb+cb; best=arb(0); lo=arb(0); reg=[]
    if bool(xr>J2):                       # the outer ramp is reached: evaluate there, no certificate possible in this branch
        for q in range(0,21):
            for s_ in (sa,sb):
                x=s_+ca+(cb-ca)*q/20
                if not bool(x>J2): continue
                if bool(x>=J3): v=arb(1 if i==0 else 0)
                else: v=abs(sum(((D_(g,j)(x) if j else g(x))*c*pw(s_,j) for j,c in enumerate(st) if c),arb(0))-(1 if i==0 else 0))
                if bool(v>L): return dict(status='FAIL',own_lo=float(v),at=dict(sigma=float(s_),x=float(x)))
        return dict(status='UNDECIDED',note='x reaches %s > 57'%float(xr))
    if bool(xr>=J1): reg.append('[%.6f,%.6f] zeta=1'%(max(float(xl),16.25),float(xr)))
    if bool(xl>=J1): return dict(status='PASS',own_hi=0.0,regions=reg)
    # exact constancy on [16.25,57] : both smoothstep arguments are >= 1 there
    assert bool((J1-Q(Fr(41,4)))/6>=1) and bool((J3-J2)/3>=1) and bool(zeta(hull(J1,J2)) >= 1) and bool(zeta(hull(J1,J2))<=1)
    b_=min(J1,xr,key=float); N=64; cells=[(xl+(b_-xl)*j/N,xl+(b_-xl)*(j+1)/N) for j in range(N)]; reg.append('[%.6f,%.6f] inner ramp'%(float(xl),float(b_)))
    smax=lambda b:min(arb((b-ca).upper()),arb(sb.upper()),key=float); smin=lambda a:max(arb((a-cb).lower()),arb(sa.lower()),key=float)
    def G(x): 
        v=x*0
        for j,c in enumerate(st):
            if c: v=v+(D_(g,j)(x) if j else g(x))*c*pw(x-ca,j)
        return v-(1 if i==0 else 0)
    lo=max((abs(const(G(ser(xl+(b_-xl)*q/200,1)))).lower() for q in range(200) if bool(xl+(b_-xl)*q/200-ca<=sb)),key=float)
    stk=list(cells); it=0; rest=[]
    while stk:
        a,b=stk.pop(); it+=1; h=hull(a,b); s=hull(smin(a),smax(b)); dv=[D_(g,j)(h) if j else g(h) for j in range(i+1)]
        F=sum((dv[j]*c*pw(s,j) for j,c in enumerate(st) if c),arb(0))-(1 if i==0 else 0)
        if bool(abs(F)<=L): best=best.max(arb(abs(F).upper())); continue
        dS=sum((dv[j]*c*j*pw(s,j-1) for j,c in enumerate(st) if c and j),arb(0))
        if i==0 or (bool(dS>0) and bool(F>0)) or (bool(dS<0) and bool(F<0)): rest.append((a,b)); continue      # |F| increases with sigma: worst at sigma = x-ca
        w=sum((abs(tm(D_(g,j),a,b,6)).upper()*c*pw(smax(b),j) for j,c in enumerate(st) if c and j),arb(0))
        if bool(w<=L): best=best.max(arb(w.upper())); continue
        if it>60000: return dict(status='UNDECIDED')
        m=arb(((a+b)/2).mid()); stk+=[(a,m),(m,b)]
    for sg in (1,-1):
        if rest:
            l_,h_=sup1(lambda x:sg*G(x),rest,lit,n=8)
            if h_ is None: return dict(status='FAIL' if bool(l_>L) else 'UNDECIDED',own_lo=float(l_))
            best=best.max(arb(h_))
    assert best.is_finite() and bool(best<=L); return dict(status='PASS',own_lo=float(lo),own_hi=float(best),regions=reg,boxes=it,ratio=float(best/L))
if __name__=='__main__':
    out=dict(file=FILE,sha256=hashlib.sha256(SRC.encode()).hexdigest(),args=sys.argv,rows=[]); ok=True
    for i in range(4):
        t,ca,cb,sa,sb,lit=clause(i); r=row(i,ca,cb,sa,sb,lit); r.update(field='NumSliver.G%d'%i,clause=t,c=[ca.str(20),cb.str(20)],sigma=[sa.str(20),sb.str(20)],lit=str(float(lit))); out['rows'].append(r); print(r,flush=True); ok&=r['status']=='PASS'
        for nm,a in (('c=44',(Q(44),Q(44),sa,sb,lit)),('c up to 44',(ca,Q(44),sa,sb,lit)),('c=100',(Q(100),Q(100),sa,sb,lit)),('literal*0.99',(ca,cb,sa,sb,lit*Fr(99,100))),('c from 2.2',(Q(Fr(22,10)),cb,sa,sb,lit))):
            r=row(i,*a); r.update(field='NEG G%d %s'%(i,nm)); out['rows'].append(r); print(r['field'],r['status'],r.get('own_lo'),flush=True)
    out['ok']=ok; json.dump(out,open(os.environ.get('SLOUT','/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/REDUX2/out/sliver_cert.json'),'w'),indent=1,ensure_ascii=False); print('ok',ok)
