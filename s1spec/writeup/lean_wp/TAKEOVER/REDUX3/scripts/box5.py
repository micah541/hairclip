"""REDUX3 item 5, gate: do STORED RATIONALS prove the leaf boxes of CellsCertN / HJWCertN?
For every leaf of the branch and bound: upper coefficients rounded up to 12 digits, tangent parameters 5 digits, multipliers 8 digits, then
an LDL test over Python Fractions (no interval, no float) of  -M - tau*1 > 0.  tau = largest of 1e-3..1e-9 that still passes = room (matrix scaled to variables <= 1, units of rate).
What Lean would have to check per leaf: the coefficients (see estimate in the log) and this rational test.   usage: box5.py"""
import sys,os; D=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,D+'/../../S1FINE/scripts'); sys.argv=sys.argv[:1]
import cells as C, json,time,hashlib; from cells import *; from decimal import Decimal,ROUND_CEILING,ROUND_FLOOR,Context
def rnd(x,n,up_):
    """n significant digits, exact directed rounding"""
    if not x: return Fr(0)
    import math
    e=0; y=abs(x)
    while y>=10**n: y/=10; e+=1
    while y<10**(n-1): y*=10; e-=1
    u=x/Fr(10)**e; r=(math.ceil(u) if up_ else math.floor(u))*Fr(10)**e; assert (r>=x if up_ else r<=x); return r
def fr(x): m,e=A(x).mid().man_exp(); return Fr(int(m))*Fr(2)**int(e)
def hi_(x,n=12): return rnd(fr(up(x))*(1+Fr(1,10**30)),n,True)
def lo_(x,n=12): r=fr(A(x).lower()); return rnd(r*(1-Fr(1,10**30)),n,False) if r>0 else Fr(0)
def ldl(M,t):
    n=len(M); a=[[-M[i][j]-(t if i==j else 0) for j in range(n)] for i in range(n)]
    for k in range(n):
        if a[k][k]<=0: return False
        for i in range(k+1,n):
            f=a[i][k]/a[k][k]
            for j in range(k+1,n): a[i][j]-=f*a[k][j]
    return True
LEAF=[]
def exact(N):
    p=N.p; s=[rnd(Fr(float(z)),6,True) for z in N.s[:6]]+[Fr(1)]; th=[rnd(Fr(float(np.exp(z))),5,True) for z in p[:4]]; m1,m2=[rnd(Fr(max(0,float(z))),8,True) if z>0 else Fr(0) for z in p[4:6]]; lam=[rnd(Fr(float(z)),8,True) if z>0 else Fr(0) for z in p[6:12]]
    q={k:hi_(v) for k,v in N.q.items()}; lin={n:{n:Fr(1)} for n in SIX}
    for (w,a,b,c),t in zip(TANG,th): cc=hi_(getattr(eiC,c)); lin[w]={a:(t+cc/t)/2,b:1/(2*t)}
    M=[[Fr(0)]*7 for _ in range(7)]; h=rnd(Fr(N.h),6,True)
    def add(i,j,c):
        if i==j: M[i][i]+=c
        else: M[i][j]+=c/2; M[j][i]+=c/2
    for k,c in q.items():
        L_=[lin[a].items() for a in k]+[[('1',Fr(1))]]*(2-len(k))
        for a,x in L_[0]:
            for b,y in L_[1]: i,j=IX.get(a,6),IX.get(b,6); add(i,j,c*x*y*s[i]*s[j]/h)
    for k,c in N.neg.items(): i=IX[k[0]]; add(i,i,-lo_(c)*s[i]**2/h)
    U=fr(A(N.U)) if A(N.U).rad()==0 else None; Ul,Uh=(lo_(N.U),hi_(N.U)) if float(N.U)>0 else (-hi_(-A(N.U)),-lo_(-A(N.U))) if float(N.U)<0 else (Fr(0),Fr(0))
    for n in SIX:
        i=IX[n]; l=LY[n]; c=(m1-m2-Ul); c=c*(hi_(l) if c>0 else lo_(l)); add(i,i,c*s[i]**2/h); bl,bh=lo_(N.box[n][0]),hi_(N.box[n][1])
        add(i,i,-lam[i]); add(i,6,lam[i]*(bl+bh)/s[i]); add(6,6,-lam[i]*bl*bh/s[i]**2)
    c=A(N.const); k=hi_(c) if float(c)>0 else -lo_(-c) if float(c)<0 else Fr(0); add(6,6,(k-m1*lo_(N.lo)+m2*hi_(N.hi))/h)
    for t in [Fr(1,10**k) for k in range(3,10)]:
        if ldl(M,t): return float(t),len(q)
    return (0.0 if ldl(M,Fr(0)) else None),len(q)
_c=Node.certify
def cert(N):
    ok=_c(N)
    if ok: LEAF.append(exact(N))
    return ok
Node.certify=cert; Node.optimise.__defaults__   # B&B stops refining at early=-1e-7; for stored data use a deeper optimum
OUT=[]; t0=time.time()
def run(nm,f):
    LEAF.clear(); r=f(); o=dict(cell=nm,ok=r['ok'],nodes=r['nodes'],leaves=r['leaves'],exact_fail=sum(x[0] is None for x in LEAF),room_min=min((x[0] for x in LEAF if x[0] is not None),default=None),rooms=[x[0] for x in LEAF],monomials=max(x[1] for x in LEAF)); OUT.append(o); print(o,round(time.time()-t0,1),flush=True)
EA=-1e-4
T=E[NS+'Cells.A15.table']; cs=[('march[%d]'%i,s.cell.aup,s.cell.lo,s.cell.hi,s.cell.U,T.F0) for i,s in enumerate(T.steps)]; t=T.tail; cs.append(('anchor',t.astar,t.lo,t.hi,t.Us,A(0)))
l=Fr(181,256)*256; rt=[{'D4':(l,256),'V4':(0,256)},{'D4':(0,256),'V4':(l,256)}]
for nm,a,lo,hi,U,F0 in cs: run(nm+'.box',lambda:prove(a,lo,hi,A(U),F0,cap=256,early=EA))
for nm in ('U','T'):
    c=E[NS+'HJWN.cell%sQ'%nm]; run('HJW%s.box'%nm,lambda:prove(c.aup,c.hi,c.hi,A(0),-amax(c.r1,0)*A(c.hi),mode='hpart',cap=256,early=EA)); run('HJW%s.rad'%nm,lambda:prove(c.aup,c.hi,c.hi,A(0),A(0),mode='hH',cap=256,roots=rt,early=EA))
json.dump(dict(rows=OUT,inputs={f:hashlib.sha256(open(leanx.ROOT+f,'rb').read()).hexdigest() for f in L.files},script=hashlib.sha256(open(os.path.abspath(__file__),'rb').read()).hexdigest()),open(D+'/../out/box5.json','w'),indent=1); print('done')
