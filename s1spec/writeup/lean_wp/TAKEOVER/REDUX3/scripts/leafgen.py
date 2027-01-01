"""REDUX3 item 5: stored data for the Lean checker L/Redux3/Quad (Leaf.lean, Cell.lean).  For each bound of CellsCertN Cells.A15.table and HJWCertN:
integers of the Goal, root box, a binary tree of boxes; each leaf holds 4 tangents, 2 multipliers, 6 side multipliers, 4 sups, all integers.
The same integer test as in Lean (mat, psd) is repeated here; the upper form of H (+L) comes from box5g.Gr (arb, same product rule), rounded up with a pad 2^40/2^160.
Nothing here is a proof: the kernel recomputes everything.   usage: leafgen.py OUT.json [name,..]   env EARLY (default 1e-4)"""
import sys,os; D=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,D); OUTF=sys.argv[1]; WANT=sys.argv[2].split(',') if len(sys.argv)>2 else []
src=open(D+'/box5g.py').read().split('\nOUT=[]; t0=time.time()')[0]; exec(compile(src,'box5g','exec'))
import json,time,math; S=2**160; qF=10**7*2**40; EA=-float(os.environ.get('EARLY',1e-4)); LY7=[10**7,100,0,8*10**5,24,0]
def q(x): return x if isinstance(x,Fr) else fr(x)
def fl(x): return math.floor(x)
def ce(x): return math.ceil(x)
def ex(x):       # exact rational of a Lean constant: read from the decimal text, never from a ball
    return Fr(x)
import re; EC=open(leanx.ROOT+'EIS/Const.lean').read(); EO=open(leanx.ROOT+'E02S/Const.lean').read()
def const(t,n): m=re.findall(r'^  %s := ([\d.e-]+)'%n,t,re.M); assert len(m)==1,(n,m); return Fr(m[0])
MU1,MU2,c1,cW=[const(EC,n) for n in ('MU1','MU2','c1','C1W')]; OM,FM,P3=[const(EO,n) for n in('thOmega','thFM','PI3')]
TT=open(leanx.ROOT+'Cells/Table.lean').read(); TT=TT[TT.index('namespace A15'):TT.index('end A15')]; HT=open(leanx.ROOT+'HJW/Defs.lean').read()
def tab(t,n): m=re.findall(r'^def %s : ℚ := (-?[\d.e-]+)$'%n,t,re.M); assert len(m)==1,(n,m); return Fr(m[0])
CT=open(leanx.ROOT+'Cells/Table.lean').read(); fx=[re.findall(r'^def flux%d : ℚ := ([\d.e-]+)'%i,CT,re.M) for i in (0,2)]; assert all(len(z)==1 for z in fx),fx
F0=(1-Fr(1,10**12))*Fr(2,25)*(Fr(fx[0][0])+Fr(3,10**5)*Fr(fx[1][0])); assert A(F0).overlaps(A(E[NS+'Cells.A15.table'].F0))
N0=[OM-P3,1-1/FM,Fr(1,200000),Fr(2,25)*MU1,Fr(1,25)+Fr(3,1250000)*MU2,Fr(3,2500000)]; LYQ=[Fr(z,10**7) for z in LY7]
G={}
def goal(nm,L,aup,lo,hi,k,c):
    Q2=65536*hi; G[nm]=dict(L=L,aup=aup,lo=lo,hi=hi,k=k,c=c,au=ce(aup*S),K0=fl(k*S),lo7=fl(10**7*lo*S),hi7=ce(10**7*hi*S),R7=ce(10**7*Q2*S),N=[fl(z*S) for z in c])
def box(nm,aup,lo,hi,U,F): goal(nm,True,aup,lo,hi,-F,[a+U*b for a,b in zip(N0,LYQ)])
def rad(nm,aup,lo,hi): goal(nm,True,aup,lo,hi,16384*hi,[Fr(0),Fr(0),Fr(1,400000),Fr(0),Fr(0),Fr(3,5000000)])
for i in range(10): a=[tab(TT,'c%d_%s'%(i,z)) for z in ('aup','lo','hi','U')]; box('m%db'%i,*a,F0); rad('m%dr'%i,*a[:3])
a=[tab(TT,'an_'+z) for z in('astar','lo','hi','Us')]; box('ab',*a,Fr(0)); rad('ar',*a[:3])
for z,(x,y,r) in dict(U=('aU','LU','r1U'),T=('aT','LT','r1T')).items():
    au,hi,r1=[tab(HT,n) for n in (x,y,r)]; w=Fr(19,25)
    goal('h%sb'%z,False,au,hi,hi,max(r1,Fr(0))*hi,[Fr(4,5)*N0[0],Fr(4,5)*N0[1],Fr(4,5)*N0[2]]+[w*v for v in N0[3:]])
    goal('h%sr'%z,False,au,hi,hi,Fr(19,100)*65536*hi,[Fr(0),Fr(0),Fr(19,10**7),Fr(0),Fr(0),Fr(57,125000000)])
def isq(n): r=math.isqrt(n); return r if r*r==n else r+1
def root(g): z=lambda R,k:isq(ce(Fr(R*S,k))); return [z(g['hi7'],10**7),z(g['hi7'],100),z(g['R7'],100),z(g['hi7'],8*10**5),z(g['hi7'],24),z(g['R7'],24)]
cI=[ce(c1*S)]*2+[ce(cW*S)]*2; TP=[(0,1),(1,2),(3,4),(4,5)]; POSN=[0,(0,1),1,(1,2),2,3,(3,4),4,(4,5),5]
def up_(l): return [A(Fr(z,S)) for z in l]
def form(g,l,u):
    """(a,b,c) integer upper form; the sups of the ten norms"""
    bx={n:(A(Fr(l[i],S)),A(Fr(u[i],S))) for i,n in enumerate(SIX)}; ub=Rec(**{n:bx[n][1] for n in SIX}); Nu=E[NS+'Cells.normsOfVState'](ub); P=E[NS+'EIS.supsV'](eiC,Nu); R=E[NS+'E02S.ssetSup'](e02C,eiC,Nu)
    UB.clear(); UB.update({n:getattr(Nu,n) for n in NAMES}); H=E2[NS+'Cells.totS_H'](A(g['aup']),NG,P,R)
    if g['L']: H=H+E2[NS+'Cells.totS_L'](A(g['aup']),NG)
    i_=lambda v:ce(fr(up(v))*S)+2**40
    return i_(H.a),{k[0]:i_(v) for k,v in H.b.items()},{k:i_(v) for k,v in H.c.items()},bx,H
def lean_test(g,F,d,l,u):
    """the integer matrix of Leaf.mat and the test psd (upper triangle, integers)"""
    a,b,c=F; T=[[0]*7 for _ in range(10)]
    for i,z in enumerate(POSN):
        if isinstance(z,tuple): t=d['t'][[1,3,6,8].index(i)]; T[i][z[0]]+=t[1]; T[i][z[1]]+=t[2]
        else: T[i][z]=S
    M=[[0]*7 for _ in range(7)]
    def out(x,y,f=1):
        for i in range(7):
            if x[i]:
                for j in range(7): M[min(i,j)][max(i,j)]+=f*x[i]*y[j]
    ix={n:i for i,n in enumerate(NAMES)}
    for (m,n),v in c.items(): out(T[ix[m]],T[ix[n]],-qF*v)
    L=[0]*7
    for m,v in b.items():
        for j in range(7): L[j]+=v*T[ix[m]][j]
    L[6]+=S*a; e=lambda i:[S if j==i else 0 for j in range(7)]; out(e(6),L,-qF)
    M[6][6]+=S*S*(qF*g['K0']+d['m'][0]*g['lo7']-d['m'][1]*g['hi7'])
    for i in range(6):
        M[i][i]+=S*S*(qF*g['N'][i]+(d['m'][1]-d['m'][0])*LY7[i]*S); x=e(i); y=e(i); x[6]=-l[i]; y[6]=-u[i]; out(x,y,d['lam'][i])
    while M:
        p=M[0][0]
        if p<=0: return False
        r=M[0][1:]; M=[[4*p*M[i+1][j+1]-(r[i]*r[j]*(1 if i==j else 2)) if j>=i else 0 for j in range(len(r))] for i in range(len(r))]
    return True
def node(g,l,u):
    a,b,c,bx,H=form(g,l,u); q_={():H.a}; q_.update({tuple(k):v for k,v in H.b.items()})
    for k,v in H.c.items(): q_[k]=q_.get(k,arb(0))+v
    q_={k:up(v) for k,v in q_.items() if not v==0}; neg={(n,n):A(g['c'][i]) for i,n in enumerate(SIX)}; sc=SC(A(g['hi']))
    return Node(q_,neg,bx,sc,A(g['lo']),A(g['hi']),A(0),-A(g['k'])),(a,b,c),sc
def data(N,g,l,u,sc):
    p=N.p; d=dict(t=[],m=[max(0,round(float(z)*2**40)) for z in p[4:6]],lam=[])
    for z,cc in zip(p[:4],cI): t=int(Fr(round(float(np.exp(z))*2**30),2**30)*S); d['t'].append((t,ce(Fr(t*t+cc*S,2*t)),ce(Fr(S*S,2*t))))
    h=N.h
    for i in range(6): d['lam'].append(max(0,int(Fr(float(p[6+i])*h/float(N.s[i])**2)*qF*S)))
    d['w']=[isq(ce(Fr(u[i]*(u[j]*S+cc*u[i]),S))) for (i,j),cc in zip(TP,cI)]; return d
def feas(g,l,u): return sum(LY7[i]*l[i]**2 for i in range(6))<=g['hi7']*S and sum(LY7[i]*u[i]**2 for i in range(6))>=g['lo7']*S
CN=[0,0]
def tree(g,l,u,p0=None,dep=0):
    CN[0]+=1; assert CN[0]<400
    N,F,sc=node(g,l,u); v=N.optimise(None,early=EA)
    if v<0:
        d=data(N,g,l,u,sc)
        if lean_test(g,F,d,l,u): CN[1]+=1; return dict(d=d,val=v)
    best=None
    for i,n in enumerate(SIX):
        s=float(sc[n])*S
        if u[i]/s<1e-4: continue
        m=(l[i]+u[i])//2 if l[i]>0 or u[i]/s<0.02 else u[i]//4; u2=list(u); u2[i]=m; l2=list(l); l2[i]=m; vs=[]
        for a,b in ((l,u2),(l2,u)): vs.append(node(g,a,b)[0].optimise(N.p,it=25,early=EA) if feas(g,a,b) else -1.)
        z=max(vs[0],0)+max(vs[1],0)
        if best is None or z<best[0]: best=(z,i,m,u2,l2)
    _,i,m,u2,l2=best; return dict(i=i,m=m,a=tree(g,l,u2,N.p,dep+1),b=tree(g,l2,u,N.p,dep+1))
RES=json.load(open(OUTF)) if os.path.exists(OUTF) else {}; t0=time.time()
for nm,g in G.items():
    if nm in RES or WANT and nm not in WANT: continue
    CN[:]=[0,0]; u=root(g); T=tree(g,[0]*6,u); RES[nm]=dict(L=g['L'],au=g['au'],N=g['N'],K0=g['K0'],lo7=g['lo7'],hi7=g['hi7'],R7=g['R7'],u=u,tree=T,leaves=CN[1],nodes=CN[0])
    print(nm,CN,round(time.time()-t0,1),flush=True); json.dump(RES,open(OUTF+'.tmp','w')); os.replace(OUTF+'.tmp',OUTF)
print('done',sum(r['leaves'] for r in RES.values()))
