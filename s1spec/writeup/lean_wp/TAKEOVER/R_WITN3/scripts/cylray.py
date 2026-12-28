"""UCert, CylD, RayD of the stored tables: own transcription (Cyl.lean, Ray.lean).  Number clauses: arb, all cells.  Base suprema and `val`: sample points (balls)."""
import sys; sys.path.insert(0,__file__.rsplit('/',1)[0])
from s1 import *
import random,json
random.seed(11); W3=T+'WITN3/out/'; B=Base(180,arb(1)); l=B.l; er=acb(beta.cos(),-beta.sin()); o={}; bad=[]; room={}
def le(n,a,b,strict=False):
    a,b=arb(a),arb(b)
    if not ((a<b) if strict else (a<=b)): bad.append(n)
    if float(b)>0 and float(a)>0:
        r=float((b/a).lower()); room[n]=min(room.get(n,9e99),r)
fh=lambda s:arb(float.fromhex(s))
tip=json.load(open(W3+'c6tipb_run1.json')); q0=[arb(int(v))/arb(2)**80 for v in tip['q0_times_2_80']]; R=arb(2)**-32; o['q0']=[v.str(20) for v in q0]
def w4(x): return w(x)
def dg(x):
    """dgF own formula?  taken: N0 (int 1/w)^(1/2), checked in dgcheck"""
    return DG(x)
# dgF x = nF0 * sqrt(int_0^x 1/wA) (P2W/CertN.lean): own quadrature
import numpy as np
GL=[arb.legendre_p_root(20,k,weight=True) for k in range(20)]
def intw(a,b):
    s=arb(0); h=(b-a)/2
    for r,wt in GL: s+=wt/w(a+h*(1+r))
    return s*h
KN=[Q(i,2) for i in range(33)]; CI=[arb(0)]
for a,b in zip(KN,KN[1:]): CI.append(CI[-1]+intw(a,b))
def DG(x):
    x=arb(x); f=float(x)
    if f<=16: i=min(int(f*2),31); I=CI[i]+intw(KN[i],x)
    else: I=CI[-1]+1/w(arb(16))*Q(2,7)*16*((x/16).sqrt()**7-1)
    return Q(11,10**13)*I.sqrt()
yB=lambda x:((B.g(x)-q0[0])*er).real
def yBx(x):
    v=yB(x); assert abs(v.imag if hasattr(v,'imag') else 0)<1; return v
# ---- UCert
c=json.load(open(W3+'c6cylb_run1.json')); t=[fh(s) for s in c['t']]; n=len(t)-2; v=[[FR(s) for s in r] for r in c['v']]; nF=[FR(s) for s in ('1.1e-12','4.14564e-11','1.48725e-9','4.96702e-8','1.5e-6')]
if not (t[0]==0 and t[n+1]==377000 and all(a<=b for a,b in zip(t,t[1:]))): bad.append('t')
WK=[w(x) for x in t]; SK=[sg(x) for x in t]; WC=[[(WK[i+1]*SK[i]**a) for i in range(n+1)] for a in range(5)]; W=c['windows']; o['n']=n; o['nwin']=len(W)
for j in range(4):
    for k in range(n+1):
        p,q,ms,m1s,i0,i1=W[j*(n+1)+k]; p,q,ms,m1s=fh(p),fh(q),FR(ms),FR(m1s)
        if not (p<q and t[i0]<=p and p<=t[k] and t[k+1]<=q and q<=t[i1] and i0<i1<=n+1 and ms>0 and m1s>0): bad.append(('win',j,k))
        for i in range(i0,i1): le('win.m',ms**2,WC[j][i]); le('win.m1',m1s**2,WC[j+1][i])
        le('win.v',(nF[j]/ms)**2/(q-p)+2*(nF[j]/ms)*(nF[j+1]/m1s),v[j][k]**2)
# ---- cylinders
ra=json.load(open(W3+'c6rayb_run1.json')); X0,XL,X1=[FR(ra[k]) for k in ('X0','XL','X1')]
def Hp(j,t_,q,K0,K1,K2,K3=0):
    return [0,t_,q**3*K0,q**4*(K1+3*K0**2*t_),q**5*(K2+10*K0*K1*t_+12*K0**3*t_**2+3*K0**3*q**2)][j]
def Rp(t,q,K0,K1,K2): return 15*K0*K2*t+10*K1**2*t+19*K0**2*K1*q**2+86*K0**2*K1*t**2+60*K0**4*t**3+45*K0**4*t*q**2
for nm,Lr,X,thr,Y in (('cK',50,3,None,200),('cC',50,3,('.08','.03','.004','.12'),300),('cF',113,2,('.08','.04','.004','.15'),490)):
    f=c['families'][nm]; g={k:FR(f[k]) for k in ('a','b','G','k0','k1','k2','e3','r0','r1','Q','m','s')}; kp=[FR(s) for s in f['kappa']]; kb=[FR(s) for s in f['kb']]; i0,i1=f['i0'],f['i1']; a,b,G=g['a'],g['b'],g['G']
    if not (a-G>=0 and b+G<=377000 and t[i0]<=a-G and b+G<t[i1] and i0<i1<=n+1 and G>0 and a<=b): bad.append(nm+'rng')
    sup=[0.]*4
    pts=[float(a-G)+(float(b+G)-float(a-G))*(z if m%2 else z**6) for m in range(1500) for z in (random.random(),)]+[float(a-G),float(b+G)]+[x for x in B.xf if float(a-G)<x<float(b+G)]
    for x in pts:
        for j in range(4): sup[j]=max(sup[j],float(abs(B.rf(j+1,x)))/float(kb[j]))
    o[nm+'_kb_sample_ratio']=sup
    if max(sup)>1: bad.append(nm+'kb')
    for i in range(i0,i1):
        for j,k in enumerate(('k0','k1','k2')): le(nm+k,kb[j]+v[j+1][i],g[k])
        le(nm+'m',g['m']**2,WC[4][i])
    le(nm+'s',kb[3]**2*2*G,g['s']**2); le(nm+'e3',(g['s']+nF[4]/g['m'])**2,g['e3']); le(nm+'r0',g['r0']*Lr*(q0[1]+R),1); le(nm+'r1',1,g['r1']*Lr*(q0[1]-R))
    u=1-(g['k0']*G)**2/2; le(nm+'Q',1,g['Q']*u); le(nm+'reach',X,g['r0']*G*u,True)
    for j,k in enumerate(('k0','k1','k2')): le(nm+'kap%d'%j,g[k],kp[j]*g['r0']**(j+1))
    B_=[Hp(j,g['Q']*g['k0']*G,g['Q'],*kp) for j in range(5)]
    if thr is None: le('nK4',B_[4],Q(6,100))
    else:
        s0,m2,n3,M=[FR(z) for z in thr]; le(nm+'s0',B_[1],s0); le(nm+'m2',B_[2],m2); le(nm+'n3',2*X*B_[3]**2,n3**2)
        for j in range(1,5): le(nm+'M',B_[j],M)
        le(nm+'M5',2*g['Q']**11*(g['e3']/g['r0']**7+2*G*g['r1']*Rp(g['Q']*g['k0']*G,g['Q'],*kp)**2),M**2)
    le(nm+'y',yB(a)+DG(a)+R,Y*(q0[1]-R)); le(nm+'inX',X0,a); le(nm+'inX',a,X1)
    if nm!='cF': le(nm+'top',X1,b)
le('XmF',370100,FR(c['families']['cF']['b'])); o['X1_le_l']=(l*(1-Q(5,10**5))/X1).str(6)
# ---- ray
Y=[arb(int(s))/arb(2)**60 for s in ra['Y_times_2_60']]; nr=ra['n']; xl,xh=[[fh(s) for s in ra[k]] for k in ('xl','xh')]; dx=[FR(s) for s in ra['dx']]; d=[[FR(s) for s in r] for r in ra['d']]; K=[[FR(s) for s in r] for r in ra['K']]; u=[[FR(s) for s in r] for r in ra['u']]; mr=[[FR(s) for s in r] for r in ra['mr']]
Xa,Xb=fh(ra['Xa']),fh(ra['Xb']); psi,mc,dgm=[FR(ra[k]) for k in ('psi','mc','dgm')]
if not (0<=Xa<=X0<=XL<=X1<=Xb): bad.append('ord')
le('mc',mc,1-psi**2/2); le('y0',yB(X0)+DG(X0)+R,14*(q0[1]-R)); le('yL',14*(q0[1]+R),yB(XL)-DG(XL)-R); le('y1',700*(q0[1]+R),yB(X1)-DG(X1)-R); le('hdgm',DG(Xb),dgm)
r60=arb(tip['r_nodes_times_2_40'][960]-tip['r_nodes_times_2_40'][0])/arb(2)**40; le('tipL',XL+2*FR(tip['table'][-1]['de'])*(q0[1]+R),r60)
if not (Y[0]>0 and Y[0]<=14 and Y[nr+1]>=700 and all(a<=b for a,b in zip(Y,Y[1:])) and len(Y)==nr+2): bad.append('Y')
def Utab(j,x):
    i=min(max(bisect.bisect_right([float(z) for z in t],float(x))-1,0),n); return v[j][i]
tf=[float(z) for z in t]
def Usup(j,a,b): i0=max(bisect.bisect_right(tf,float(a))-1,0); i1=min(bisect.bisect_right(tf,float(b))-1,n); return max((v[j][i] for i in range(i0,i1+1)),key=float)
cU,pE=Q(816,625),Q(5123,5000); mv=[0.]*4; mk=[0.]*4; cnt=0; psr=0.
for i in range(nr+1):
    if not (Xa<=xl[i]<=xh[i]<=Xb): bad.append('xr')
    le('lo',yB(xl[i])+dgm+R,Y[i]*(q0[1]-R),True); le('hi',Y[i+1]*(q0[1]+R),yB(xh[i])-dgm-R,True); le('hdx',DG(xh[i]),mc*dx[i])
    for j in range(3): le('hu',Usup(j,xl[i],xh[i]),u[i][j]); le('hd',u[i][j]+K[i][j]*dx[i],d[i][j])
    le('hd',K[i][3]*dx[i],d[i][3]); U0=Usup(0,xl[i],xh[i])
    for z in (0.,random.random(),random.random(),1.):
        x=xl[i]+(xh[i]-xl[i])*arb(z)
        for j in range(4): mk[j]=max(mk[j],float(abs(B.rf(j+1,x))/K[i][j]))
        th=B.rf(0,x)-arb.pi()/2; psr=max(psr,float((abs(th-beta)+U0)/psi))
        for _ in range(3):
            q=[q0[k]+R*random.choice((-1,1)) for k in range(3)]; y=((B.g(x)-q[0])/q[1]*er).real
            if not (Y[i]<=y<=Y[i+1]): continue
            p=[d[i][k]*random.choice((-1,1)) for k in range(4)]; a=[th+p[0]]+[B.rf(k,x)+p[k] for k in range(1,4)]; tt=(a[0]-beta).tan(); qq=1/(a[0]-beta).cos(); Kj=[a[k+1]/q[1]**(k+1)*1 for k in range(3)]
            # Kj phi r j = phi_(j+1)/r^(j+1), r = 1/q1
            Kj=[a[k+1]*q[1]**(k+1) for k in range(3)]
            H=[None]+[Hp(j,tt,qq,*Kj) for j in range(1,5)]; Uu=cU*q[2]*(y.log()*pE).exp()
            z4=(H[1]-Uu,y*H[2]-pE*Uu,y*H[2]+y**2*H[3]-pE**2*Uu,y*H[2]+3*y**2*H[3]+y**3*H[4]-pE**3*Uu); cnt+=1
            for j in range(4):
                r=float(28/Y[i]*z4[j]**2/mr[j][i]); mv[j]=max(mv[j],r)
                if r>1: bad.append(('val',i,j,r))
o.update(ray_samples=cnt,val_max=mv,K_max=mk,psi_max=psr)
if max(mk)>1 or psr>1: bad.append('Kpsi')
qq=[(Y[m+1]-Y[m])/Y[m] for m in range(nr+1)]; S=lambda j,p,k:sum((mr[j][m]*qq[m] for m in range(p,k)),arb(0)); win=ra['windows']
for nm,A_,B_,th_ in (('h2',14,60,('1e-8','1e-6','1e-3')),('h2f',60,700,('1e-6','5e-6','1e-5'))):
    p,k=win[nm]
    if not (Y[p]<=A_ and Y[k]>=B_ and p<=k<=nr+1): bad.append(nm)
    for j in range(3): le(nm+str(j),S(j,p,k),FR(th_[j]))
i0,i1=win['h3']
if not (Y[i0]<=50 and Y[i1]>=Q(2025,8) and i0<i1<=nr+1): bad.append('h3w')
if [r[0] for r in ra['h3']]!=list(range(i0,i1)): bad.append('h3list')
for i,k,C,s in ra['h3']:
    C,s=FR(C),FR(s)
    if not (i<k<=nr+1 and Q(3,2)*Y[i+1]<Y[k]): bad.append('h3k')
    for j in range(3): le('h3_%d'%j,S(j,i,k),FR(('2e-7','1e-5','1e-5')[j]))
    le('h3s',S(3,i,k),s**2); le('h3_3',(s+C*nF[3])**2,FR('1e-5'))
    for m in range(i,k): le('h3C',28*Y[m+1]**4*(1/mc)**10*(q0[1]+R)**5,C**2*w(xh[m])*sg(xl[m])**3)
o['room']=room; o['bad']=[str(b) for b in bad[:20]]; o['nbad']=len(bad); json.dump(o,open(T+'R_WITN3/out/cylray.json','w'),indent=0); print(json.dumps(o,indent=0))
