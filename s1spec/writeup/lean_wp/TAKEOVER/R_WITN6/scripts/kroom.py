"""UCert, CylD (P2W3/Cyl.lean), RayD (P2W3/Ray.lean) on c6U/c6cyl/c6ray tables: own parser; exact rationals where no transcendental enters; function clauses on whole cells / whole ranges (balls + series in x)."""
import sys; NEG=sys.argv[1:2]==['neg']; sys.path.insert(0,'/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/R_WITN3/scripts'); sys.argv=['x']
sys.path.insert(0,'/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/R_WITN6/scripts/'); from s1 import *
from chain import Chain
import time,hashlib
from flint import arb_series
from math import comb
z1=arb(0,1); up=lambda v:abs(v).upper(); W3=T+'WITN3/out/'; t0=time.time(); ctx.cap=30
def P(s):
    if '/2^' in s: a,b=s.split('/2^'); return Fr(int(a),2**int(b))
    return Fr(s)
A_=lambda q:q if isinstance(q,arb) else arb(q.numerator)/q.denominator
LD=lambda f:json.load(open(W3+f)); sha=lambda f:hashlib.sha256(open(W3+f,'rb').read()).hexdigest()
bad=[]; room={}; cnt={}; o={'sha':{f:sha(f) for f in ('c6UH_table.json','c6cylH_table.json','c6rayH_table.json')}}
def le(nm,a,b,c=None,strict=False):
    cnt[nm]=cnt.get(nm,0)+1; a,b=[Fr(v) if isinstance(v,int) else v for v in (a,b)]
    if isinstance(a,arb) or isinstance(b,arb): a,b=A_(a),A_(b)
    ok=(a<b if strict else a<=b)
    if not ok: bad.append((nm,c,float(A_(a)),float(A_(b))))
    fa,fb=A_(a),A_(b)
    if ok and float(fa)>0 and float(fb)>0: r=float((fb/fa).lower()); room[nm]=min(room.get(nm,(9e99,0)),(r,c))
def ck(nm,v,c=None):
    cnt[nm]=cnt.get(nm,0)+1
    if not v: bad.append((nm,c,0,0))
TP=LD('c6tipH_table.json'); q0=[P(TP['q0.%d'%i]) for i in range(3)]; R=Fr(1,2**32); QB=[A_(v)+z1*A_(R) for v in q0]; B=Base(180,arb(1)); l=B.l; er=acb(beta.cos(),-beta.sin())
nF=[Fr(s) for s in ('1.1e-12','4.14564e-11','1.48725e-9','4.96702e-8','1.5e-6')]
# --- U
U=LD('c6UH_table.json'); t=[P(s) for s in U['t']]; n=len(t)-2; v=[[P(s) for s in r] for r in U['v']]; ck('t',t[0]==0 and t[n+1]==377000 and all(a<=b for a,b in zip(t,t[1:])) and len(v)==4 and all(len(r)==n+1 for r in v)); tf=[float(x) for x in t]
WK=[w(A_(x)) for x in t]; SK=[1+x*x/64 for x in t]; WC=[[(WK[i+1]*A_(SK[i]**a)) for i in range(n+1)] for a in range(5)]
for j in range(4):
    ck('winlen',len(U['win'][j])==n+1)
    for k in range(n+1):
        p,q,ms,m1,i0,i1=U['win'][j][k]; p,q,ms,m1=map(P,(p,q,ms,m1)); ck('win',p<q and t[i0]<=p<=t[k] and t[k+1]<=q<=t[i1] and i0<i1<=n+1 and ms>0 and m1>0 and v[j][k]>=0,(j,k))
        for i in range(i0,i1): le('win.m',ms**2,WC[j][i],(j,k)); le('win.m1',m1**2,WC[j+1][i],(j,k))
        le('win.v',(nF[j]/ms)**2/(q-p)+2*(nF[j]/ms)*(nF[j+1]/m1),v[j][k]**2,(j,k))
def Usup(j,a,b):
    a=max(a,Fr(0)); i0=bisect.bisect_right(t,a)-1; i1=min(bisect.bisect_right(t,b)-1,n); return max(v[j][i0:i1+1])
GL=[arb.legendre_p_root(24,k,weight=True) for k in range(24)]; CI=[arb(0)]
def intw(a,b): h=(b-a)/2; return sum((wt/w(a+h*(1+r)) for r,wt in GL),arb(0))*h
for i in range(32): CI.append(CI[-1]+intw(Q(i,2),Q(i+1,2)))
def DG(x):
    f=float(x)
    if f<=16: i=min(int(f*2),31); I=CI[i]+intw(Q(i,2),arb(x))
    else: I=CI[-1]+1/w(arb(16))*Q(2,7)*16*((x/16).sqrt()**7-1)
    return Q(11,10**13)*I.sqrt()
Gn=[acb(0)]; iu=acb(0,1)
def gi(e,a,b): pl=acb_poly(B.I[e]); h=B.h[e]; xe=B.x[e]; c0=B.th0[e]-arb.pi()/2; return acb.integral(lambda z,_:(iu*(c0+h*pl((z-xe)/h))).exp(),acb(a),acb(b),abs_tol=arb('1e-45'),rel_tol=arb('1e-45'))
def gpos(x):
    e=B.el(x)
    while len(Gn)<=e: k=len(Gn)-1; Gn.append(Gn[k]+gi(k,B.x[k],B.x[k+1]))
    return Gn[e]+gi(e,B.x[e],x)
yB=lambda x:((gpos(x)-A_(q0[0]))*er).real
def ksup(j,a,b,split=8):
    """sup |kappa^(j)| on [a,b] subset [0,l]"""
    r=arb(0); e0,e1=B.el(a),B.el(b)
    for e in range(e0,e1+1):
        lo=a if e==e0 else B.x[e]; hi=b if e==e1 else B.x[e+1]; k=max(1,int(float((hi-lo)/B.h[e])*split)+1); pl=B.D[e][j]
        for i in range(k): u0=(lo+(hi-lo)*Q(2*i+1,2*k)-B.x[e])/B.h[e]; hw=up((hi-lo)/(2*k)/B.h[e])*Q(1001,1000); r=r.max((sum((up(y)*hw**m for m,y in enumerate(pl(arb_poly([u0,1])).coeffs())),arb(0))/B.h[e]**j).upper())
    return r
def Hp(j,t_,q,K0,K1,K2): return [0,t_,q**3*K0,q**4*(K1+3*K0**2*t_),q**5*(K2+10*K0*K1*t_+12*K0**3*t_**2+3*K0**3*q**2)][j]
def Rp(t_,q,K0,K1,K2): return 15*K0*K2*t_+10*K1**2*t_+19*K0**2*K1*q**2+86*K0**2*K1*t_**2+60*K0**4*t_**3+45*K0**4*t_*q**2
ctx.prec=256; C=LD('c6cylH_table.json'); Y_=LD('c6rayH_table.json') if not NEG else json.load(open(T+'R_WITN6/tmp/negray.json')); X0,XL,X1=[P(Y_[k]) for k in ('X0','XL','X1')]; used=set(); CH=Chain(Y_,B,3,le,used); NB=CH.N; OF=int(Y_['o']); ck('oN',int(Y_['n'])+OF<=NB); print('chain',NB,OF,len(bad),bad[:3],flush=True)
def yP(x):
    k=[k for k,z in enumerate(CH.c) if z['lo']<=x<=z['hi']][0]; return ((CH.g(k,A_(x))-A_(q0[0]))*er).real,A_(CH.c[k]['eg'])
def YU(x): a,e=yP(x); return a+e
def YLO(x): a,e=yP(x); return a-e
for nm,Lr,X,thr,Yt in (('cK',50,3,None,200),('cC',50,3,('.08','.03','.004','.12'),300),('cF',113,2,('.08','.04','.004','.15'),490)):
    z={k:P(C[nm+'.'+k]) for k in ('a','b','G','k0','k1','k2','e3','r0','r1','Q','m','s')}; kp=[P(C[nm+'.kappa%d'%j]) for j in range(3)]; kb=[P(C[nm+'.kb.%d'%j]) for j in range(4)]; i0,i1=map(int,C[nm+'.cells'].split()); a,b,G=z['a'],z['b'],z['G']; lo,hi=a-G,b+G
    ck(nm+'rng',lo>=0 and hi<=377000 and t[i0]<=lo and hi<t[i1] and i0<i1<=n+1 and G>=0 and a<=b and z['m']>0 and z['s']>=0 and z['r0']>=0)
    hiA=A_(hi); ck(nm+'refl',hiA<l or 2*l-hiA>=A_(lo)); hh=hiA if hiA<l else l
    for j in range(4): le(nm+'kb',ksup(j,A_(lo),hh),kb[j],j)
    for i in range(i0,i1):
        for j in range(3): le(nm+'k',kb[j]+v[j+1][i],z['k%d'%j],i)
        le(nm+'m',z['m']**2,WC[4][i],i)
    le(nm+'s',kb[3]**2*2*G,z['s']**2); le(nm+'e3',(z['s']+nF[4]/z['m'])**2,z['e3']); le(nm+'r0',z['r0']*Lr*(q0[1]+R),1); le(nm+'r1',1,z['r1']*Lr*(q0[1]-R)); ck(nm+'L0',R<q0[1])
    u=1-(z['k0']*G)**2/2; le(nm+'Q',1,z['Q']*u); le(nm+'reach',X,z['r0']*G*u,None,True)
    for j in range(3): le(nm+'kap',z['k%d'%j],kp[j]*z['r0']**(j+1),j)
    B_=[Hp(j,z['Q']*z['k0']*G,z['Q'],*kp) for j in range(5)]
    if thr is None: le('nK4',B_[4],Fr(6,100))
    else:
        s0,m2,n3,M=map(Fr,thr); le(nm+'s0',B_[1],s0); le(nm+'m2',B_[2],m2); le(nm+'n3',2*X*B_[3]**2,n3**2)
        for j in range(1,5): le(nm+'M',B_[j],M,j)
        le(nm+'M5',2*z['Q']**11*(z['e3']/z['r0']**7+2*G*z['r1']*Rp(z['Q']*z['k0']*G,z['Q'],*kp)**2),M**2)
    le(nm+'y',YU(a)+DG(A_(a))+A_(R),Yt*(q0[1]-R)); ck(nm+'inX',X0<=a<=X1)
    if nm!='cF': ck(nm+'top',X1<=b)
le('XmF',Fr(370100),P(C['cF.b'])); le('X1_l',A_(X1),l*(1-Q(5,10**5)))
# --- ray
nr=int(Y_['n']); Y=[P(Y_['Y.%d'%i]) for i in range(nr+2)]; g=lambda i,k:P(Y_['%d.%s'%(i,k)]); xl=[g(i,'xl') for i in range(nr+1)]; xh=[g(i,'xh') for i in range(nr+1)]; mr=[[g(i,'mr.%d'%j) for i in range(nr+1)] for j in range(4)]; psi,mc,dgm=[P(Y_[k]) for k in ('psi','mc','dgm')]; Xa,Xb=xl[0],xh[-1]
ck('ord',0<=Xa<=X0<=XL<=X1<=Xb and Xb<=377000 and X1<=377000); ck('hmc',0<mc<=1-psi**2/2); LpA,LmA=q0[1]+R,q0[1]-R
le('y0',YU(X0)+DG(A_(X0))+A_(R),14*LmA); le('yL',14*LpA,YLO(XL)-DG(A_(XL))-A_(R)); le('y1',700*LpA,YLO(X1)-DG(A_(X1))-A_(R)); le('hdgm',DG(A_(Xb)),dgm)
le('tipL',XL+2*P(TP['1004.del'])*LpA,P(TP['rn.960'])-P(TP['rn.0'])); ck('Y',Y[0]>0 and Y[0]<=14 and Y[nr+1]>=700 and all(a<=b for a,b in zip(Y,Y[1:])))
cU,pE=Q(816,625),Q(5123,5000); N=10; mvr=[0.]*4; Rt=[]
def comp(p,s):
    N_=s.prec; c=p(arb_poly([s[0],1])).coeffs()[:N_]; z=arb_series([arb(0)]+[s[i] for i in range(1,N_)],N_); r=arb_series([c[-1]],N_)
    for q in reversed(c[:-1]): r=r*z+q
    return r
def Z4(y,t_,K0,K1,K2,qq=None):
    qq=(1+t_*t_).sqrt() if qq is None else qq; H=[None]+[Hp(j,t_,qq,K0,K1,K2) for j in range(1,5)]; Uu=cU*QB[2]*(y.log()*pE).exp(); y2=y*y
    return [H[1]-Uu,y*H[2]-pE*Uu,y*H[2]+y2*H[3]-pE*pE*Uu,y*H[2]+3*y2*H[3]+y2*y*H[4]-pE*pE*pE*Uu]
# union cover: every x in [Xa,Xb] lies in some cell? not a clause. psi on [Xa,Xb]: over all cells + gaps
ck('cover',all(xl[i+1]<=xh[i] for i in range(nr)))
for i in range(nr+1):
    a,b=xl[i],xh[i]; aA,bA=A_(a),A_(b); ck('xr',Xa<=a<=b<=Xb,i); K=[g(i,'K.%d'%j) for j in range(4)]; u=[g(i,'u.%d'%j) for j in range(3)]; d=[g(i,'d.%d'%j) for j in range(4)]; dx=g(i,'dx')
    ck('xJ',CH.c[i+OF]['lo']<=a and b<=CH.c[i+OF]['hi'],i); zz=CH.c[i+OF]; k=i+OF; eps=[A_(v) for v in zz['eps']]; eL=A_(zz['eg'])/A_(LmA)
    le('lo',YU(a)+A_(dgm+R),Y[i]*LmA,i,True); le('hi',Y[i+1]*LpA,YLO(b)-A_(dgm+R),i,True); le('hdx',DG(bA),mc*dx,i)
    for j in range(4): le('hK',ksup(j,aA,bA),K[j],i)
    if i in (0,100,300,500,665): print('KROOM',i,float(aA),float(bA),[(float(ksup(j,aA,bA)),float(A_(K[j]))) for j in range(4)],flush=True)
    for j in range(3): le('hu',Usup(j,a,b),u[j],i); le('hd',u[j]+K[j]*dx,d[j],i); 
    le('hd3',K[3]*dx,d[3],i); ck('mrn',all(mr[j][i]>=0 for j in range(4)))
    m=(aA+bA)/2; r=up(bA-aA)/2*Q(1000001,1000000); e=B.el(m); f=[]; I=m+z1*r; ov=max(float((B.x[e]-aA).upper()),float((bA-B.x[e]-B.h[e]).upper())); o['ov']=max(o.get('ov',0.),ov)
    for x0,N_ in ((m,N),(I,N+1)):
        s=arb_series([x0,1],N_); th=CH.ths(k,s)-beta; co,sn=th.cos(),th.sin(); y00=((CH.g(k,m)-QB[0])*er/QB[1]).real+(0 if N_==N else z1*r/QB[1]); ii=[co[k]/QB[1] for k in range(N_-1)]; y=arb_series([y00]+[ii[k]/(k+1) for k in range(N_-1)],N_)
        Ks=[CH.ths(k,s,j+1)*QB[1]**(j+1) for j in range(3)]; f.append((Z4(y,sn/co,*Ks),th,y,sn/co,Ks))
    th_=(sum((up(f[0][1][k])*r**k for k in range(N)),arb(0))+up(f[1][1][N])*r**N); le('psi',th_+A_(Usup(0,a,b))+arb('1e-30'),psi,i)
    PD=[A_(d[0])+eps[0]]+[QB[1].upper()**j*(A_(d[j])+eps[j]) for j in (1,2,3)]; tb=up(f[1][3][0]).min((sum((up(f[0][3][k])*r**k for k in range(N)),arb(0))+up(f[1][3][N])*r**N)); PD[0]=(1+(tb+2*PD[0])**2)*PD[0]
    yc=z1*0+arb((A_(Y[i])+A_(Y[i+1]))/2)+z1*up(A_(Y[i+1]-Y[i]))/2*Q(1000001,1000000); NS=60; v4=[arb(0)]*4
    for z in range(NS):
        h=r*Q(2*z+1-NS,NS); hw=r/NS; box=[]
        for k,sr in enumerate([f[0][3]]+f[0][4]): pl=arb_poly([sr[q] for q in range(N)])(arb_poly([h,1])).coeffs(); box.append(pl[0]+z1*(sum((up(y)*hw**q for q,y in enumerate(pl) if q),arb(0))+PD[k]+arb('1e-22')))
        pl=arb_poly([f[0][2][q] for q in range(N)])(arb_poly([h,1])).coeffs(); yy=pl[0]+z1*(eL+sum((up(y)*hw**q for q,y in enumerate(pl) if q),arb(0))+arb('1e-22')); G=[Z4(arb_series([yy],2),*[arb_series([bx,1] if q==k else [bx],2) for q,bx in enumerate(box)]) for k in range(4)]
        for j in range(4):
            dyB=up(Z4(arb_series([yy,1],2),*[arb_series([bx],2) for bx in box])[j][1]); pl=arb_poly([f[0][0][j][q] for q in range(N)])(arb_poly([h,1])).coeffs(); s_=sum((up(y)*hw**q for q,y in enumerate(pl)),arb(0))+up(f[1][0][j][N])*r**N+arb('1e-22')+dyB*eL; v4[j]=v4[j].max((s_+sum((up(G[k][j][1])*PD[k] for k in range(4)),arb(0))).upper())
    for j in range(4): q_=28/A_(Y[i])*v4[j]**2; mvr[j]=max(mvr[j],float(q_/A_(mr[j][i]))); le('val',q_,mr[j][i],(i,j))
qq=[(Y[m+1]-Y[m])/Y[m] for m in range(nr+1)]; cs=[[Fr(0)] for _ in range(4)]
for j in range(4):
    for m in range(nr+1): cs[j].append(cs[j][-1]+mr[j][m]*qq[m])
S=lambda j,p,k:cs[j][k]-cs[j][p]
for nm,Aa,Bb,th_ in (('h2',14,60,('1e-8','1e-6','1e-3')),('h2f',60,700,('1e-6','5e-6','1e-5'))):
    p,k=map(int,Y_['win.'+nm].split()); ck(nm+'w',Y[p]<=Aa and Y[k]>=Bb and p<=k<=nr+1)
    for j in range(3): le('%s_%d'%(nm,j),S(j,p,k),Fr(th_[j]))
i0,i1=map(int,Y_['win.h3'].split()); ck('h3w',Y[i0]<=50 and Y[i1]>=Fr(2025,8) and i0<i1<=nr+1); CC=[28*A_(Y[m+1])**4/A_(mc)**10*A_(LpA)**5/(w(A_(xh[m]))*(1+A_(xl[m])**2/64)**3) for m in range(nr+1)]
for i in range(i0,i1):
    k=int(Y_['h3.%d.k'%i]); C_,s=P(Y_['h3.%d.C'%i]),P(Y_['h3.%d.s'%i]); ck('h3k',i<k<=nr+1 and Fr(3,2)*Y[i+1]<Y[k] and C_>=0 and s>=0,i)
    for j in range(3): le('h3_%d'%j,S(j,i,k),Fr(('2e-7','1e-5','1e-5')[j]),i)
    le('h3s',S(3,i,k),s*s,i); le('h3_3',(s+C_*nF[3])**2,Fr('1e-5'),i)
    for m in range(i,k): le('h3C',CC[m],C_**2,i)
by={}
for z in bad: by.setdefault(z[0],[]).append(z)
o.update(n=n,nr=nr,count=cnt,room={k:z for k,z in room.items()},val_ratio=mvr,nbad={k:len(z) for k,z in by.items()},bad={k:z[:6] for k,z in by.items()},sec=round(time.time()-t0)); json.dump(o,open(T+'R_WITN6/out/%sraycylh_kroom.json'%('neg_' if NEG else ''),'w'),indent=0,default=str); print(json.dumps(o,default=str))
