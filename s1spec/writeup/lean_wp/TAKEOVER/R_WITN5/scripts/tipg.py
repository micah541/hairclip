"""TipE (P2W4/TipE.lean) on c6tipG_table.json: own parser, finite clauses in exact rationals (xChi1 = ball), function clauses on WHOLE cells: own series of order M=14 at m with tail on the cell,
`TaySup`/`TayInt` in the Lean shape (8 coefficients + sup of the 8th).  Base: lb.py (Lean text), S1: s1.py, f3/chi/rho/zeta/wW: own formulas, psi3/h2: Slow (Lean text).   usage: tipx.py [first last]"""
import sys; sys.path.insert(0,'/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/R_WITN3/scripts'); AV=sys.argv[1:]; sys.argv=['x']
sys.path.insert(0,'/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/R_WITN5/scripts/'); from s1 import *
from chain import Chain
import importlib.util,time,os
from flint import arb_series,acb_series
from math import comb,factorial,perm
sys.path.append(T+'S1FINE/scripts'); sp=importlib.util.spec_from_file_location('s1base',T+'S1FINE/scripts/base.py'); sb=importlib.util.module_from_spec(sp); sp.loader.exec_module(sb); ctx.prec=192; ctx.cap=30
z1=arb(0,1); M=20; up=lambda v:abs(v).upper()
F_=json.load(open(T+'WITN3/out/c6tipG_table.json')); used=set(); xE=32-sig
def P(s):
    if '/2^' in s: a,b=s.split('/2^'); return Fr(int(a),2**int(b))
    return Fr(s)
def g(k): used.add(k); return P(F_[k])
A_=lambda q:q if isinstance(q,arb) else arb(q.numerator)/q.denominator
q0=[g('q0.%d'%i) for i in range(3)]; R=Fr(1,2**32); AM=[[g('A.%d.%d'%(i,j)) for j in range(3)] for i in range(3)]; rn=[g('rn.%d'%i) for i in range(961)]; n,kE,kI=map(int,F_['sizes'].split()); used.add('sizes')
B=Base(180,arb(1)); ctx.prec=256; bad=[]; room={}; cnt={}
def le(nm,a,b,c=None,strict=False):
    cnt[nm]=cnt.get(nm,0)+1
    ok=(a<b if strict else a<=b)
    if not ok: bad.append((nm,c,float(A_(a)),float(A_(b))))
    fa,fb=A_(a),A_(b)
    if ok and float(fa)>0 and float(fb)>0: r=float((fb/fa).lower()); room[nm]=min(room.get(nm,(9e99,0)),(r,c))
def comp(p,t,h=None):
    """poly p at series t"""
    N=t.prec; c=p(arb_poly([t[0],1])).coeffs()[:N]; z=arb_series([arb(0)]+[t[i] for i in range(1,N)],N); r=arb_series([c[-1]] if c else [0],N)
    for v in reversed(c[:-1]): r=r*z+v
    return r
def hor(cs,z,N):
    v=arb_series([cs[-1]],N)
    for u in reversed(cs[:-1]): v=v*z+u
    return v
def T8(fm,fI,r):
    """p_i (i<8) and sup of |coef 8| on |s-m|<=r"""
    N=M; b=sum((up(fm[i])*comb(i,8)*r**(i-8) for i in range(8,N)),arb(0)); b+=sum((0*r for _ in ()),arb(0))
    # tail of coef_8(s): Taylor of g8/8! at m to order N-8 with remainder coef N on the cell
    bp=arb_poly([fm[i]*comb(i,8) for i in range(8,N)]); b=arb(0)
    for z in range(32): pl=bp(arb_poly([r*Q(2*z-31,32),1])).coeffs(); b=b.max(sum((up(y)*(r/32)**i for i,y in enumerate(pl)),arb(0)).upper())
    b+=up(fI[N])*comb(N,8)*r**(N-8); return [fm[i] for i in range(8)],b.upper()
def sup8(fm,fI,r): p,b=T8(fm,fI,r); return (sum((up(p[i])*r**i for i in range(8)),arb(0))+b*r**8).upper()
def supP(fm,fI,a,b,r,NP=16):
    v=arb(0); hw=up(b-a)*Q(1000001,2000000*NP); pl0=arb_poly([fm[i] for i in range(M)])
    for z in range(NP): pl=pl0(arb_poly([a+(b-a)*Q(2*z+1,2*NP),1])).coeffs(); v=v.max(sum((up(y)*hw**i for i,y in enumerate(pl)),arb(0)).upper())
    return (v+up(fI[M])*r**M).upper()
def s7(t):
    lo,hi=float(t[0].lower()),float(t[0].upper())
    if hi<=0: return t*0
    if lo>=1: return t*0+1
    return t**4*(35-84*t+70*t*t-20*t*t*t)
S7P=[arb_poly([0,0,0,0,35,-84,70,-20])]
for _ in range(2): S7P.append(S7P[-1].derivative())
def s7J(t0,w):
    '''sup |s7^(k)| on t0 +- w (clipped to [0,1])'''
    lo,hi=(t0-w).max(arb(0)),(t0+w).min(arb(1))
    if not lo<hi: return [arb(0) if float(t0)<.5 else arb(1),arb(0),arb(0)]
    m_,h_=(lo+hi)/2,((hi-lo)/2).upper(); return [sum((up(y)*h_**i for i,y in enumerate(q(arb_poly([m_,1])).coeffs())),arb(0)) for q in S7P]
chi=lambda x:s7((32-sig-x)/3); zeta=lambda x:s7((x-Q(41,4))/6)*s7((60-x)/3)
rho=lambda x:(-((1+x*x).log()*Q(2,3)).exp()/4).exp()
def dpsi(x): bl=s7(arb_series([(x-Q(121,4))/8],1))[0]; return (1-bl)*4*x/(1+x*x)+bl*x/3*(-(1+x*x).log()/3).exp()
GL=[arb.legendre_p_root(24,k,weight=True) for k in range(24)]
def gq(f,a,b): h=(b-a)/2; return sum((wt*f(a+h*(1+r)) for r,wt in GL),arb(0))*h
PK=[Q(121,4)+i for i in range(9)]; PV=[2*(1+Q(121,4)**2).log()]
for a,b in zip(PK,PK[1:]): PV.append(PV[-1]+gq(dpsi,a,b))
def wW(x):
    f=float(x)
    if f<=30.25: return 1/(1+x*x)**2
    if f>=38.25: return (-(PV[-1]+(((1+x*x).log()*Q(2,3)).exp()-((1+PK[-1]**2).log()*Q(2,3)).exp())/4)).exp()
    i=int(f-30.25); return (-(PV[i]+gq(dpsi,PK[i],x))).exp()
adj=pickle.load(open(T+'S1FINE/data/adj_A.pkl','rb')); ctx.prec=300; AP=[arb_poly([arb(m,r) for m,r in p]) for p in adj['pieces']]; F1,F3=[arb(*adj[k]) for k in ('F1','F3')]; ctx.prec=192
T0=Q(2884857583980813,281474976710656); cF=(8-sig)/T0; LF=cF*4; aa,bb=cF*F1,cF**3*F3+cF*F1*24/16
def FAs(x,j):
    """F_i(s), i<3, series; piece j=floor(16 m)"""
    m0=float(x[0]); c=chi(x); th=comp(PC[j][0].integral(),x-Q(j,16))+TH[j]; p=comp(PC[j][2],x-Q(j,16)); r=rho(x); rF=comp(AP[j],x-Q(j,16))
    if m0<float(LF): v=x/LF; z=1-v*v; z=z*z; z=z*z; f3=c*rF-r*(aa*4*v*z+bb*Q(32,3)*v*v*v*z)
    else: f3=c*rF
    return [r*c*c*(p*A_(AM[i][0])+th.cos()*A_(AM[i][1]))+c*f3*A_(AM[i][2]) for i in range(3)]
# U table
UT=json.load(open(T+'WITN3/out/c6U_table.json')); tU=[P(v) for v in UT['t']]; nU=len(tU)-2; tUf=[float(v) for v in tU]; vU=[[P(v) for v in q] for q in UT['v']]; assert len(vU)==4 and all(len(q)==nU+1 for q in vU)
def Us(j,a,b):
    """sup of stp on [max(a,0), b]"""
    a=max(a,Fr(0)); i0=max(i for i in range(max(0,bisect.bisect_right(tUf,float(a))-3),nU+1) if tU[i]<=a); i1=max(i for i in range(max(0,bisect.bisect_right(tUf,float(b))-3),min(nU+1,bisect.bisect_right(tUf,float(b))+3)) if tU[i]<=b); return max(vU[j][i0:i1+1])
GG=GL[:]; CI=[arb(0)]
def intw(a,b): h=(b-a)/2; return sum((wt/w(a+h*(1+r)) for r,wt in GG),arb(0))*h
for i in range(32): CI.append(CI[-1]+intw(Q(i,2),Q(i+1,2)))
def DG(x):
    f=float(x)
    if f<=0: return arb(0)
    if f<=16: i=min(int(f*2),31); I=CI[i]+intw(Q(i,2),arb(x))
    else: I=CI[-1]+1/w(arb(16))*Q(2,7)*16*((x/16).sqrt()**7-1)
    return Q(11,10**13)*I.sqrt()
# position, rigorous: acb.integral on the element polynomial
Gn=[acb(0)]; iu=acb(0,1)
def gi(e,a,b): pl=acb_poly(B.I[e]); h=B.h[e]; xe=B.x[e]; t0=B.th0[e]-arb.pi()/2; return acb.integral(lambda z,_:(iu*(t0+h*pl((z-xe)/h))).exp(),acb(a),acb(b),abs_tol=arb('1e-48'),rel_tol=arb('1e-48'))
def gpos(e,x):
    while len(Gn)<=e: k=len(Gn)-1; Gn.append(Gn[k]+gi(k,B.x[k],B.x[k+1]))
    return Gn[e]+gi(e,B.x[e],x)
def intser(f,c0,N): return arb_series([c0]+[f[j]/(j+1) for j in range(N-1)],N)
def elof(x): return B.el(x)
def ksup(j,a,b):
    """sup |ft (j+1)| = |kappa^(j)| on [a,b] (balls, split)"""
    a,b=A_(a),A_(b); r=arb(0); e0,e1=elof(a),elof(b)
    for e in range(e0,e1+1):
        lo=a if e==e0 else B.x[e]; hi=b if e==e1 else B.x[e+1]; k=max(2,int(float((hi-lo)/B.h[e])*8)+1)
        for i in range(k): c=lo+(hi-lo)*Q(2*i+1,2*k); r=r.max(up(B.th(j+1,c+z1*(up((hi-lo)/(2*k))*Q(1001,1000)),e)))
    return r
def UJ(k,m,p,t,K0,K1,U):
    q=(1+t*t).sqrt(); J1=(1-k*U)*t; JM=(1-k*U)*q; JD1=JM*K0-k; JE1=-(m*U+k*J1); J2=JE1*t+(1-k*U)*((1+t*t)*JD1); JE2=-(p/4*U+2*m*J1+k*J2); JM1=JE1*q+(1-k*U)*(q*t*JD1); JD2=JM1*K0+JM*JM*K1-m
    return [U,J1,J2,JE2*t+2*JE1*((1+t*t)*JD1)+(1-k*U)*(2*t*(1+t*t)*JD1*JD1+(1+t*t)*JD2)]
Lp,Lm=q0[1]+R,q0[1]-R; QB=[A_(v)+z1*A_(R) for v in q0]; Q0=[A_(v) for v in q0]; t0=time.time(); ovm=0.; Lw=lambda v:P(v)
IS=[[arb(0)]*4 for _ in range(3)]; RS=[[arb(0)]*4 for _ in range(3)]; SM=[[arb(0)]*2 for _ in range(3)]; LS=[arb(0)]*4; W0r=[0.]*4; w0r=[]
def kn(c): s=F_['t.%d'%c]; used.add('t.%d'%c); return xE if s=='xChi1' else P(s)
CH=Chain(F_,B,2,le,used); CC=CH.c; print('chain',CH.N,len(bad),bad[:3],round(time.time()-t0),flush=True)
if CH.N!=n: bad.append(('N',CH.N))
tk=[kn(c) for c in range(n+2)]; assert tk[0]==0 and tk[n+1]==60 and F_['t.%d'%kE]=='xChi1' and tk[kI]==Fr(41,4) and kE<=n and kI<=n and [k for k in F_ if F_[k]=='xChi1']==['t.%d'%kE]
for a,b in zip(tk,tk[1:]): le('smono',a if isinstance(a,Fr) and isinstance(b,Fr) else A_(a),b if isinstance(a,Fr) and isinstance(b,Fr) else A_(b),None,True)
det=sum(AM[0][i]*(AM[1][(i+1)%3]*AM[2][(i+2)%3]-AM[1][(i+2)%3]*AM[2][(i+1)%3]) for i in range(3)); assert det!=0
le('alp',abs(q0[2])+R,Fr(3,20000)); C0,C1=(int(AV[0]),int(AV[1])) if AV else (0,n)
psJ=lambda f,s,N:f(s)
for c in range(n+1):
    p='%d.'%c; a,b=tk[c],tk[c+1]; aA,bA=A_(a),A_(b); m=g(p+'m'); mA=A_(m); inE=c<kE; row=c<=kE; ln=(b-a) if isinstance(a,Fr) and isinstance(b,Fr) else bA-aA; ex=lambda *v:v
    if not (aA<=mA<=bA): bad.append(('mid',c))
    X=[g(p+'X.%d'%i) for i in range(8)]; V=[g(p+'V.%d'%i) for i in range(8)]; G_=lambda k:g(p+k)
    de,eta,wv,xl,xh,dg,mc,ms,ep,ep_,e0_,e0__,Dx,Dx0,Du,Du0=[G_(k) for k in ('del','eta','w','xl','xh','dg','mc','ms','eps','eps_','eps0','eps0_','Dx','Dx0','Du','Du0')]; K=[G_('K.%d'%i) for i in range(3)]; u=[G_('u.%d'%i) for i in range(3)]; D=[G_('D.%d'%i) for i in range(3)]
    zc=CC[c]; ej=zc['eps']; eL=zc['eg']/Lm; Dr,Vmx=G_('Dr'),G_('Vm'); le('dist',ep+(ep_+Vmx)+(Dr+dg)/Lm,de,c); le('mcP',ej[0],mc,c,True)
    le('del',2*de*Lp,wv,c); le('del0',Fr(0),de,c,True); le('eta',eta,Fr(9,10),c); le('hDx',dg+ep*Lp,mc*Dx,c); le('hDx0',dg+e0_*Lp,mc*Dx0,c); le('hDu',ep_+(dg+ms*Dx)/Lm,Du,c); le('hDu0',e0__+(dg+ms*Dx0)/Lm,Du0,c); le('xhB',xh,Fr(377000),c); le('xh0',Fr(0),xh,c); le('mc0',Fr(0),mc,c,True)
    for i in range(3): le('jetD',u[i]+K[i]*Dx,D[i],c); le('jetU',Us(i,xl,xh),u[i],c)
    sx,tb=G_('sx'),G_('tb'); dd=[G_('dd.%d'%i) for i in range(3)]; Pv=[G_('P.%d'%i) for i in range(4)]; Gv=[[G_('G.%d.%d'%(j,i)) for i in range(4)] for j in range(4)]; W0=[G_('W0.%d'%j) for j in range(4)]; W=[G_('W.%d'%j) for j in range(4)]; Mv=[G_('M.%d'%j) for j in range(4)]
    le('sx',ep*Lp,(mc-ej[0])*sx,c)
    for i in range(3): le('dd',D[i]+K[i]*sx+ej[i],dd[i],c)
    le('P0a',tb,Fr(3,2),c); le('P0b',dd[0],Fr(1,1000),c); le('P0',(1+(tb+2*dd[0])**2)*dd[0]*Fr(1001,1000),Pv[0],c); le('P1',dd[1]*Lp,Pv[1],c); le('P2',dd[2]*Lp**2,Pv[2],c); le('P3',Du+(ep_+(ms+ej[0])*sx/Lm),Pv[3],c)
    for j in range(4): le('W',W0[j]+sum(Gv[j][i]*Pv[i] for i in range(4)),W[j],c)
    if row:
        ta,dt,s1_,s2_,e0v,e1v,ewv,es,wes=[G_(k) for k in ('ta','dt','s1','s2','e0','e1','ew','e','we')]; cs=[[G_('c%d.%d'%(j,i)) for i in range(8)] for j in range(3)]
        le('tan_a',ta,Fr(3,2),c); le('tan_b',D[0]+ej[0],Fr(1,1000),c); le('tan_c',(1+(ta+2*(D[0]+ej[0]))**2)*(D[0]+ej[0])*Fr(1001,1000),dt,c); le('e',e0v+e1v+(dt*s1_+dt*s2_+Du)/Lm,es,c); le('w0b',ewv+Du0,wes,c); le('enn',Fr(0),es,c); le('enn',Fr(0),wes,c)
    lnA=A_(ln)
    for i in range(4): LS[i]+=A_(Mv[i])*lnA if (i<2 and inE) or (i>=2 and c>=kI) else 0
    if inE:
        mh=G_('mh'); mF=[G_('mF.%d'%i) for i in range(3)]; I0=[[(G_('I.%d.%d.c'%(i,k)),G_('I.%d.%d.r'%(i,k))) for k in range(4)] for i in range(3)]
        for i in range(3):
            for k in range(4): IS[i][k]+=A_(I0[i][k][0]); RS[i][k]+=A_(I0[i][k][1])
            SM[i][0]+=A_(mF[i]*(es+2*R*mh))*lnA; SM[i][1]+=A_(mF[i]*wes)*lnA
    # --- function clauses on the whole cell
    r=(bA-mA).max(mA-aA).upper(); I=mA+z1*r*Q(1000001,1000000); jp=min(int(float(m)*16),len(PC)-1)
    if not (aA>=Q(jp,16) and bA<=Q(jp+1,16)): bad.append(('piece',c))
    sm,sI=arb_series([mA,1],M),arb_series([I,1],M+1); zm,zI=arb_series([arb(0),1],M),arb_series([I-mA,1],M+1); Xs=[A_(v) for v in X]; Vs=[A_(v) for v in V]; Xa,Xb_=[arb_poly(Xs)(v-mA) for v in (aA,bA)]
    prof=[[comp(PC[jp][i],s-Q(jp,16)) for i in range(4)]+[comp(PC[jp][0].integral(),s-Q(jp,16))+TH[jp]] for s in (sm,sI)]
    Xm,XI=hor(Xs,zm,M),hor(Xs,zI,M+1); Vm,VI=hor(Vs,zm,M),hor(Vs,zI,M+1)
    if not XI[1]>0: bad.append(('Xmono',c))
    e=elof(float(Xs[0])); xe,he=B.x[e],B.h[e]; o1=float((xe-Xa).upper()) if e>0 else 0.; o2=float((Xb_-xe-he).upper()); ovm=max(ovm,o1,o2)
    def kj(x,ee,j): return comp(B.D[ee][j],(x-B.x[ee])/B.h[ee])/B.h[ee]**j
    def thx(x,ee): return comp(B.I[ee],(x-B.x[ee])/B.h[ee])*B.h[ee]+B.th0[ee]
    PAD=arb('1e-30')
    def foot(x,ee,g0,gI,q,pr,N):
        ph=thx(x,ee); dX=arb_series([x[i+1]*(i+1) for i in range(N-1)],N-1); re=intser((ph.sin())*dX,g0.real if N==M else gI.real,N); im=intser(-(ph.cos())*dX,g0.imag if N==M else gI.imag,N); sn,co=pr[4].sin(),pr[4].cos()
        return ((re-q[0])*sn-im*co)/q[1]-pr[3],((re-q[0])*co+im*sn)/q[1]-pr[2]
    def footP(x,q,pr): re,im=CH.gs(c,x); sn,co=pr[4].sin(),pr[4].cos(); return ((re-q[0])*sn-im*co)/q[1]-pr[3],((re-q[0])*co+im*sn)/q[1]-pr[2]
    if not CH.inJ(c,Xa-A_(sx),Xb_+A_(sx)): bad.append(('XJ',c))
    g0=gpos(e,Xs[0]); posd=g0-CH.g(c,Xs[0]); le('posind',up(posd.real)+up(posd.imag),A_(zc['eg']),c); gI=g0+acb(z1,z1)*up(XI[0]-Xs[0])
    for tag,q,t1,t2 in (('res0',Q0,e0_,e0__),('res',QB,ep,ep_)):
        fm,fI=footP(Xm,q,prof[0]),footP(XI,q,prof[1]); le(tag+'F',A_(eL)+sup8(fm[0],fI[0],r),A_(t1),c); le(tag+'V',A_(eL)+sup8(fm[1]-Vm,fI[1]-VI,r),A_(t2),c)
        if tag=='res': pass
    # r(s)
    jr=min(int(float(m)*16),959); sl=(rn[jr+1]-rn[jr])*16; rr=lambda s:rn[jr]+sl*(s-Fr(jr,16)); rA=lambda s:A_(rn[jr])+A_(sl)*(s-Q(jr,16)); ra,rb,rm=rA(aA),rA(bA),rA(mA)
    if not (sl>=0 and ra>=0): bad.append(('r',c))
    le('winlo',A_(xl),(ra-A_(wv)),c); le('winhi',(rb+A_(wv)),A_(xh),c); le('winX',A_(xl),Xa,c); le('winX',Xb_,A_(xh),c); le('sxlo',A_(xl),Xa-A_(sx),c); le('sxhi',Xb_+A_(sx),A_(xh),c)
    er=elof(float(rm)); o3=max(float((B.x[er]-ra).upper()) if er>0 else 0.,float((rb-B.x[er]-B.h[er]).upper())); PR=arb(max(o3,0.))*arb('1e-18')+arb('1e-28')
    if o3>1e-2: bad.append(('r_overhang',c,o3))
    rs=arb_series([rm,A_(sl)],M); rI=arb_series([ball_:=rm+z1*r*A_(sl)*Q(1000001,1000000),A_(sl)],M+1); le('Dr',supP(rs-Xm,rI-XI,aA-mA,bA-mA,r),A_(Dr),c); le('Vm',supP(Vm,VI,aA-mA,bA-mA,r),A_(Vmx),c)
    dr=sup8(thx(rs,er)-prof[0][4],thx(rI,er)-prof[1][4],r)+PR; kk=[ksup(i,xl,xh) for i in range(3)]
    for i in range(3): le('jetK',kk[i],A_(K[i]),c)
    le('angp',dr+kk[0]*A_(wv)+A_(Us(0,xl,xh)),A_(eta),c)
    if float(ra)<float(wv): le('angn',up(prof[1][4][0])+kk[0]*(A_(wv)-ra).max(arb(0))+A_(Us(0,Fr(0),xh)),A_(eta),c)
    dd_=dr+kk[0]*(A_(xh)-ra).max(rb-A_(xl)); le('mc',A_(mc),dd_.cos(),c); le('ms',dd_.sin(),A_(ms),c)
    if not dd_<arb.pi()/2: bad.append(('dd',c))
    kab=up(prof[1][0][0]); le('ku',kab*3*A_(de),Q(1,2),c); le('ku2',(1+kab*3*A_(de))*A_(eta).tan(),arb(1),c); le('dgb',DG(A_(xh)),A_(dg),c)
    dm,dI=CH.ths(c,Xm)+arb.pi()/2-prof[0][4],CH.ths(c,XI)+arb.pi()/2-prof[1][4]; tm,tI=[v.sin()/v.cos() for v in (dm,dI)]
    if row:
        le('tan',supP(tm,tI,aA-mA,bA-mA,r),A_(ta),c); le('s1',supP(prof[0][4].sin(),prof[1][4].sin(),aA-mA,bA-mA,r),A_(s1_),c); le('s2',supP(prof[0][3],prof[1][3],aA-mA,bA-mA,r),A_(s2_),c)
        cp=[[A_(v) for v in q] for q in cs]; pm,pI=[hor(q,zm,M) for q in cp],[hor(q,zI,M+1) for q in cp]
        def du(t,pr,VV): return (t*pr[4].sin()-pr[4].cos())/QB[1],(t*pr[3]-(pr[2]+VV))/QB[1]
        x1,x2=du(tm,prof[0],Vm),du(tI,prof[1],VI)
        for i,nm in ((0,e0v),(1,e1v)): le('e%d'%i,sup8(x1[i]-pm[i],x2[i]-pI[i],r),A_(nm),c)
        ps,h2=[sb.psi3(s) for s in (sm,sI)],[sb.h2(s) for s in (sm,sI)]; al=Q0[2]; wm,wI_=Vm-ps[0]*al-h2[0]*(al*al)-pm[2],VI-ps[1]*al-h2[1]*(al*al)-pI[2]; le('ew',sup8(wm,wI_,r),A_(ewv),c)
    if inE:
        fA,fB=FAs(sm,jp),FAs(sI,jp); le('mh',sup8(h2[0],h2[1],r),A_(mh),c); r8=[arb(0)]*9; dl,dh=aA-mA,bA-mA; Ei=[(dh**(i+1)-dl**(i+1))/(i+1) for i in range(9)]
        cols=[(pm[0],pI[0]),(pm[1],pI[1]),(-(ps[0]+h2[0]*(2*al)),-(ps[1]+h2[1]*(2*al))),(pm[2],pI[2])]
        for i in range(3):
            le('mF',supP(fA[i],fB[i],aA-mA,bA-mA,r),A_(mF[i]),c)
            for k in range(4): v1,v2=fA[i]*cols[k][0],fB[i]*cols[k][1]; pc_,b8=T8(v1,v2,r); s_=sum((pc_[z]*Ei[z] for z in range(8)),arb(0)); le('TayInt',up(s_-A_(I0[i][k][0]))+b8*Ei[8]+arb('1e-70'),A_(I0[i][k][1]),c)
    # LamE.foot by the table polynomials: x with footF = 0, |x-X| <= sx
    N4=M+4; s4=[arb_series([v,1],N4+q) for q,v in ((0,mA),(1,I))]; P4=[[f(s) for s in s4] for f in (sb.psi3,sb.h2)]
    def dj(s,j,N): return arb_series([s[i+j]*(factorial(i+j)//factorial(i)) for i in range(N)],N)
    Kx=[[CH.ths(c,x,j+1) for j in (0,1)] for x in (Xm,XI)]; f=[UJ(pr[0],pr[1],pr[2],t,kx[0]*QB[1],kx[1]*(QB[1]*QB[1]),v) for pr,t,kx,v in ((prof[0],tm,Kx[0],Vm),(prof[1],tI,Kx[1],VI))]
    sxA=A_(sx); supt=supP(tm,tI,aA-mA,bA-mA,r); kp=[CH.supth(c,j,Xa-sxA,Xb_+sxA) for j in (1,2,3)]; dDt=(1+(supt+kp[0]*sxA*2)**2)*kp[0]*sxA*Q(1001,1000); DL=[dDt,QB[1].upper()*kp[1]*sxA,QB[1].upper()**2*kp[2]*sxA,A_(ep_+(ms+ej[0])*sx/Lm)]; le('tb',supt+dDt,A_(tb),c)
    # LamG.foot: ANY solution (x,u): x(s) in X(s)+-sx (near), |fF(gP(x))|<=el, |u-fV(gP(x))|<=el, all q in the cube.  Centre value from the foot equation by the mean value theorem, coefficients < M from the two ODEs, coefficient M on the cell from the box.
    el=A_(eL); sb_=z1*sxA; fc=[v[0] for v in footP(Xm,QB,prof[0])]; ang=CH.tha(c,Xs[0]+sb_)+arb.pi()/2-prof[0][4][0]
    # d/dx fF(gP x) = Re-part of Q' in the frame: enclosure through e^{i thP} and tau
    ta_=A_(zc['tau']); dF,dV=(ang.cos()+z1*ta_)/QB[1],(ang.sin()+z1*ta_)/QB[1]
    if not dF>0: bad.append(('slope',c))
    dx_=(-(fc[0]+z1*el))/dF; x0_=Xs[0]+dx_; u0_=fc[1]+dV*dx_+z1*el
    def ode(x0,u0,pr,NN):
        x,u=arb_series([x0],NN),arb_series([u0],NN)
        for _ in range(NN+1): d=CH.ths(c,x)+arb.pi()/2-pr[4]; a=1-pr[0]*u; x,u=intser(a/d.cos()*QB[1],x0,NN),intser(a*d.sin()/d.cos(),u0,NN)
        return x,u
    MO=12; tr=lambda s,N:arb_series([s[i] for i in range(N)],N); pm_,pI_=[tr(v,MO) for v in prof[0]],[tr(v,MO+1) for v in prof[1]]; xs_,us_=ode(x0_,u0_,pm_,MO)
    xR=arb(Xs[0].mid())+z1*(supP(Xm-Xs[0],XI-Xs[0],aA-mA,bA-mA,r)+sxA); uR=arb(Vs[0].mid())+z1*(supP(Vm-Vs[0],VI-Vs[0],aA-mA,bA-mA,r)+A_(ep_+(ms+ej[0])*sx/Lm)); xT,uT=ode(xR,uR,pI_,MO+1)
    P5=[[f(arb_series([v,1],MO+q)) for q,v in ((0,mA),(1,I))] for f in (sb.psi3,sb.h2)]; al2=QB[2]; wc_=us_-P5[0][0]*al2-P5[1][0]*(al2*al2); wT=uT-P5[0][1]*al2-P5[1][1]*(al2*al2); hz=up(bA-aA)*Q(1000001,2000000*16)
    for j in range(4):
        dq=arb_poly([wc_[i+j]*perm(i+j,j) for i in range(MO-j)]); v=arb(0)
        for z in range(16): v=v.max(sum((up(y)*hz**i for i,y in enumerate(dq(arb_poly([aA-mA+(bA-aA)*Q(2*z+1,32),1])).coeffs())),arb(0)).upper())
        v+=up(wT[MO])*perm(MO,j)*r**(MO-j); W0r[j]=max(W0r[j],float(v/A_(W0[j]))); le('W0',v,A_(W0[j]),c)
    # BoxG, lamB: pieces of the cell
    SP=24; Gs=[[arb(0)]*4 for _ in range(4)]; Ms=[arb(0)]*4
    for z in range(SP):
        so=aA+(bA-aA)*Q(2*z+1,2*SP)+z1*(up(bA-aA)*Q(1000001,2000000*SP)); pr=[PC[jp][i](so-Q(jp,16)) for i in range(4)]; xo=arb_poly(Xs)(arb_poly([so,0]) if False else so-mA); xo=arb_poly(Xs)(arb(so.mid())-mA)+up(XI[1])*z1*arb(so.rad())*Q(1001,1000)
        to=(CH.tha(c,xo)+arb.pi()/2-(TH[jp]+PC[jp][0].integral()(arb(so.mid())-Q(jp,16))+z1*up(pr[0])*arb(so.rad()))).tan(); vo=arb_poly(Vs)(so-mA); bx=[to,QB[1]*CH.tha(c,xo,1),QB[1]**2*CH.tha(c,xo,2),vo]; bx=[v+z1*(A_(P_)+d_) for v,P_,d_ in zip(bx,Pv,DL)]
        for i in range(4):
            v=UJ(pr[0],pr[1],pr[2],*[arb_series([y,1],2) if i==q else arb_series([y],2) for q,y in enumerate(bx)])
            for j in range(4): Gs[j][i]=Gs[j][i].max(up(v[j][1]))
        ss=arb_series([so,1],3); wo=[A_(v) for v in W]; cc_,hh=arb(so.mid()),arb(so.rad()); j1=s7J((32-sig-cc_)/3,hh/3); ch=[j1[0],j1[1]/3,j1[2]/18]; ja,jb=s7J((cc_-Q(41,4))/6,hh/6),s7J((60-cc_)/3,hh/3); zt=[ja[0]*jb[0],ja[1]/6*jb[0]+ja[0]*jb[1]/3,(ja[2]/36*jb[0]+2*ja[1]/6*jb[1]/3+ja[0]*jb[2]/9)/2]; lo=arb(so.lower()).max(arb(0))
        if inE: rh=rho(arb_series([lo],1))[0].upper(); Ms[0]=Ms[0].max(rh*(up(ch[0]).min(arb(1))*wo[0])**2); Ms[1]=Ms[1].max(rh*(2*up(ch[2])*wo[0]+2*up(ch[1])*wo[1]+up(ch[0]).min(arb(1))*wo[2])**2)
        if c>=kI: ww=wW(lo).upper(); Ms[2]=Ms[2].max(ww*(up(zt[0]).min(arb(1))*wo[1])**2); Ms[3]=Ms[3].max(ww*(2*up(zt[2])*wo[1]+2*up(zt[1])*wo[2]+up(zt[0]).min(arb(1))*wo[3])**2)
    for j in range(4):
        for i in range(4): le('G',Gs[j][i],A_(Gv[j][i]),c)
    for i in range(4):
        if (i<2 and inE) or (i>=2 and c>=kI): le('M',Ms[i],A_(Mv[i]),c)
    if c%50==0: print(c,round(time.time()-t0),len(bad),bad[-1:] ,flush=True)
for i in range(3):
    s=sum((up((1 if i==k else 0)-IS[i][k])+RS[i][k] for k in range(3)),arb(0))+SM[i][0]; le('contr',s,Q(1,2),i); le('start',up(IS[i][3])+RS[i][3]+SM[i][1],A_(R)/2,i)
L=LS[0]+Q(1,10**5)*LS[1]+Q(2,25)*(LS[2]+Q(3,10**5)*LS[3]); le('lam',L,A_(Fr(1,20000000)**2)); by={}
for v in bad: by.setdefault(v[0],[]).append(v)
o=dict(sha=__import__('hashlib').sha256(open(T+'WITN3/out/c6tipG_table.json','rb').read()).hexdigest(),unused=[k for k in F_ if k not in used][:5],overhang_X=ovm,cells=[C0,C1],count=cnt,room={k:[v[0],v[1]] for k,v in room.items()},W0_ratio=W0r,lam=float(L),nbad={k:len(v) for k,v in by.items()},bad={k:v[:6] for k,v in by.items()},sec=round(time.time()-t0))
json.dump(o,open(T+'R_WITN5/out/tipg%s.json'%('_%d'%C0 if AV else ''),'w'),indent=0,default=str); print(json.dumps(o,indent=0,default=str))
