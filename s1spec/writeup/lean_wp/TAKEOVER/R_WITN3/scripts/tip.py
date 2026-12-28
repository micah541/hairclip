"""TipD of the stored table (P2W3/Tip.lean): own transcription.  Number clauses on all cells; function clauses at sample points s, corners q of the cube, extreme p, v (balls); integrals by Gauss (24 nodes).
psi3, h2: class Slow of S1FINE/scripts/base.py (Lean text; reviewed R_SDDEF).  f3, chi, zeta, rho, wW: written here."""
import sys; sys.path.insert(0,"/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/R_WITN3/scripts/tip.py".rsplit('/',1)[0])
from s1 import *
import random,json,importlib.util,time
from flint import arb_series
random.seed(int(sys.argv[2]) if len(sys.argv)>2 else 3); STP=int(sys.argv[1]) if len(sys.argv)>1 else 1
W3=T+'WITN3/out/'; tip=json.load(open(W3+'c6tipb_run1.json')); cy=json.load(open(W3+'c6cylb_run1.json')); tb=tip['table']; N=len(tb)-1; kE,kI=tip['kE'],tip['kI']
sys.path.append(T+'S1FINE/scripts'); sp=importlib.util.spec_from_file_location('s1base',T+'S1FINE/scripts/base.py'); sb=importlib.util.module_from_spec(sp); sp.loader.exec_module(sb); ctx.prec=192; ctx.cap=30
B=Base(180,arb(1)); q0=[arb(int(v))/arb(2)**80 for v in tip['q0_times_2_80']]; R=arb(2)**-32; rn=[arb(v)/arb(2)**40 for v in tip['r_nodes_times_2_40']]; A=[[arb(v)/2**20 for v in r] for r in tip['A_times_2_20']]
o={}; bad=[]; room={}; mx={}
def le(n,a,b):
    a,b=arb(a),arb(b)
    if not a<=b: bad.append(n)
    if float(b)>0 and float(a)>0: room[n]=min(room.get(n,9e99),float((b/a).lower()))
def sm(n,a,b,c=None):
    r=float(abs(a)/b) if float(b) else (0. if float(abs(a))==0 else 9.); mx[n]=max(mx.get(n,0.),r)
    if r>1: bad.append((n,c,r))
def ser(x,n): return arb_series([x,1],n)
def s7(t):
    f=float(t[0]); 
    return t*0 if f<=0 else (t*0+1 if f>=1 else t**4*(35-84*t+70*t*t-20*t*t*t))
chi=lambda x:s7((32-sig-x)/3); zeta=lambda x:s7((x-Q(41,4))/6)*s7((60-x)/3)
def jets(f,x,n):
    s=f(ser(arb(x),n)); r=[]; c=1
    for i in range(n): r.append(s[i]*c); c*=i+1
    return r
rho=lambda x:(-((1+x*x).log()*Q(2,3)).exp()/4).exp()
def dpsi(x):
    bl=s7(arb_series([(x-Q(121,4))/8],1))[0]; return (1-bl)*4*x/(1+x*x)+bl*x/3*(-(1+x*x).log()/3).exp()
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
def rF(x): i=min(int(float(x)*16),547); return AP[i](x-Q(i,16))
def f3r(x):
    """rho f3"""
    u=x/LF; z=(1-u*u)**4 if float(u)<1 else arb(0); c=jets(chi,x,1)[0]; return c*rF(x)-rho(x)*(aa*4*u*z+bb*Q(32,3)*u**3*z)
def FA(i,x):
    c=jets(chi,x,1)[0]; k,m,p,q,th=S1(x); return rho(x)*c*(A[i][0]*c*p+A[i][1]*c*th.cos()+0)+c*A[i][2]*f3r(x)         # psi2=<1,nu>=cos theta
# adjoint equation: rho F = W0, W0'=W1, W1'=W2, W2'=W3, W3'=sum c_i W_i (sign and form: residual of the 4th derivative)
def odeadj(x):
    i=min(int(float(x)*16),547); p=AP[i]; D=[p]
    for _ in range(4): D.append(D[-1].derivative())
    v=[z(x-Q(i,16)) for z in D]; k,m,pp,q,_=S1(x); lam=-Q(576805778605229,2251799813685248); r=v[4]-((Q(1,2)-lam)*v[0]+(k*m+q/4)*v[1]-k*k*v[2]); return float(abs(r))/max(1e-300,float(abs(v[4]))+float(abs(v[0]))+float(abs(v[2])))
o['adj_ode_rel']=[odeadj(arb(x)) for x in (.03,1.7,5.1,9.9,14.3,20.2,27.7,33.1)]
o['adj_end']=[float(rF(32-sig)/(rho(32-sig))-Q(7672120421526703,2**55))]
xE=32-sig
def rs(x):
    z=float(x)*16; j=min(int(z),959); return rn[j]+(rn[j+1]-rn[j])*(16*x-j)
tU=[fh for fh in [float.fromhex(s) for s in cy['t']]]; vU=[[FR(s) for s in r] for r in cy['v']]
def Ut(j,x): return vU[j][max(0,min(len(vU[j])-1,bisect.bisect_right(tU,float(x))-1))]
def Us(j,a,b): i0=max(bisect.bisect_right(tU,float(a))-1,0); i1=bisect.bisect_right(tU,float(b))-1; return max((vU[j][i] for i in range(i0,i1+1)),key=float)
from flint import arb as _a
GG=[arb.legendre_p_root(20,k,weight=True) for k in range(20)]; CI=[arb(0)]
def intw(a,b): h=(b-a)/2; return sum((wt/w(a+h*(1+r)) for r,wt in GG),arb(0))*h
for i in range(32): CI.append(CI[-1]+intw(Q(i,2),Q(i+1,2)))
def DG(x):
    f=float(x)
    if f<=16: i=min(int(f*2),31); I=CI[i]+intw(Q(i,2),arb(x))
    else: I=CI[-1]+1/w(arb(16))*Q(2,7)*16*((x/16).sqrt()**7-1)
    return Q(11,10**13)*I.sqrt()
hp=arb.pi()/2; t0=time.time(); ends=[]; Isum=[[arb(0)]*4 for _ in range(3)]; rsum=[[arb(0)]*4 for _ in range(3)]; Sm=[[arb(0)]*2 for _ in range(3)]; LM=[arb(0)]*4; mt=0.; fr_=[]
for c,z in enumerate(tb):
    a,b=FR(z['s'][0]),FR(z['s'][1]); ends.append((z['s'][0],z['s'][1])); m=FR(z['m']); X=arb_poly([arb(int(v))/arb(2)**120 for v in z['X']]); V=arb_poly([arb(int(v))/arb(2)**120 for v in z['V']])
    de,eta,ww,xl,xh,dg,mc,ms=[FR(z[k]) for k in ('de','eta','w','xl','xh','dg','mc','ms')]; e=[FR(s) for s in z['eps']]; Dx=[FR(s) for s in z['Dx']]; Du=[FR(s) for s in z['Du']]; K=[FR(s) for s in z['K']]; u=[FR(s) for s in z['u']]; D=[FR(s) for s in z['D']]; Lp,Lm=q0[1]+R,q0[1]-R; ln=b-a
    le('del',2*de*Lp,ww); le('dgb',DG(xh) if float(xh)>0 else 0,dg); le('eta',eta,Q(9,10)); le('hDx',dg+e[0]*Lp,mc*Dx[0]); le('hDx0',dg+e[2]*Lp,mc*Dx[1]); le('hDu',e[1]+(dg+ms*Dx[0])/Lm,Du[0]); le('hDu0',e[3]+(dg+ms*Dx[1])/Lm,Du[1])
    for i in range(3): le('jetD',u[i]+K[i]*Dx[0],D[i]); le('jetU',Us(i,max(0,float(xl)),xh),u[i])
    inE=c<kE; row=c<=kE
    if row: pc_=[arb_poly([arb(int(v))/arb(2)**120 for v in q]) for q in z['c']]; ez,we=FR(z['e']),FR(z['we'])
    M=[FR(s) for s in z['M']]; LM=[x+v*ln for x,v in zip(LM,M)]
    if inE:
        mh=FR(z['mh'])
        for i in range(3):
            r_,mF=z['I'][i]; mF=FR(mF)
            for k_ in range(4): Isum[i][k_]+=arb(int(r_[k_][0]))/arb(2)**130; rsum[i][k_]+=FR(r_[k_][1])
            Sm[i][0]+=mF*(ez+2*R*mh)*ln; Sm[i][1]+=mF*we*ln
    if c%STP: continue
    if inE:
        cols=[lambda s:pc_[0](s-m),lambda s:pc_[1](s-m),lambda s:-(sb.psi3(s)+sb.h2(s)*2*q0[2]),lambda s:pc_[2](s-m)]
        nodes=[(a+(b-a)/2*(1+r),wt*(b-a)/2) for r,wt in GL[::1]] if c%(4*STP)==0 else None
        if nodes:
            FV=[[FA(i,s) for i in range(3)] for s,_ in nodes]; cv=[[f(s) for f in cols] for s,_ in nodes]
            for i in range(3):
                for k_ in range(4):
                    I=sum((wt*FV[n_][i]*cv[n_][k_] for n_,(s,wt) in enumerate(nodes)),arb(0)); fr_.append(float(abs(I-arb(int(z['I'][i][0][k_][0]))/arb(2)**130).lower()/FR(z['I'][i][0][k_][1])))
    for f in (0.,random.random(),1.):
        s=a+(b-a)*arb(f)
        if f==1. : s=b-arb('1e-9')
        k,mm,p,q,th=S1(s); Tv=acb(th.sin(),-th.cos()); nu=acb(th.cos(),th.sin()); thS=th-hp; x=X(s-m); v=V(s-m); r=rs(s)
        if not (r>=arb('-1e-30') and r-ww>=xl and r+ww<=xh and xl<=x<=xh): bad.append(('win',c))
        gx=B.g(x) if float(x)>=0 else -B.g(-x).conjugate() if False else None
        if gx is None:
            if float(x)<0: gx=acb(0)+acb((B.th(0,x)-hp).cos(),(B.th(0,x)-hp).sin())*x      # |x| tiny there
            else: gx=B.g(x)
        for qq,e1,e2,tag in [(q0,e[2],e[3],'res0')]+[([q0[i]+R*random.choice((-1,1)) for i in range(3)],e[0],e[1],'res') for _ in range(2)]:
            Z=(gx-qq[0])/qq[1]; fF=Z.real*Tv.real+Z.imag*Tv.imag-q; fV=Z.real*nu.real+Z.imag*nu.imag-p; sm(tag+'F',fF,e1,c); sm(tag+'V',fV-v,e2,c)
            if tag=='res':
                Zr=(B.g(r)-qq[0])/qq[1]; G=acb(q*Tv.real+p*nu.real,q*Tv.imag+p*nu.imag); sm('dist',abs(Zr-G)+dg/Lm,de,c)
            # d q
            if tag=='res':
                pp=[D[i]*random.choice((-1,1)) for i in range(3)]; vv=Du[0]*random.choice((-1,1)); t_=(B.th(0,x)-hp+pp[0]-thS).tan(); z_=acb(q*Tv.real+(p+v+vv)*nu.real,q*Tv.imag+(p+v+vv)*nu.imag)
                du=lambda w_:(t_*(w_.real*Tv.real+w_.imag*Tv.imag)-(w_.real*nu.real+w_.imag*nu.imag))/qq[1]
                if row and s<=xE: sm('dq',abs(du(acb(1))-pc_[0](s-m))+abs(du(z_)-pc_[1](s-m)),ez,c)
                # lamv
                d_=B.th(0,x)-hp+pp[0]-thS; t=d_.tan(); q_=1/d_.cos(); a1,a2=B.th(1,x)+pp[1],B.th(2,x)+pp[2]; vel=1/qq[1]; U=v+vv; n_=p/4
                J1=(1-k*U)*t; JM=(1-k*U)*q_/vel; JD1=JM*a1-k; JE1=-(mm*U+k*J1); J2=JE1*t+(1-k*U)*((1+t*t)*JD1); JE2=-(n_*U+2*mm*J1+k*J2); JM1=(JE1*q_+(1-k*U)*(q_*t*JD1))/vel; JD2=JM1*a1+JM**2*a2-mm
                J3=JE2*t+2*JE1*((1+t*t)*JD1)+(1-k*U)*(2*t*(1+t*t)*JD1**2+(1+t*t)*JD2)
                if f==1.: sI=s
                else: sI=s
                P3,H2_=jets(sb.psi3,sI,4),jets(sb.h2,sI,4); w_=[y-qq[2]*P3[i]-qq[2]**2*H2_[i] for i,y in enumerate((U,J1,J2,J3))]
                ch,zt=jets(chi,s,3),jets(zeta,s,3)
                if inE: L0=rho(s)*(ch[0]*w_[0])**2; L1=rho(s)*(ch[2]*w_[0]+2*ch[1]*w_[1]+ch[0]*w_[2])**2; sm('M0',L0,M[0],c); sm('M1',L1,M[1],c)
                if c>=kI: L2=wW(s)*(zt[0]*w_[1])**2; L3=wW(s)*(zt[2]*w_[1]+2*zt[1]*w_[2]+zt[0]*w_[3])**2; sm('M2',L2,M[2],c); sm('M3',L3,M[3],c)
        if row and s<=xE: sI=s; sm('w0',abs(v-q0[2]*sb.psi3(sI)-q0[2]**2*sb.h2(sI)-pc_[2](s-m))+Du[1],we,c)
        if inE:
            for i in range(3): sm('mF',FA(i,s),FR(z['I'][i][1]),c)
            sm('mh',sb.h2(s if f<1. else b-arb('1e-9')),FR(z['mh']),c)
        le_ku=float(3*abs(k)*de); mt=max(mt,abs(float(t)))
        if le_ku>.5 or float((1+3*abs(k)*de)*eta.tan())>1: bad.append(('ku',c))
        for g_ in (-1,-.5,0,.6,1):
            y=r+ww*arb(g_)
            if float(y)>=0: sm('angp',abs(B.th(0,y)-hp-thS)+Ut(0,y),eta,c)
            yy=ww-r
            if float(yy)>0: yn=yy*arb(abs(g_)+1e-9)/(1+1e-9); sm('angn',abs(-arb.pi()-(B.th(0,yn)-hp)-thS)+Ut(0,yn),eta,c)
            xx=xl+(xh-xl)*arb((g_+1)/2); d1=B.th(0,xx)-hp-thS; sm('trig_s',d1.sin(),ms,c); sm('trig_c',mc,d1.cos(),c)
            for i in range(3): sm('jetK',B.th(i+1,xx),K[i],c)
gap=max(abs(float(Fr(ends[i+1][0])-Fr(ends[i][1]))) for i in range(N)); o['gap']=gap; o['first_last']=[ends[0][0],ends[-1][1]]; o['kE']=(FR(tb[kE]['s'][0])-xE).str(5); o['kI']=tb[kI]['s'][0]; o['increasing']=all(Fr(x)<Fr(y) for x,y in ends); o['tan_max']=mt
for i in range(3):
    s=sum((abs((1 if i==k_ else 0)-Isum[i][k_])+rsum[i][k_] for k_ in range(3)),arb(0))+Sm[i][0]; le('contr%d'%i,s,Q(1,2)); le('start%d'%i,abs(Isum[i][3])+rsum[i][3]+Sm[i][1],R/2)
L=sum((FR(z['M'][0])*(FR(z['s'][1])-FR(z['s'][0])) for z in tb[:kE]),arb(0))+FR('1e-5')*sum((FR(z['M'][1])*(FR(z['s'][1])-FR(z['s'][0])) for z in tb[:kE]),arb(0))+Q(2,25)*(sum((FR(z['M'][2])*(FR(z['s'][1])-FR(z['s'][0])) for z in tb[kI:]),arb(0))+FR('3e-5')*sum((FR(z['M'][3])*(FR(z['s'][1])-FR(z['s'][0])) for z in tb[kI:]),arb(0)))
le('lam',L,FR('2.5e-15')); o['lam_sum']=float(L); le('alp',abs(q0[2])+R,FR('1.5e-4')); le('lmax',FR('6.49201905343e-5')*(q0[1]+R),FR('6.75e-5')); detA=sum(A[0][i]*(A[1][(i+1)%3]*A[2][(i+2)%3]-A[1][(i+2)%3]*A[2][(i+1)%3]) for i in range(3)); o['detA']=float(detA)
o.update(int_ratio_max=max(fr_),int_n=len(fr_),max_ratio=mx,room=room,nbad=len(bad),bad=[str(b) for b in bad[:25]],time=round(time.time()-t0)); json.dump(o,open(T+'R_WITN3/out/tip_%d.json'%STP,'w'),indent=0); print(json.dumps(o,indent=0))
