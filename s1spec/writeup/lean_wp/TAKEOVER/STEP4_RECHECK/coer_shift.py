"""(C1)+(C2) recheck: for tc in a sub-ball J of slab i, every even u in H^4_rho supported in [0,XE] with <u,phi_j>_rho=0:  B(u) <= -c|u|^2 - theta|u''|^2.
Own derivation, u=e^{phi/2}w, s1=phi'/2:   -<Lu,u>-theta|u''|^2 = int (1-theta)w''^2 + P w'^2 + R w^2,
 P=-6s1^2+b2-theta(4s1^2-2s1'-2g), g=s1'+s1^2, R=s1^4+3s1'^2+4s1 s1''-b2''/2+(b2 s1)'-b2 g+b1'/2-b1 s1-b0-theta(g^2+g''-2(s1 g)').
Method (differs from cert7): degree-9 C^1 Legendre-bubble elements on 90 cells + EXPLICIT TAIL z (z'' orthogonal to P_7 on each cell, |z|<=gamma_e|z''|),
constraints by penalty K sum <f_j,w>^2 (valid lower bound), positivity by float Cholesky with an a-posteriori residual bound |A-LL^T|, and the tau-dependence
by direct enclosure over the sub-ball (divided differences), not by a rate integral over the interval.
Quadrature: Taylor polynomials on subcells of length <=0.2 with interval remainder."""
import sys,time,json
from mybase import *
import numpy as np
from flint import arb_series,arb_mat
N=13; NP=N+5; DEG=9; HC=0.5; HS=0.2; TH=arb(25)/1000
sys.path.insert(0,'/home/claude/s1spec/step3nl/agent_int/v3')
import c4fun
PSI=c4fun.PSI; PM=PSI.M
def ipw(a,k):
    v=arb(1)
    for _ in range(k): v=v*a
    return v
up=lambda a:(lambda v:v if v==v else float("inf"))(float(abs(a).upper())); fl=lambda a:float(a.mid())
def cap(n): ctx.cap=n
def ser(p,n=None): return arb_series(p.coeffs() or [0],n or ctx.cap)
def der(s,k):
    c=s.coeffs(); return arb_series([c[i+k]*(factorial(i+k)//factorial(i)) for i in range(len(c)-k)] or [0],max(1,ctx.cap-k))
def rng(s,r):      # range of a series (as Taylor polynomial) on |t|<=r
    v=arb(0)
    for k,c in enumerate(s.coeffs()): v=v+(c if k==0 else c*arb(0,r**k))
    return v
class Sh:
    """re-expansion about the subcell midpoint first, ball shift second (keeps ball radii small)"""
    def __init__(s,S,ball): h=XT[S.e+1]-XT[S.e]; s.a=arb_poly([(S.m-XT[S.e])/h,1/h]); s.b=arb_poly([arb(0,1)*S.r,1]) if ball else None
    def __call__(s,p): v=p(s.a); return v if s.b is None else v(s.b)
# ---------------------------------------------------------------- mesh
bp=[(x,'k') for x in XT if fl(x)<fl(XE)]+[(p.a,'p') for p in PSI.pieces if fl(p.a)>0]+[(arb(PM.XC),'c'),(X1,'1'),(XE,'E')]
bp=sorted([b[0] for b in bp],key=fl); pts=[bp[0]]
for b in bp[1:]:
    assert fl(b)-fl(pts[-1])>1e-6 or fl(b)==fl(pts[-1])
    if fl(b)>fl(pts[-1]): pts.append(b)
CELL=[]
for a,b in zip(pts,pts[1:]):
    m=int(np.ceil(fl(b-a)/HC)); g=[a]+[arb(fl(a+(b-a)*k/m)) for k in range(1,m)]+[b]; CELL+=list(zip(g,g[1:]))
xf=[fl(x) for x in XT]
class Sub: pass
SUB=[]
for ic,(a,b) in enumerate(CELL):
    m=int(np.ceil(fl(b-a)/HS)); g=[a]+[arb(fl(a+(b-a)*k/m)) for k in range(1,m)]+[b]
    for x,y in zip(g,g[1:]):
        S=Sub(); S.cell=ic; S.m=(x+y)/2; S.r=(y-x)/2; S.e=max(i for i in range(40) if xf[i]<fl(S.m)); S.X=S.m+arb(0,1)*S.r; SUB.append(S)
# basis on cell: hermite cubics in (value a, slope a, value b, slope b), bubbles n=2..DEG-2
q2=lambda c:arb_poly([q(Fr(x)) for x in c])
def antider2(n):
    # double antiderivative of Legendre P_n on [-1,1] vanishing (with derivative) at -1 (and at 1 for n>=2)
    from flint import fmpq_poly
    A,B=fmpq_poly([1]),fmpq_poly([0,1])
    for k in range(1,n): A,B=B,(B*fmpq_poly([0,2*k+1])-A*k)*fmpq(1,k+1)
    p=B if n>=1 else A
    I=p.integral(); I=I-I(fmpq(-1)); I2=I.integral(); I2=I2-I2(fmpq(-1)); return arb_poly([arb(c) for c in I2.coeffs()])
NB=DEG-3; BUB=[antider2(n) for n in range(2,DEG-1)]; H3=[q2([Fr(1,2),Fr(-3,4),0,Fr(1,4)]),q2([Fr(1,4),Fr(-1,4),Fr(-1,4),Fr(1,4)]),q2([Fr(1,2),Fr(3,4),0,Fr(-1,4)]),q2([Fr(-1,4),Fr(-1,4),Fr(1,4),Fr(1,4)])]
NG=(N+2*DEG+2)//2+1; GL=[arb.legendre_p_root(NG,k,weight=True) for k in range(NG)]
nc=len(CELL); ndof=2*(nc+1)+NB*nc
def dofs(c): return [2*c,2*c+1,2*c+2,2*c+3]+[2*(nc+1)+NB*c+i for i in range(NB)]
FREE=[i for i in range(ndof) if i not in (1,2*nc,2*nc+1)]; FM=-np.ones(ndof,int); FM[FREE]=np.arange(len(FREE)); n=len(FREE)
C=[]
for a,b in CELL:
    h=(b-a)/2; lc=[H3[0],H3[1]*h,H3[2],H3[3]*h]+[B*(h**arb(1.5)*(2*k+5)) for k,B in enumerate(BUB)]
    C.append((a,h,lc))
al=lambda M:arb(2)/(2*M+1); GAM1=al(DEG-2); GAM0=al(DEG-2)*al(DEG-3)     # |z'|<=GAM1*h|z''|, |z|<=GAM0*h^2|z''| (h=half cell)
for S in SUB:
    a,h,lc=C[S.cell]; sh=arb_poly([(S.m-a)/h-1,1/h]); lp=[p(sh) for p in lc]; d1=[p.derivative() for p in lp]; d2=[p.derivative() for p in d1]
    S.t=[z*S.r for z,w in GL]; S.w=[w*S.r for z,w in GL]
    S.B0=arb_mat([[p(t) for p in lp] for t in S.t]); S.B1=arb_mat([[p(t) for p in d1] for t in S.t]); S.B2=arb_mat([[p(t) for p in d2] for t in S.t])
    S.M0=[[p(t) for t in S.t] for p in lp]
# ---------------------------------------------------------------- fixed functions
def psi_poly(e):
    P=PSI.pieces[e]; L=P.b-P.a
    y=arb_poly([-P.a*P.sc+1,P.sc]); b1=b2=arb_poly([0])
    cf=P.cfs[0]
    for ck in cf[:0:-1]: b1,b2=2*y*b1-b2+ck,b1
    p=y*b1-b2+cf[0]; u=arb_poly([-P.a/L,1/L])
    for d in range(5): p=p+PHL[d](u)*(PSI.Hl[e][d]*L**d)+PHR[d](u)*(PSI.Hr[e][d]*L**d)
    return p
PSP=[psi_poly(e) for e in range(len(PSI.pieces))]
def psi_ser(x,X):
    if fl(X)<28:
        e=max(i for i,p in enumerate(PSI.pieces) if fl(p.a)<fl(X)); v=PSP[e](arb_poly([X,1])); return ser(v if x is X else v(arb_poly([x-X,1])))
    s=arb_series([x+PM.STIP,1],ctx.cap); v=arb_series([0],ctx.cap)
    pw=lambda a:(s.log()*a).exp()
    for j in range(4): v=v+pw(PM.A-4*j)*PM.AJ[j]
    E0=3*((PM.XC+PM.STIP)/4)**(arb(4)/3)
    return v*PM.C1+((pw(arb(4)/3)*(-3*(arb(1)/4)**(arb(4)/3))+E0).exp())*PM.C2
SM=arb_poly([0,0,0,0,35,-84,70,-20])
def chi_ser(x,X): return arb_series([1],ctx.cap) if fl(X)<fl(X1) else ser(SM(arb_poly([(XE-x)/3,-arb(1)/3])))
class Curve:
    """theta (exact poly) and Gamma along the subcells for x-polys kp[e]"""
    def __init__(s,kp):
        s.kp=kp; s.th=[]; t=-arb.pi()/2
        for e in range(38):
            I=kp[e].integral()*(XT[e+1]-XT[e])+t; s.th.append(I); t=I(arb(1))
        s.Gr=[]; s.Gi=[]; gr=-DS1; gi=arb(0)
        for S in SUB:     # value at subcell midpoints by Taylor integration left->mid->right
            c=[]
            for x in (0,1):
                cap(NP); T=ser(Sh(S,x)(s.th[S.e])); c.append((T.cos().coeffs(),T.sin().coeffs()))
            r=S.r
            def I(k,s_):  # int over left half (s_=-1) or right half (+1), length r
                v=sum((c[0][k][j]*(1 if s_>0 else (-1)**j)*r**(j+1)/(j+1) for j in range(NP-1)),arb(0)); return v+c[1][k][NP-1]*arb(0,1)*r**NP/NP
            gr=gr+I(0,-1); gi=gi+I(1,-1); s.Gr.append(gr); s.Gi.append(gi); gr=gr+I(0,1); gi=gi+I(1,1)
    def ser(s,i,ball):
        S=SUB[i]; sh=Sh(S,ball); T=ser(sh(s.th[S.e])); c,sn=T.cos(),T.sin()
        z=arb(0,1)*S.r if ball else arb(0)
        Gr=c.integral()+(s.Gr[i]+z); Gi=sn.integral()+(s.Gi[i]+z)
        cc=Gr.coeffs()[:ctx.cap]; Gr=arb_series(cc,ctx.cap); Gi=arb_series(Gi.coeffs()[:ctx.cap],ctx.cap)
        return dict(sh=sh,cos=c,sin=sn,p=Gi*c-Gr*sn,q=Gr*c+Gi*sn,n=-sn,Gr=Gr,Gi=Gi)
def fixed():
    L=Late(); CL=Curve([k[0] for k in L.K])
    for i,S in enumerate(SUB):
        S.F=[]
        for ball in (0,1):
            cap(NP+1); x=S.X if ball else S.m; X=arb_series([x,1],ctx.cap); ph=(((X*X+1).log())*(arb(2)/3)).exp()/4
            g=CL.ser(i,ball); ch=chi_ser(x,S.m); fj=[ch*g['p'],ch*g['n'],ch*psi_ser(x if ball else S.m,S.m)]; rho=(-ph).exp()
            s1=der(ph,1)/2; s1p,s1pp,s1p3=der(s1,1),der(s1,2),der(s1,3); G=s1p+s1*s1; Gpp=der(G,2)
            cap(N+1); tr=lambda s:arb_series(s.coeffs()[:N+1],N+1)
            em=tr((-ph/2).exp()); ep=tr((ph/2).exp()); s1,s1p,s1pp,Gt,Gpp=map(tr,(s1,s1p,s1pp,G,Gpp)); Gp=tr(der(G,1))
            d=dict(em=em,echi=em*tr(ch),s1=s1,s1p=s1p,g=Gt,Pf=-6*s1*s1-TH*(4*s1*s1-2*s1p-2*Gt),Rf=s1*s1*s1*s1+3*s1p*s1p+4*s1*s1pp-TH*(Gt*Gt+Gpp-2*(s1p*Gt+s1*Gp)),x=arb_series([x,1],N+1))
            d['f']=[em*tr(f) for f in fj]; d['L']=[]
            for f in fj:
                F=rho*f; d['L'].append([ep*tr(der(F,k)) for k in (0,1,2,4)])
            S.F.append(d)
    return L
def blin(b,F,k=None):   # b=(b2,b2',b2'',b1,b1',b0): P-, R-parts and ell_j parts (linear in b)
    b2,b2p,b2pp,b1,b1p,b0=b; s1,s1p,g=F['s1'],F['s1p'],F['g']
    P=b2; R=-b2pp/2+b2p*s1+b2*s1p-b2*g+b1p/2-b1*s1-b0
    ell=[b2*L[2]+(2*b2p-b1)*L[1]+(b2pp-b1p+b0)*L[0] for L in F['L']]
    return P,R,ell
def rem(cen,bal,r):    # centre Taylor poly (N coeffs) and sup remainder
    c=cen.coeffs()[:N]; b=bal.coeffs(); return c,(up(b[N])*float(r.upper())**N*1.0000001 if len(b)>N else 0.0)
def split(p,s0):  return None
class Slab:
    def __init__(s,sl): s.T=Tip(sl); s.sl=sl
    def at(s,tc0,hw):
        """state at tc0 (exact dyadic) and tc-powers about tc0 for the ball |s|<=hw"""
        T=s.T; tc0=arb(tc0); from math import comb as cb
        K=[]
        for e in range(38):
            K.append([sum((T.K[e][k]*(cb(k,m)*tc0**(k-m)) for k in range(m,9)),arb_poly([0])) for m in range(9)])
        sh=arb_poly([tc0,1]); c=T.c(sh).coeffs(); b=T.b(sh).coeffs(); return K,c,b
def run(SL,tc0,hw,c,Kpen=2.0e4,verbose=0):
    t0=time.time(); K,cs,bs=SL.at(tc0,hw); s=arb(0,hw); c0,b0=cs[0],bs[0]
    rest=lambda v,k0=1:sum((x*ipw(s,m-k0) for m,x in enumerate(v) if m>=k0),arb(0))
    Dc,Db=rest(cs),rest(bs)
    h_=[XT[e+1]-XT[e] for e in range(38)]
    # exact coefficient polys in u per tc power: k, Q, b1 (all as [centre, m=1, m=2, lump>=3])
    def lump(v): return [v[0],v[1],v[2],sum((p*ipw(s,m-1) for m,p in enumerate(v) if m>=3),arb_poly([0]))]
    CU=Curve([k[0] for k in K]); el=[]; Qe=[arb(0)]*17; Th=[arb(0)]*9; csm=[(cs[m] if m<len(cs) else arb(0)) for m in range(17)]
    for e in range(38):
        ih=1/h_[e]; k0=K[e]; k1=[p.derivative()*ih for p in k0]; k2=[p.derivative()*ih for p in k1]
        def conv(A,B,mm=17):
            r=[arb_poly([0])]*17
            for i,x in enumerate(A):
                for j,y in enumerate(B): r[i+j]=r[i+j]+x*y
            return r
        kk1=conv(k1,k1); kk=conv(k0,k0); kk2=conv(k0,k2); k01=conv(k0,k1)
        Q=[p.integral()*h_[e]+Qe[m] for m,p in enumerate(kk1)]; Qe=[p(arb(1)) for p in Q]
        thm=[p.integral()*h_[e]+Th[m] for m,p in enumerate(k0)]; Th=[p(arb(1)) for p in thm]
        x=arb_poly([XT[e],h_[e]])
        b=[[-p for p in kk],[-2*p for p in k01],[-2*(p+r) for p,r in zip(kk1,kk2)],[Q[m]-x*csm[m]-6*k01[m] for m in range(17)],
           [-5*kk1[m]-6*kk2[m]-csm[m] for m in range(17)],[csm[m]-3*kk1[m]-4*kk2[m] for m in range(17)]]
        el.append(dict(b=[lump(v) for v in b],k2=lump(k2),th=lump(thm)))
    # phase 1: centre functions
    rows=[]; M=[[arb(0)]*3 for _ in range(3)]
    for i,S in enumerate(SUB):
        E=el[S.e]; o=[]
        for ball in (0,1):
            F=S.F[ball]; cap(N+1); g=CU.ser(i,ball); sh=g['sh']; V=c0*g['p']+b0*g['n']-ser(sh(E['k2'][0])); gi=[F['echi']*v for v in (g['p'],g['n'],V)]
            P,R,ell=blin([ser(sh(v[0])) for v in E['b']],F); P=P+F['Pf']; R=R+F['Rf']; ell=[l-L[3] for l,L in zip(ell,F['L'])]
            o.append((P,R,gi,ell,g))
        r=S.r
        for a in range(3):
            for j in range(3):
                pc=(o[0][2][a]*S.F[0]['f'][j]).coeffs(); pb=(o[1][2][a]*S.F[1]['f'][j]).coeffs()
                M[a][j]+=sum((2*r**(k+1)/(k+1)*pc[k] for k in range(0,min(N,len(pc)),2)),arb(0))+(pb[N] if len(pb)>N else arb(0))*arb(0,1)*r**N*2*r
        rows.append(o)
    Mm=arb_mat(M); MiT=Mm.inv().transpose()          # A_j=sum_i g_i MiT[i,j]
    # divided differences in tc
    dg=[]; MD=[[arb(0)]*3 for _ in range(3)]; DGr=arb(0); DGi=arb(0)
    def val(v,sh,cp): cap(cp); return ser(sh(v[1]))+ser(sh(v[2]))*s+ser(sh(v[3]))
    for i,S in enumerate(SUB):
        E=el[S.e]; r=S.r; rr=arb(0,1)*r; mids=[]
        # D Gamma: integrand i e^{i th0} Dth (1+ball)
        cap(3); shm,shX=Sh(S,0),Sh(S,1)
        DthX=val(E['th'],shX,3); sup=up(rng(DthX,0)) if 0 else up(DthX.coeffs()[0]); y=hw*sup
        if not y<.1: print(i,S.e,DthX,E['th'][1]); raise SystemExit
        gc=rows[i][0][4]; gX=rows[i][1][4]; tr=lambda z,k:arb_series(z.coeffs()[:k],k)
        ir=-(tr(gX['sin'],3)*DthX); ii=tr(gX['cos'],3)*DthX; cap(1); Dm=val(E['th'],shm,1); cap(2); ir0=(-(tr(gc['sin'],2)*val(E['th'],shm,2))).coeffs()+[arb(0)]*2; ii0=(tr(gc['cos'],2)*val(E['th'],shm,2)).coeffs()+[arb(0)]*2
        irc=ir.coeffs()+[arb(0)]*3; iic=ii.coeffs()+[arb(0)]*3; e2=arb(0,sup*y/2)
        half=lambda z0,z2,sg:z0[0]*r+sg*z0[1]*r**2/2+z2[2]*arb(0,1)*r**3/3+e2*r
        DGrm=DGr+half(ir0,irc,-1); DGim=DGi+half(ii0,iic,-1); DGr=DGrm+half(ir0,irc,1); DGi=DGim+half(ii0,iic,1)
        out=[]
        for ball in (0,1):
            cp=3 if ball else 1; cap(cp); sh=shX if ball else shm; g=rows[i][ball][4]; F=S.F[ball]; T=lambda z:arb_series(z.coeffs()[:cp],cp)
            E1,E2=arb(1)+arb(0,y),arb(1)+arb(0,y/2)     # e^{-is Dth} and (e^{-isDth}-1)/(-is Dth); complex balls handled by adding cross components
            co,si,p,qq,nn=[T(g[k]) for k in ('cos','sin','p','q','n')]; Dt=val(E['th'],sh,cp)
            dGr=arb_series([DGrm+(rr*up(irc[0]) if ball else 0)]+([irc[0],irc[1]] if ball else []),cp); dGi=arb_series([DGim+(rr*up(iic[0]) if ball else 0)]+([iic[0],iic[1]] if ball else []),cp)
            # conj(T0)*DG = (Dq0 + i Dp0); conj(T0)Gamma0 = q+ip
            u=dGr*co+dGi*si; v=dGi*co-dGr*si
            Dq=u+Dt*p; Dp=v-Dt*qq; err=y*(up(rng(u,0))+up(rng(v,0)))+y/2*sup*(up(p.coeffs()[0])+up(qq.coeffs()[0]))
            Dp=Dp+arb(0,err); Dn=-(co*Dt)+arb(0,y/2*sup)
            DV=-val(E['k2'],sh,cp)+p*Dc+Dp*(c0+s*Dc)+nn*Db+Dn*(b0+s*Db); ec=T(F['echi']); G=[ec*z for z in (Dp,Dn,DV)]
            Dbs=[val(b_,sh,cp) for b_ in E['b']]; FF={k:T(F[k]) for k in ('s1','s1p','g')}; FF['L']=[[T(z) for z in L] for L in F['L']]
            out.append((G,blin(Dbs,FF)))
        for a in range(3):
            for j in range(3):
                cap(3); f0=(out[0][0][a].coeffs() or [arb(0)])[0]*S.F[0]['f'][j].coeffs()[0]; f2=(out[1][0][a]*T(S.F[1]['f'][j])).coeffs()+[arb(0)]*3
                MD[a][j]+=2*r*(f0+f2[2]*arb(0,1)*r**2/3)
        dg.append(out)
    MDm=arb_mat(MD); Y=-(MDm*Mm.inv()); Y=arb_mat([[arb(fl(Y[a,j])) for j in range(3)] for a in range(3)])
    dM=arb_mat([[s*z for z in row] for row in (MDm+Y*Mm+arb_mat([[s*z for z in row] for row in (Y*MDm).tolist()])).tolist()])
    if verbose: print("MD",MDm,"\nY",Y,"\ndM",dM,"\nM",Mm)
    Em=(Mm+dM).inv().transpose()-MiT        # crude but dM is second order
    # shift ell_j by an exact float combination of f_i (allowed: <f_i,w>=0); shrinks |ell_j|
    cap(N+1); GF=np.zeros((3,3)); GB=np.zeros((3,3))
    for i,S in enumerate(SUB):
        ev=lambda z:np.array([fl(arb_poly(z.coeffs()[:N])(t)) for t in S.t]); W=np.array([fl(w) for w in S.w]); vf=[ev(z) for z in S.F[0]['f']]; vb=[ev(z) for z in rows[i][0][3]]
        for a in range(3):
            for j in range(3): GF[a,j]+=(W*vf[a]*vf[j]).sum(); GB[a,j]+=(W*vb[a]*vf[j]).sum()
    KAP=np.linalg.solve(GF,GB.T).T
    for i,S in enumerate(SUB):
        for ball in (0,1):
            l=rows[i][ball][3]; rows[i][ball][3][:]=[l[j]-sum((S.F[ball]['f'][a]*arb(float(KAP[j,a])) for a in range(3)),arb_series([0],N+1)) for j in range(3)]
    # phase 2: assemble
    mu0=np.zeros(nc); mu1=np.zeros(nc); nA=[arb(0)]*3; nb=[arb(0)]*3; dA=[arb(0)]*3; db_=[arb(0)]*3; nf=[arb(0)]*3; remA=remb=remf=0.0
    Ac=[[arb(0)]*3 for _ in range(nc)]; Bc=[[arb(0)]*3 for _ in range(nc)]; Fc=[[arb(0)]*3 for _ in range(nc)]; supc=[[0.0]*3 for _ in range(nc)]; Psup=np.zeros(nc); Rsup=np.zeros(nc); PT=[]
    c=arb(c)
    for i,S in enumerate(SUB):
        o0,o1=rows[i]; r=S.r; ic=S.cell; L2=2*r; cap(N+1)
        Pc,e1=rem(o0[0],o1[0],r); Rc,e0=rem(o0[1]-c,o1[1],r)
        A0=[sum((o0[2][k]*MiT[k,j] for k in range(3)),arb_series([0],N+1)) for j in range(3)]; A1=[sum((o1[2][k]*MiT[k,j] for k in range(3)),arb_series([0],N+1)) for j in range(3)]
        Aj=[rem(a,b,r) for a,b in zip(A0,A1)]; bj=[rem(a,b,r) for a,b in zip(o0[3],o1[3])]; fj=[rem(a,b,r) for a,b in zip(S.F[0]['f'],S.F[1]['f'])]
        remA=max([remA]+[x[1] for x in Aj]); remb=max([remb]+[x[1] for x in bj]); remf=max([remf]+[x[1] for x in fj])
        dv=lambda k0,k1: (k0.coeffs() or [arb(0)])[0]+ ((k1.coeffs()+[arb(0)]*2)[1])*arb(0,1)*r
        O=dg[i]; mu1[ic]=max(mu1[ic],up(s*dv(O[0][1][0],O[1][1][0]))+e1); mu0[ic]=max(mu0[ic],up(s*dv(O[0][1][1],O[1][1][1]))+e0)
        cap(3); T3=lambda z,k:arb_series(z.coeffs()[:k],k)
        gt=[]                          # dg~_k = s(Dg+Y g0+sY Dg)
        for k in range(3):
            z=[]
            for ball,cp in ((0,1),(1,3)):
                cap(cp); G=O[ball][0]; g0=[T3(rows[i][ball][2][a],cp) for a in range(3)]
                z.append(G[k]+sum((g0[a]*Y[k,a]+G[a]*(s*Y[k,a]) for a in range(3)),arb_series([0],cp)))
            gt.append(z)
        for j in range(3):
            z=[]
            for ball,cp in ((0,1),(1,3)):
                cap(cp); g0=[T3(rows[i][ball][2][a],cp) for a in range(3)]
                z.append(sum((gt[a][ball]*(s*(MiT[a,j]+Em[a,j]))+g0[a]*Em[a,j] for a in range(3)),arb_series([0],cp)))
            dA[j]+=L2*ipw(dv(*z),2); db_[j]+=L2*ipw(s*dv(O[0][1][2][j],O[1][1][2][j]),2)
            for (cf,_),nn_,cc in ((Aj[j],nA,Ac),(bj[j],nb,Bc),(fj[j],nf,Fc)):
                p=arb_poly(cf); I=(p*p).integral(); v=I(r)-I(-r); nn_[j]+=v; cc[ic][j]+=v
        Pp=arb_poly(Pc); Rp=arb_poly(Rc); PT.append((Pp,Rp,[arb_poly(x[0]) for x in Aj],[arb_poly(x[0]) for x in bj],[arb_poly(x[0]) for x in fj]))
        rr=float(r.upper()); sp=lambda p:up(sum((ck*ipw(arb(0,1)*r,k) if k else ck for k,ck in enumerate(p.coeffs())),arb(0)))
        supc[ic]=[max(a,b) for a,b in zip(supc[ic],(sp(Rp),sp(Pp.derivative()),sp(Pp)))]
    sq=lambda v:[up(abs(x).sqrt()) if up(x)>0 else 0. for x in v]
    nA,nb,dA,db_,nf=[ [float((x+arb(0,1e-28)).sqrt().upper()) if x.lower()>0 else float(arb(up(x)).sqrt().upper()) for x in v] for v in (nA,nb,dA,db_,nf)]
    Ltot=6.0; rA,rb,rf=remA*Ltot,remb*Ltot,remf*Ltot      # sqrt(34.25)<6
    dA=[x+rA for x in dA]; db_=[x+rb for x in db_]
    eP=sum(a*y+x*b+a*b for a,b,x,y in zip(dA,db_,nA,nb))*1.000001+sum(2*Kpen/(f*f*.999)*rf*(f+rf) for f in nf)
    # tail constants
    hf=np.array([fl(h) for _,h,_ in C]); g1=fl(GAM1)*hf*1.000001; g0=fl(GAM0)*hf**2*1.000001
    tA=[float(np.sqrt(sum(g0[k]**2*up(Ac[k][j]) for k in range(nc)))*1.000001) for j in range(3)]; tb=[float(np.sqrt(sum(g0[k]**2*up(Bc[k][j]) for k in range(nc)))*1.000001) for j in range(3)]; tf=[float(np.sqrt(sum(g0[k]**2*up(Fc[k][j]) for k in range(nc)))*1.000001) for j in range(3)]
    d1,d2,ep=.5,.2,.5
    RS=np.array([x[0] for x in supc])+mu0+eP; P1S=np.array([x[1] for x in supc]); PS=np.array([x[2] for x in supc])+mu1
    pen=[Kpen/(f*f)*1.000001 for f in nf]; pel=[Kpen/(f*f)*.999999 for f in nf]
    left=1-.025-d1-d2-float(np.max(PS*g1**2+RS*g0**2))-sum(a*b for a,b in zip(tA,tb))-sum(p*(1/ep-1)*t*t for p,t in zip(pen,tf))
    info=dict(c=fl(c),mu0=float(mu0.max()),mu1=float(mu1.max()),eP=eP,left=left,rem=[remA,remb,remf],n=n,nA=nA,nb=nb,dA=dA,db=db_)
    if not left>0: return False,dict(info,why='tail')
    # matrix
    Al=np.zeros((n,n)); Rad=np.zeros((n,n)); vec=np.zeros((9,n)); vr=np.zeros((9,n))
    KE=[arb_mat(len(dofs(0)),len(dofs(0))) for _ in range(nc)]; VE=[arb_mat(len(dofs(0)),9) for _ in range(nc)]
    for S,(Pp,Rp,Aj,bj,fj) in zip(SUB,PT):
        ic=S.cell; k3=3*g0[ic]**2/d1; w2=arb(975)/1000-k3*PS[ic]**2; w1=-mu1[ic]-k3*P1S[ic]**2; w0=-mu0[ic]-eP-k3*RS[ic]**2
        D=lambda f:arb_mat(NG,NG,[f(k) if k==l else arb(0) for k in range(NG) for l in range(NG)])
        KE[ic]=KE[ic]+S.B2.transpose()*D(lambda k:S.w[k]*w2)*S.B2+S.B1.transpose()*D(lambda k:S.w[k]*(Pp(S.t[k])+w1))*S.B1+S.B0.transpose()*D(lambda k:S.w[k]*(Rp(S.t[k])+w0))*S.B0
        VE[ic]=VE[ic]+S.B0.transpose()*arb_mat([[S.w[k]*p(S.t[k]) for p in Aj+bj+fj] for k in range(NG)])
    for ic in range(nc):
        d=[FM[x] for x in dofs(ic)]
        for a,x in enumerate(d):
            if x<0: continue
            for b_,y in enumerate(d):
                if y>=0:
                    v=KE[ic][a,b_]; Al[x,y]+=fl(v); Rad[x,y]+=float(v.rad())+2e-16*abs(fl(v))
            for k in range(9):
                v=VE[ic][a,k]; vec[k,x]+=fl(v); vr[k,x]+=float(v.rad())+2e-16*abs(fl(v))
    ab=np.abs(Al)
    for j in range(3):
        A,B,F=vec[j],vec[3+j],vec[6+j]; X=.5*np.outer(A,B); Al+=X+X.T; ab+=np.abs(X)+np.abs(X.T)
        kf=pel[j]*(1-ep); kA=-1.5/d2*tb[j]**2*1.000001; kB=-1.5/d2*tA[j]**2*1.000001
        for k_,v,rv in ((kf,F,vr[6+j]),(kA,A,vr[j]),(kB,B,vr[3+j])):
            X=k_*np.outer(v,v); Al+=X; ab+=np.abs(X); Rad+=abs(k_)*(np.outer(np.abs(v)+rv,rv)+np.outer(rv,np.abs(v)+rv))
        Rad+=np.outer(np.abs(A)+vr[j],vr[3+j])+np.outer(vr[j],np.abs(B)+vr[3+j]); 
    Rad=Rad+Rad.T; Rad+=40*2.3e-16*ab; Al=(Al+Al.T)/2
    sc=2.0**-np.round(np.log2(np.sqrt(np.abs(np.diag(Al))))); As=Al*sc[:,None]*sc[None]; Rs=Rad*sc[:,None]*sc[None]
    u=1.2e-16; sh=2e-9
    for sh in (1e-10,1e-9,1e-8):
        try: Lc=np.linalg.cholesky(As-sh*np.eye(n))
        except np.linalg.LinAlgError: return False,dict(info,why='chol',lam=float(np.linalg.eigvalsh(As)[0]))
        Er=np.abs(As-sh*np.eye(n)-Lc@Lc.T)+(n+4)*u*(np.abs(Lc)@np.abs(Lc).T)*1.01+4*u*np.abs(As)+Rs
        e=float(Er.sum(1).max())*1.000001
        if e<sh: return True,dict(info,shift=sh,err=e,t=time.time()-t0)
    return False,dict(info,why='err',err=e)
if __name__=='__main__':
    t0=time.time(); fixed(); print('cells',nc,'sub',len(SUB),'n',n,'fixed',time.time()-t0,flush=True)
    sl=int(sys.argv[1]); SL=Slab(sl)
    for tc,hw,c in ((0.,1e-9,.07),(0.,1e-9,.0755),(0.,.25,.06),(0.,.5,.06)): print(tc,hw,c,run(SL,tc,hw,c),flush=True)
