"""third route recomputation (double precision, quadrature / collocation / Ritz); shares no code with INDEP_CHECK.  Profile: bvp.npy (bvp.py). psi3,h2: pinned c4fun.py (proof tree)."""
import sys,json,re
import numpy as np
from numpy.polynomial import chebyshev as Ch
sys.path.insert(0,'/home/claude/s1spec/step3nl/agent_int/v3'); sys.dont_write_bytecode=True
from flint import arb
import c4fun
Y=np.load(sys.argv[1]); N=Y.shape[2]-1; H=.25; xc=-np.cos(np.pi*np.arange(N+1)/N); IV=np.linalg.inv(Ch.chebvander(xc,N)); CF=Y@IV.T
def prof(x):
    x=np.atleast_1d(x); e=np.minimum((x/H).astype(int),CF.shape[1]-1); t=(x-e*H)*2/H-1; T=np.cos(np.arange(N+1)[:,None]*np.arccos(np.clip(t,-1,1)))
    return np.einsum('cei,ie->ce',CF[:,e,:],T) if False else np.array([np.sum(CF[c,e,:]*T.T,axis=1) for c in range(4)])
SIG=float(prof(np.array([80.]))[3][0]-80); X0,X1=29-SIG,32-SIG
gx,gw=np.polynomial.legendre.leggauss(12)
def quad(a,b,h=1/16):
    n=int(np.ceil((b-a)/h-1e-9)); ed=np.linspace(a,b,n+1); w=(b-a)/n; return ((ed[:-1,None]+w/2+gx*w/2).ravel(),np.tile(gw*w/2,n))
# angle by quadrature
ed=np.arange(0,80,.125); qx,qw=quad(0,80,.125); kk=prof(qx)[0].reshape(len(ed),-1); cum=np.concatenate([[0],np.cumsum((kk*qw.reshape(len(ed),-1)).sum(1))]); THI=cum[-1]
def theta(x):
    i=(x/.125).astype(int); a=i*.125; r=x-a; s=np.zeros_like(x)
    for g,w in zip(gx,gw): s+=w/2*r*prof(a+r*(g+1)/2)[0]
    return cum[i]+s
rho=lambda x:np.exp(-(1+x*x)**(2/3)/4); dphi=lambda x:x*(1+x*x)**(-1/3)/3
s7=lambda t:np.where(t<=0,0,np.where(t>=1,1,t**4*(35-84*t+70*t**2-20*t**3)))
def sj(u,j):       # j-th derivative of s7 in u
    P=np.polynomial.Polynomial([0,0,0,0,35,-84,70,-20]); return np.where((u>0)&(u<1),P.deriv(j)(u) if j else P(u),0 if j else (u>=1)*1.)
chij=lambda x,j=0:sj((X1-x)/3,j)*(-1/3)**j
OUT=[]
def row(n,v,own,lean,sense='<='):
    ok=(v<=lean) if sense=='<=' else (v>=lean); OUT.append((n,v,own,lean)); print('%-34s third %.12g  checker %.12g (rel %.1e)  lean %.12g  %s'%(n,v,own,abs(v-own)/abs(own),lean,'ok' if ok else '*** EXCEEDS'),flush=True)
def jets(M,x,n=5): return np.array([[float(z.mid()) for z in M.jets_any(arb(float(t)),float(t),n)] for t in x]).T
k0,D=prof(np.array([0.]))[0][0],-prof(np.array([0.]))[2][0]
S={r['field']:r for r in json.load(open('/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/INDEP_CHECK/out/SUMMARY.json'))['rows']}
g=lambda s:float(re.sub(r'[\[\]]','',s).split('+/-')[0]) if s else None
def R(n,v,sense='<='): r=S[n]; row(n,v,g(r['own_hi'] or r['own_lo']),g(r['lean']),sense)
R('TipEncl.lo',-SIG,'>='); R('TipS.D_le',D); R('TipS.k0_ge',k0,'>=')
x=np.linspace(8,16.25,4001); J=jets(c4fun.PSI,x,2); R('GS2Sups.|psi3| [8,16.25]',abs(J[0]).max())
x=np.linspace(16.25,60,3001); J=jets(c4fun.PSI,x,2); JH=jets(c4fun.H2,x,2); R("GS2Sups.|psi3'|",abs(J[1]).max()); R("GS2Sups.|h2'|",abs(JH[1]).max())
yS=2.2490776515; pE=5123/5000; cU=816/625
# strip integrals, Gram
wq=lambda a,b:quad(a,b)
xx=np.concatenate([quad(0,X0)[0],quad(X0,X1)[0]]); ww=np.concatenate([quad(0,X0)[1],quad(X0,X1)[1]]); rr=rho(xx)*ww
k,m,p,q=prof(xx); th=theta(xx); ct,st=np.sin(th),-np.cos(th); P3=jets(c4fun.PSI,xx,5); HH=jets(c4fun.H2,xx,5); chi=chij(xx)
ip=lambda f,h:np.sum(rr*f*h)
f1,f2=chi*p,-chi*st; g0=chi*P3[0]; gA=chi*(P3[0]-q*P3[1]); gB=chi*P3[1]*ct
R('NumMod.m00',ip(f1,f1)); R('NumMod.m01',ip(f1,f2)); R('NumMod.m11',ip(f2,f2)); R('NumMod.r1',ip(g0,f2)); R('NumSpectral.g0norm',ip(g0,g0)**.5)
R('NumE0N.gabn GABN',np.linalg.eigvalsh([[ip(gA,gA),ip(gA,gB)],[ip(gA,gB),ip(gB,gB)]])[-1]**.5); R('NumE0N.nh2r NH2R',ip(chi*HH[0],chi*HH[0])**.5)
R('NumSpectral.nf12',np.linalg.eigvalsh([[ip(f1,f1),ip(f1,f2)],[ip(f1,f2),ip(f2,f2)]])[-1]**.5)
sx,sw=quad(X0,X1); R('NumE0T.strip IR',np.sum(sw*rho(sx)))
# adjoint function W: collocation with unknown lambda on [0,45], even at 0, W=W'=0 at 45
from scipy.sparse import csc_matrix; from scipy.sparse.linalg import spsolve
M=N+1; L=45; nc=int(L/H); DM=np.array([Ch.chebval(xc,Ch.chebder(np.eye(N+1)[i])) for i in range(N+1)]).T@np.linalg.inv(Ch.chebvander(xc,N))*2/H
Kc,Mc,Pc,Qc=[Y[c].ravel() for c in range(4)]; lam=-.2561532; n=4*M*nc+1
U=np.zeros((4,nc*M)); xn=((np.arange(nc)[:,None]+(xc+1)/2)*H).ravel(); U[0]=rho(xn)
for it in range(30):
    ro=[];co=[];va=[];r=np.zeros(n)
    def A(i,j,v): ro.append(i);co.append(j);va.append(v)
    for e in range(nc):
        for c in range(4):
            for a in range(M):
                j=e*M+a; ii=c*nc*M+j
                if a==0 and e>0: A(ii,ii,1);A(ii,ii-1,-1);continue
                if a==0:
                    if c in(1,3): A(ii,c*nc*M,1)
                    else: A(ii,(c//2)*nc*M+nc*M-1,1)
                    continue
                for b in range(M): A(ii,c*nc*M+e*M+b,DM[a,b])
                if c<3: A(ii,(c+1)*nc*M+j,-1)
                else:
                    A(ii,2*nc*M+j,Kc[j]**2);A(ii,nc*M+j,-(Kc[j]*Mc[j]+Qc[j]/4));A(ii,j,-(.5-lam));A(ii,n-1,U[0,j]); r[ii]=U[0,j]*lam
    A(n-1,0,1);r[n-1]=1; s=spsolve(csc_matrix((va,(ro,co)),shape=(n,n)),r); U=s[:-1].reshape(4,-1); d=s[-1]-lam; lam=s[-1]
    if it>1 and abs(d)<1e-13: break
print('adjoint eigenvalue',lam,'(checker -0.25615322053588)')
def Wv(x): e=np.minimum((x/H).astype(int),nc-1); t=(x-e*H)*2/H-1; T=np.cos(np.arange(N+1)[:,None]*np.arccos(np.clip(t,-1,1))); C=U.reshape(4,nc,M)@IV.T; return np.array([np.sum(C[c,e]*T.T,1) for c in range(4)])
W=Wv(xx); f3=chi*W[0]/rho(xx); SC=.032355276481/ip(g0,f3); f3=f3*SC; print('scale',SC)
R('NumMod.nf3',ip(f3,f3)**.5); R('NumMod.c1',abs(ip(f2,f3))); R('NumMod.gA',ip(gA,f3)); R('NumMod.gB',ip(gB,f3)); R('NumModE0.h2c',abs(ip(chi*HH[0],f3)))
B=np.array([f1,f2,f3]); G=np.array([[ip(a,b) for a in B] for b in B]); c=np.linalg.solve(G,[ip(b,g0) for b in B]); R('NumSpectral.proj123',ip(g0-c@B,g0-c@B)**.5)
# spectral: Ritz with even polynomial-type basis: B-splines degree 7 clamped at X1 (v..v'''=0), even at 0
from scipy.interpolate import BSpline
import scipy.linalg as sl
def basis(nk,deg=7):
    kn=np.concatenate([-np.linspace(0,X1,nk)[:0:-1],np.linspace(0,X1,nk)]); h=kn[1]-kn[0]; kn=np.concatenate([kn[0]-h*np.arange(deg,0,-1),kn,kn[-1]+h*np.arange(1,deg+1)]); nb=len(kn)-deg-1; o=[]
    keep=[i for i in range(nb) if kn[i+deg+1]<=X1+1e-9 and kn[i]>=-X1-1e-9]
    for i in keep:
        cc=np.zeros(nb);cc[i]=1; j=nb-1-i
        if j<i: continue
        if j!=i: cc[j]=1
        b=BSpline(kn,cc,deg); o.append([b(xx,nu=d) for d in range(5)])
    return np.array(o)      # (n,5,x)
th0=[v for v in ()]
src=open('/mnt/c/Users/micahw/hairclip/lean/CWFlow/Hairclip/E02S/Const.lean',encoding='utf-8').read()
def cst(n):
    m_=re.search(r'\b'+n+r' := ([-\d.e]+)',src); return float(m_[1])
thFM,om=cst('thFM'),cst('thOmega'); print('thFM',thFM,'thOmega',om)
Lv=lambda v:-v[4]-k**2*v[2]-(5*k*m+q/4)*v[1]+(1/4-3*m**2-k*p)*v[0]
for nk in (60,90):
    V=basis(nk); sc=1/np.sqrt((V[:,0]**2*rr).sum(1)); V=V*sc[:,None,None]
    LV=np.array([Lv(v) for v in V]); A_=(LV*rr)@V[:,0].T; A_=(A_+A_.T)/2+(1-1/thFM)*(V[:,2]*rr)@V[:,2].T; Mm=(V[:,0]*rr)@V[:,0].T
    C_=np.array([(V[:,0]*rr)@b for b in B]); Z=sl.null_space(C_/np.linalg.norm(C_,axis=1)[:,None],rcond=1e-12); w,Q_=np.linalg.eigh(Z.T@Mm@Z); keep=w>w[-1]*1e-12; T=Z@Q_[:,keep]/np.sqrt(w[keep]); e=np.linalg.eigvalsh(T.T@A_@T)[-1]
    print('theta Ritz nk',nk,'sup of (<Lv,v>+(1-1/thFM)|v\'\'|^2)/|v|^2 =',e,' Lean needs <=',-om,flush=True)
    # q2lead by Ritz, constraints f1,f2 only: y=M^-1(<Lv,f1>,<Lv,f2>)
Z=sl.null_space((C_/np.linalg.norm(C_,axis=1)[:,None])[:2],rcond=1e-12); w,Q_=np.linalg.eigh(Z.T@Mm@Z); keep=w>w[-1]*1e-12; T=Z@Q_[:,keep]/np.sqrt(w[keep])
dp=dphi(xx); e_=1e-5; dp2=(dphi(xx+e_)-dphi(xx-e_))/(2*e_)
DR=V[:,4]-2*dp*V[:,3]+(dp**2-dp2)*V[:,2]; l=(LV*rr)@B[:2].T; y=l@np.linalg.inv(G[:2,:2]); z=(DR*rr)@B[:2].T; Qm=-(y@z.T); Qm=(Qm+Qm.T)/2; R('NumSpectral.q2lead',np.linalg.eigvalsh(T.T@Qm@T)[-1])
T=None
c13=[cst2 for cst2 in ()]
json.dump(OUT,open(sys.argv[2],'w'),indent=1)
