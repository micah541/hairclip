# rows of SpecCert, NumSpectralS, NumModS, ThetaCert etc from own_eval.py's node data. Literals parsed from the Lean files. FLOAT.
import pickle,sys,re
from math import factorial,sqrt
import numpy as np
L='/mnt/c/Users/micahw/hairclip/lean/CWFlow/Hairclip/'
d=pickle.load(open(sys.argv[1],'rb')); sig=d['sig']; LL=d['L']; a_=d['a']; b_=d['b']; wq=d['wq']; M=5
def mul(a,b): return np.array([sum(a[j]*b[i-j] for j in range(i+1)) for i in range(len(a))])
def dif(a): return np.array([a[i+1]*(i+1) for i in range(len(a)-1)])
def pw(a,al):  # a^al Taylor
    o=[a[0]**al]
    for n in range(1,len(a)): o.append(sum((al*j-(n-j))*a[j]*o[n-j] for j in range(1,n+1))/(n*a[0]))
    return np.array(o)
def ex(a):
    o=[np.exp(a[0])]
    for n in range(1,len(a)): o.append(sum(j*a[j]*o[n-j] for j in range(1,n+1))/n)
    return np.array(o)
LAM=-576805778605229/2251799813685248
class Q: pass
def build(D):
    o=Q(); x,k,m,p,q,th=D[:6]; n=6; one=np.ones_like(x); z=0*x
    K=[k];Mm=[m];P=[p];Qq=[q];c=[np.cos(th)];s=[np.sin(th)]
    for i in range(n):
        cv=lambda A,B: sum(A[j]*B[i-j] for j in range(i+1))
        kq,kp,ks,kc=cv(K,Qq),cv(K,P),cv(K,s),cv(K,c)
        K.append(Mm[i]/(i+1));Mm.append(P[i]/4/(i+1));P.append(-kq/(i+1));Qq.append(((i==0)+kp)/(i+1));c.append(-ks/(i+1));s.append(kc/(i+1))
    X=np.array([x,one]+[z]*(n-1)); T_=n+1
    ph=pw(mul(X,X)+np.array([one]+[z]*n),2/3)/4
    lr=-ph.copy(); lr[0]=0; rj=ex(lr)      # rho(x+h)/rho(x)
    lr=ph.copy(); lr[0]=0; irj=ex(lr)
    dph=dif(ph); 
    t=(32-(x+sig))/3; tj=np.array([np.clip(t,0,1),-one/3]+[z]*(n-1))
    t2=mul(tj,tj);t4=mul(t2,t2); chi=mul(t4,35*np.array([one]+[z]*n)-84*tj+70*t2-20*mul(t2,tj))
    chi=np.where(t>=1,np.array([one]+[z]*n),chi)
    o.x=x;o.rho=D[14];o.chi=chi;o.dph=dph;o.k,o.m,o.p,o.q=k,m,p,q;o.cosTh=s[0]
    K,P,Qq,Mm=map(np.array,(K,P,Qq,Mm))
    o.f1=mul(chi,P[:T_]);o.f2=mul(chi,np.array(c)[:T_])
    W=[D[6]*1,D[7],D[8]/2,D[9]/6]   # already /rho(x)
    k2=mul(K,K);r=mul(K,Mm)+Qq/4
    for i in range(3):
        W.append((sum(-k2[j]*(i-j+2)*(i-j+1)*W[i-j+2]+r[j]*(i-j+1)*W[i-j+1] for j in range(i+1))+(.5-LAM)*W[i])/((i+1)*(i+2)*(i+3)*(i+4)))
    F=mul(np.array(W),irj)
    u=np.array([x/LL,one/LL]+[z]*(n-1));u2=mul(u,u);e=np.array([one]+[z]*n)-u2;e4=mul(mul(e,e),mul(e,e))
    ins=x<=LL
    o.eta1=np.where(ins,4*mul(u,e4),0);o.eta3=np.where(ins,32/3*mul(mul(u,u2),e4),0)
    o.F=F;o.f3=mul(chi,F)-a_*o.eta1-b_*o.eta3
    o.psi,o.dpsi,o.h2,o.dh2=D[10:14]
    o.g0=chi[0]*o.psi;o.gA=chi[0]*(o.psi-q*o.dpsi);o.gB=chi[0]*o.dpsi*o.cosTh
    fj=lambda f,j:f[j]*factorial(j)
    def Lst(g): return -fj(g,4)-k**2*fj(g,2)+(k*m+q/4)*fj(g,1)+g[0]/2
    o.radj=lambda f:Lst(mul(rj,f))
    def sadj(f):
        f2=dif(dif(f)); return fj(mul(rj[:len(f2)],f2),2)
    o.sadj=sadj; o.S=[f*1 for f in (o.f1,o.f2)]
    o.dphi=dph[0];o.dphi2=dph[1]
    return o
o=build(d['D'])
ip=lambda f,g:float(np.sum(wq*o.rho*f*g))
def lit(file,name):
    s=re.findall(r'\b%s := ([^\s]+)'%name,open(L+file).read()); assert len(s)==1,(name,s); return float(s[0])
mc=lambda n:lit('ModM/Const.lean',n)
ec=lambda n:lit('E02S/Const.lean',n)
rows=[]
def le(n,v,b): rows.append((n,v,b,'OK' if v<=b else 'FAIL',(b-v)/max(abs(b),1e-300)))
def mem(n,v,s): 
    lo,hi=mc(s+'lo'),mc(s+'hi'); rows.append((n,v,(lo,hi),'OK' if lo<=v<=hi else 'FAIL',min(v-lo,hi-v)/abs(v)))
f1,f2,f3=o.f1[0],o.f2[0],o.f3[0]
mem('m00',ip(f1,f1),'m00');mem('m01',ip(f1,f2),'m01');mem('m11',ip(f2,f2),'m11')
le('c0',abs(ip(f1,f3)),mc('g13'));le('c1',abs(ip(f2,f3)),mc('g23'))
mem('r0',ip(o.g0,f1),'r0');mem('r1',ip(o.g0,f2),'r1');mem('g33L',ip(o.g0,f3),'g33L');mem('g33P',ip(o.g0,f3),'g33P')
le('nf3',sqrt(ip(f3,f3)),mc('nf3'));mem('gA',ip(o.gA,f3),'gA');mem('gB',ip(o.gB,f3),'gB')
le('g0norm',sqrt(ip(o.g0,o.g0)),ec('N3E2'))
u3=o.radj(o.f3)-LAM*f3
le('u3n',sqrt(ip(u3,u3)),ec('EPS1'));le('u3g',abs(ip(u3,o.g0)),ec('XU3'))
G=np.array([[ip(f1,f1),ip(f1,f2)],[ip(f1,f2),ip(f2,f2)]]);le('nf12',sqrt(np.linalg.eigvalsh(G)[1]),ec('NF12'))
le('h2c',abs(ip(o.chi[0]*o.h2,f3)),mc('h2chi'))
txt=open(L+'ThetaL/R7Defs.lean').read()
num=lambda s:[float(v) for v in re.findall(r'-?\d+\.?\d*',s)]
c=[2.41395714966771,4.54209786939956,-85.29914429578266]
r=o.g0-(-2.41395714966771*f1-4.54209786939956*f2+85.29914429578266*f3); le('proj',ip(r,r),ec('N3P')**2)
R1,R2=o.radj(o.f1),o.radj(o.f2)
C1=R1-(1.90981319536242*f1+1.89566599048760*f2);C2=R2-(-0.79661710159891*f1-0.65981319532337*f2)
mem('gb00',ip(C1,C1),'gp00');mem('gb01',ip(C1,C2),'gp01');mem('gb11',ip(C2,C2),'gp11')
def lead(n,q,a1,a2,name):
    s=txt[txt.index('def %s :'%name):];s=s[s.index('⟨')+1:s.index('⟩')];p11,p12,p21,p22,d11,d12,d13,d21,d22,d23=num(s)
    T1=a1+p11*R1+p12*R2+d11*f1+d12*f2+d13*f3;T2=a2+p21*R1+p22*R2+d21*f1+d22*f2+d23*f3
    A11=-4*q*(p11*G[0,0]+p12*G[0,1])-ip(T1,T1);A22=-4*q*(p21*G[0,1]+p22*G[1,1])-ip(T2,T2)
    A12=-2*q*(p11*G[0,1]+p12*G[1,1]+p21*G[0,0]+p22*G[0,1])-ip(T1,T2)
    ok=A11>=0 and A22>=0 and A12**2<=A11*A22
    rows.append((n,(A11,A22,A12),'>=0','OK' if ok else 'FAIL',1-A12**2/(A11*A22)))
lead('q2',ec('MODE2'),o.sadj(o.f1),o.sadj(o.f2),'mult_q2')
for sg,sn in((1,'p'),(-1,'n')):
    for i in 'lh':
        for j in 'lh':
            c13=mc('c13'+('lo' if i=='l' else 'hi'));c23=mc('c23'+('lo' if j=='l' else 'hi'))
            lead('qf_'+sn+i+j,mc('Qfull'),sg*(-o.gA+c13*o.g0),sg*(o.gB+c23*o.g0),'mult_'+sn+i+j)
# NumModFFR integrals
AGL=0.983055791092600994574013384408317506313323974609375
GaA=abs(o.psi)+1e-3*abs(o.h2)+abs(o.q)*(abs(o.dpsi)+1e-3*abs(o.dh2))/AGL;GaB=abs(o.cosTh)*(abs(o.dpsi)+1e-3*abs(o.dh2))/AGL
x0=29-sig;core=o.x<x0
for j,f in enumerate((f1,f2,f3)):
    le('e1_%d'%j,ip(abs(f),GaA),mc('e1_%d'%j));le('e2_%d'%j,ip(abs(f),GaB),mc('e2_%d'%j))
    le('pq1_%d'%j,ip(core*(o.q*f/AGL)**2,1),mc('Pq1_%d'%j)**2);le('pc1_%d'%j,ip(core*(o.cosTh*f/AGL)**2,1),mc('Pc1_%d'%j)**2)
    le('isq_%d'%j,ip((~core)*abs(o.q*f),1)/AGL,mc('ISq_%d'%j));le('isc_%d'%j,ip((~core)*abs(o.cosTh*f),1)/AGL,mc('ISc_%d'%j))
t=build(d['DT'])
agc=(abs(t.k)*(1e-3*abs(t.psi)+1e-6*abs(t.h2)+.01))[t.x<=x0].max();ags=(abs(t.k)*(1e-3*abs(t.psi)+1e-6*abs(t.h2)+.02))[t.x>=x0].max()
le('agC(grid)',agc,1-AGL);le('agS(grid)',ags,1-AGL)
for r in rows: print('%-10s %s  lit %s  %s rel.room %.3g'%r)
# parity of f3 at 0
print('f3 jets at 0:',t.f3[1][0],t.f3[3][0]*6,'F jets',t.F[1][0],6*t.F[3][0],' u3 max near0')
# ---- ThetaCert
s=open(L+'ThetaL/Table.lean').read()
def tab(pref):
    out=[]
    for i in range(100):
        m_=re.search(r'def %s%d : [^\n]*:= '%(pref,i),s)
        if not m_: break
        e=s.find('\ndef ',m_.end()); e2=s.find('\n/--',m_.end()); e=min(v for v in (e,e2,len(s)) if v>0)
        b=s[m_.end():e]; b=b[:b.rindex(']')+1]; out+=eval(b)
    return out
print('thY def:',re.findall(r'def thY :[^\n]*\n?[^\n]*',s),re.findall(r'def thC :[^\n]*\n?[^\n]*',s))
Y=np.array(tab('thY'),float)/2**30;C=np.array(tab('thC'),float).reshape(69,15,5)/2**30;print('table shapes',Y.shape,C.shape)
eIx=lambda i,j:max(i,j)*(max(i,j)+1)//2+min(i,j)
K=9/8;om=1/32;worst=[]
TH=d['TH'];idx=0
for n in range(69):
    best=9
    for g in range(25):
        x=(n+g/24)/2
        if n==68 and x>32-sig: 
            continue
        i=idx;idx+=1;assert abs(t.x[i]-x)<1e-12
        tt=2*x-n;W=np.zeros((5,5));dW=np.zeros((5,5))
        for a in range(5):
            for b in range(5):
                e=eIx(a,b);cc=C[n][e];pI=np.polyval(cc[::-1],tt);dp=np.polyval([4*cc[4],3*cc[3],2*cc[2],cc[1]],tt)
                W[a,b]=(1-tt)*Y[n][e]+tt*Y[n+1][e]+tt*(1-tt)*pI
                dW[a,b]=2*(Y[n+1][e]-Y[n][e]+(1-2*tt)*pI+tt*(1-tt)*dp)
        k,m,p,q,P1,P2=t.k[i],t.m[i],t.p[i],t.q[i],t.dphi[i],t.dphi2[i];rh=sqrt(t.rho[i])
        A=np.zeros((5,5));A[0,0]=A[1,1]=-P1/2;A[0,1]=1;A[2:,0]=rh*np.array([t.f1[0][i],t.f2[0][i],t.f3[0][i]])
        Qm=np.zeros((5,5));Qm[0,0]=-(.25-3*m*m-k*p+om);Qm[0,1]=Qm[1,0]=(5*k*m+q/4)/2
        sv=np.array([W[1,0]+(P1**2-P2+k*k)/2,W[1,1]-P1,W[1,2],W[1,3],W[1,4]])
        Nm=dW+A.T@W+W@A+Qm-K*np.outer(sv,sv)
        dg=np.sqrt(np.diag(Nm)) if (np.diag(Nm)>0).all() else np.full(5,np.nan)
        ev=np.linalg.eigvalsh(Nm/np.outer(dg,dg))[0] if dg[0]==dg[0] else -1
        raw=np.linalg.eigvalsh(Nm)[0]
        best=min(best,ev); worst.append((ev,raw,n,x))
worst.sort();print('ThetaCert grid points',len(worst),'min scaled eig',worst[:4]);print(' min raw eig',min(w[1] for w in worst),' xChi1',32-sig,'<=34.5')
# robustness: worst Sylvester pivot of N scaled, by cell
import collections
c_=collections.defaultdict(lambda:9)
for ev,raw,n,x in worst: c_[n]=min(c_[n],ev)
print('per cell min scaled eig:',' '.join('%d:%.2g'%(n,c_[n]) for n in range(69)))
