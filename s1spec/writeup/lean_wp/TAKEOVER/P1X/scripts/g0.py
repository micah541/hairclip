# [float] L2 growth rate of the P1 linearisation at the stored centres (slab ends). no proof.
import json,numpy as np,sys,os
from numpy.fft import rfft,irfft
from scipy.linalg import eigh
CK='/home/claude/s1spec/step4/t3/p1/ckpt/'
def load(i):
    j=json.load(open(CK+f'slab_{i:05d}.json'))
    return np.array([float(int(m))*2.0**e for m,e in j['xbar']]),j['tau']
def Jmat(u,Nm):
    """matrix J_nm on sin modes 1..Nm (true projection, no aliasing: grid)"""
    M=len(u); Ng=2*(2*M+2*Nm+8); a=2*np.pi*np.arange(Ng)/Ng
    k=np.arange(Ng//2+1,dtype=float)
    def syn(c,p):  # derivative p of sum c_n sin n a
        X=np.zeros(Ng//2+1,complex); n=np.arange(1,len(c)+1); X[1:len(c)+1]=-0.5j*Ng*c*(1j*n)**p
        return irfft(X,Ng)
    v=syn(u,1); w=syn(u,2); K=1+v
    ik=1j*k.copy(); ik[0]=1
    def P(f):
        X=rfft(f); X[0]=0; return irfft(X/ik,Ng)
    W=P(w*w); J=np.zeros((Nm,Nm))
    for m in range(1,Nm+1):
        e=m*np.cos(m*a); eta=-m*m*np.sin(m*a)
        f1=-(K*K)*e            # -d( K^2 e )  -> project after derivative
        X=rfft(f1)*1j*k + rfft(e*W+K*P(2*w*eta))
        J[:,m-1]=-2*X[1:Nm+1].imag/Ng
        J[m-1,m-1]+=-m**4       # th'''' ; -th'' is inside K^2 (K^2=1+..)
    return J,np.abs(K).max(),np.sqrt((w*w).mean())
if __name__=='__main__':
    prev=None;G=0;Gk=0;GL=0
    for i in range(0,97,1):
        u,tau=load(i)
        # trim
        nz=np.nonzero(np.abs(u)>1e-22)[0]; u=u[:min(len(u),nz[-1]+1)]
        Km=np.abs(1+np.array([0])).max()
        a=np.linspace(0,np.pi,4001); 
        Kg=1+np.cos(np.outer(a,np.arange(1,len(u)+1)))@(u*np.arange(1,len(u)+1)); Kmx=abs(Kg).max()
        Nm=int(max(60,1.5*Kmx+30))
        J,Kmx,wr=Jmat(u,Nm)
        S=(J+J.T)/2; mu=eigh(S,eigvals_only=True,subset_by_index=[Nm-1,Nm-1])[0]
        lam=np.linalg.eigvals(J).real.max()
        if prev is not None:
            h=tau-prev[0]; G+=h*(mu+prev[1])/2; Gk+=h*(Kmx**4+prev[2]**4)/2; GL+=h*(lam+prev[3])/2
        prev=(tau,mu,Kmx,lam)
        print(i,len(u),Nm,f'tau={tau:.4e} K={Kmx:.2f} mu={mu:.4e} mu/K4={mu/Kmx**4:.4f} lam/K4={lam/Kmx**4:.4f} G={G:.3f} intK4={Gk:.2f} GL={GL:.3f}',flush=True)
