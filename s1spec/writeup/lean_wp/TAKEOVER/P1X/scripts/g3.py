# [float] weighted Hilbert-Schmidt bound of the level-0 rate:
# q(z) = -|z''+(k^2 z-2wZ)/2|^2 + 1/4|k^2 z-2wZ|^2 + int loc z^2, loc=(kw)'-w^2/2+mw/2, Z(x)=int g_x k z, g_x=1_{y<x}-(1-y/pi)
# 1/4(k^2z-2wZ)^2 <= (1+d)k^4/4 z^2+(1+1/d)w^2Z^2 ; rate<=mu if p=mu-loc-(1+d)k^4/4>0 and int (1+1/d)w^2(x) int g^2k^2/p dy dx<=1
import sys; sys.path.insert(0,'/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/P1X/scripts')
from g0 import *
def fields(i):
    u,tau=load(i); nz=np.nonzero(np.abs(u)>1e-22)[0]; u=u[:min(len(u),nz[-1]+1)]
    M=len(u); Ng=8*M; a=2*np.pi*np.arange(Ng)/Ng; n=np.arange(1,M+1)
    X=np.zeros(Ng//2+1,complex); f=[]
    for p in (1,2,3): X[1:M+1]=-.5j*Ng*u*(1j*n)**p; f.append(irfft(X,Ng))
    h=Ng//2+1; return tau,a[:h],1+f[0][:h],f[1][:h],f[2][:h]
def rate(x,k,w,k2,upd=60):
    dx=x[1]; I=lambda f:(f[1:]+f[:-1]).sum()*dx/2
    cum=lambda f:np.concatenate([[0],np.cumsum((f[1:]+f[:-1])*dx/2)])
    mw=I(w*w)/np.pi; loc=.5*w*w+k*k2+.5*mw; k4=k**4/4+1e-300; K4=abs(k).max()**4
    def D(mu):
        # alternate: d chosen to minimise int (1+1/d)w^2 kap + ..., given current p
        base=mu-loc-k4
        if base.min()<=0: return 9e9,None
        d=.5*base/k4
        for it in range(upd):
            p=base-d*k4
            c=k*k/p; C1=cum(c*x*x/np.pi**2); C2=cum(c*(1-x/np.pi)**2); kap=C1+(C2[-1]-C2)
            cd=(1+1/d)*w*w; # adjoint: s(y)=int_x g_x(y)^2 cd(x)
            e=cum(cd); s=(x/np.pi)**2*(e[-1]-e)+ (1-x/np.pi)**2*e*1.0
            # g_x(y): y<x -> y/pi ; y>x -> -(1-y/pi).  s(y)=int_{x>y}(y/pi)^2+int_{x<y}(1-y/pi)^2
            s=(x/np.pi)**2*(e[-1]-e)+(1-x/np.pi)**2*e
            val=I(cd*kap)
            # stationarity: -w^2 kap/d^2 + k^2 s k4/(base-d k4)^2=0 -> sqrt ratio
            A=np.sqrt(w*w*kap)+1e-30*K4**.5; B=np.sqrt(k*k*s*k4)+1e-30
            dn=A*base/(B+A*k4); d=np.sqrt(d*np.minimum(np.maximum(dn,1e-12),.999999*base/k4))
        return val,d
    lo,hi=(loc+k4).max(),1.5*K4+(loc+k4).max()
    for _ in range(22):
        m=(lo+hi)/2
        if D(m)[0]<=1: hi=m
        else: lo=m
    return hi,D
if __name__=='__main__':
    prev=None;G=0
    for i in range(0,97,4):
        tau,x,k,w,k2=fields(i); st=max(1,len(x)//3000); x,k,w,k2=(f[::st] for f in (x,k,w,k2)) if (len(x)-1)%st==0 else (x,k,w,k2)
        mu,_=rate(x,k,w,k2); K=abs(k).max()
        if prev is not None: G+=(np.log(1) if 0 else 0)+ (tau-prev[0])*(mu-prev[1])/np.log(mu/prev[1]) if mu!=prev[1] else 0
        prev=(tau,mu); print(i,f'K={K:.1f} mu/K4={mu/K**4:.3f} G={G:.1f}',flush=True)
