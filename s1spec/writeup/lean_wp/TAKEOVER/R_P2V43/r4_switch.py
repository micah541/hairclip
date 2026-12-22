"""Own recomputation of Lambda_e(tau_a), F_j(tau_a) from the per-cell bounds of switch_s2.json, with the FLATTENED weight W_inf (float)."""
import json,numpy as np
s=json.load(open('/home/claude/s1spec/step4/p2/out/switch_s2.json')); c=s['cells_mod']; ell=s['raw']['meta']['ell']; T0=2.2490776515
P=np.polynomial.Polynomial([0,0,0,0,0,21/4,-49/8,15/8]).integ(); Phi=lambda u:u-P(np.clip(2*u-1,0,1))/2
S=np.polynomial.Polynomial([0,0,0,0,35,-84,70,-20]); d=[S,S.deriv(),S.deriv(2)]
def cut(x,a,w,m): u=(x-a)/w; return np.where((u<0)|(u>1),1.*(u>1)*(m==0),d[m](np.clip(u,0,1)))/w**m
A=B=V0=V2=V0f=V2f=0; F=np.zeros(4); F2=np.zeros(4)
for r in c:
    a,b=r['x']; E=r['E']; n=8; t=np.linspace(a,b,n+1); t=(t[1:]+t[:-1])/2; h=(b-a)/n
    ch=[(m==0)-cut(t,28.25-0+0*t,6,m) if False else (m==0)-cut(t,29+T0,3,m) for m in range(3)]; ze=[cut(t,10.25,6,m) for m in range(3)]; rh=np.exp(-(1+t*t)**(2/3)/4)
    A+=(h*rh*(abs(ch[0])*E[0])**2).sum(); B+=(h*rh*(abs(ch[0])*E[2]+2*abs(ch[1])*E[1]+abs(ch[2])*E[0])**2).sum()
    v0=ze[0]*E[1]; v2=ze[0]*E[3]+2*ze[1]*E[2]+abs(ze[2])*E[1]
    W=(1+t*t)**-2.; Wf=(1+(ell*Phi(t/ell))**2)**-2.
    V0+=(h*W*v0**2).sum(); V2+=(h*W*v2**2).sum(); V0f+=(h*Wf*v0**2).sum(); V2f+=(h*Wf*v2**2).sum()
    y=t-T0; Yf=ell*Phi(np.maximum(y,1e-9)/(ell-T0))*(ell-T0)/ell
    if b>14: 
        yy=np.maximum(y,1e-9); g=.5*(y>14)*np.clip((y-14)/8,0,1)**0
        et=cut(y,14,8,0)
        for j in range(4): F2[j]+=(h*112*et**2*yy**(2*j-2.)*np.array(E[j+1])**2).sum() if j<1 else (h*28*et**2*yy**(2*j-2.)*E[j+1]**2).sum()
L=lambda a,b:(A+1e-5*B+.036*(a+3e-5*b))**.5
print('own A',A**.5,'B',B**.5,'V0,V2 unflat',V0**.5,V2**.5,'flat',V0f**.5,V2f**.5); print('Y unflat',L(V0,V2),'flat',L(V0f,V2f),'typed limit 6.21e-13; script',s['modulated']['Y_raw'],s['modulated']['A'],s['modulated']['B'],s['modulated']['V0'],s['modulated']['V2'])
print('F own (28 eta^2 y^(2j-2))',F2,'script',s['modulated']['F_raw'],'typed F0 4e-23,3e-22,5e-19,3.4e-15')
c2=json.load(open('/home/claude/s1spec/step4/p2/v43/out/clam_wide_0.json')); print('clam: K',c2['K'],'C_L',c2['C_Lambda'],'tail',c2['tail_t'],'base',c2['sqrtLam_base_Wp'],'-> error-factor allowed before 5e-8:',(5e-8-c2['sqrtLam_base_Wp'])/(c2['C_Lambda']*1e-12))
