"""Embeddedness of the early curve: half curve must stay strictly on one side of the axis (|y|>0 inside) and not cross itself. [float]
 usage embed.py TAG"""
import sys,pickle,numpy as np,cdf
tag=sys.argv[1]; p,l0,E=pickle.load(open(cdf.SCR+tag+'_early.pkl','rb')); cdf.l0=l0; out=[]; Sp=None
for t,c,y,br in E:
    if Sp is None or len(br)!=len(Sp.br): Sp=cdf.Space(br,p)
    S=Sp; mu=y[0]/l0; k=S.ev(c,0)[0]; h=S.h*mu; loc=(k@S.PI.T)*h[:,None]; th=np.r_[0,np.cumsum((k*S.w).sum(1)*mu)]; ph=th[:-1,None]+loc
    cx=np.sin(ph);cy=-np.cos(ph);W=S.w*mu; X=y[1]+(cx@S.PI.T)*h[:,None]+np.r_[0,np.cumsum((cx*W).sum(1))][:-1,None]; Y=(cy@S.PI.T)*h[:,None]+np.r_[0,np.cumsum((cy*W).sum(1))][:-1,None]
    s=(S.x*mu).ravel(); X=X.ravel();Y=Y.ravel();ph=ph.ravel(); 
    # interior extrema of y (cos ph =0): refine linearly in angle
    g=np.cos(ph); i=np.where(g[:-1]*g[1:]<0)[0]; w=g[i]/(g[i]-g[i+1]); ym=Y[i]+ (Y[i+1]-Y[i])*w; 
    # quadratic correction: y extreme between points = Hermite max
    d=s[i+1]-s[i]; m0=-g[i];m1=-g[i+1]; H=lambda u:(2*u**3-3*u**2+1)*Y[i]+(u**3-2*u**2+u)*d*m0+(-2*u**3+3*u**2)*Y[i+1]+(u**3-u**2)*d*m1
    out.append((t,s[i],H(w),X[i],Y,X,s))
sg=np.sign(np.median(out[0][4]))
# slot gap: smallest interior extremum of sg*y with s>0.5
G=[]
for t,si,ym,xi,Y,X,s in out:
    m=(si>0.3)&(si<s[-1]-0.3); j=np.argmin(sg*ym[m]); G.append((t,(sg*ym[m])[j],si[m][j],xi[m][j]))
G=np.array(G); print('t, min interior extremum of |y| (half gap), s, x'); print(G[:3]); i=np.where(G[:,1]<=0)[0]
if len(i):
    i=i[0]; from scipy.interpolate import PchipInterpolator,CubicSpline; import scipy.optimize as so
    a,b=max(0,i-4),i+4; f=CubicSpline(G[a:b,0],G[a:b,1]); r=so.brentq(f,G[i-1,0],G[i,0]); print('first axis contact at t =',r,'s=',G[i,2],'x=',G[i,3],' (label 0.001+t =',r+0.001,')')
else: print('no contact up to',G[-1])
# self-crossing of the half curve itself before that time (coarse polygon test)
def cross(X,Y):
    n=len(X); P=np.c_[X,Y]; d=np.diff(P,axis=0); c=0
    for a in range(0,n-1):
        b=np.arange(a+2,n-1); 
        if len(b)==0: break
        r=d[a]; q=P[b]-P[a]; s=d[b]; den=r[0]*s[:,1]-r[1]*s[:,0]
        with np.errstate(all='ignore'): t=(q[:,0]*s[:,1]-q[:,1]*s[:,0])/den; u=(q[:,0]*r[1]-q[:,1]*r[0])/den
        c+=int(((t>=0)&(t<=1)&(u>=0)&(u<=1)).sum())
    return c
for j in sorted(set([0,max(0,i-1) if len(np.atleast_1d(i)) else 0, len(out)-1])):
    t,_,_,_,Y,X,s=out[j]; print('t',t,'half-curve self crossings (polygon)',cross(X[::5],Y[::5]))
