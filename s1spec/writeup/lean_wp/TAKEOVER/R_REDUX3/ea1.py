"""own float evaluation of hd_EA1 (HdTab): cells 1/64 (and 1/256) on [16.25,57], sup over cell samples and the whole BoxF, closed cells touching 26 use 1/2"""
import os,sys; os.chdir('R_REDUX2'); exec(open('lib.py').read()); 
def run(h,ns=5):
    t=np.arange(16.25,57+h/2,h); n=len(t)-1; a=t[:-1]; X=(a[:,None]+h*np.linspace(0,1,ns)).ravel()
    k,m,p,q=km(X); th_=theta(X); ct,st=np.cos(th_),np.sin(th_); P=[psi3(X,d) for d in range(3)]; H=[h2(X,d) for d in range(3)]
    o0=np.repeat(np.where(t[1:]>=26,.5,.02),ns); M=np.zeros(len(X))
    for al in np.linspace(-2.5e-4,2.5e-4,5):
        u=[al*P[j]+al*al*H[j] for j in range(3)]
        for s0 in(-1,0,1):
            for s1 in(-1,0,1):
                U0,U1=u[0]+o0*s0,u[1]+.02*s1; D1,D2=1-k*U0,1-k*u[0]; c=(m*U0+k*U1)/D1+(m*u[0]+k*u[1])/D2
                A=(u[2]*q*k+u[1]*(1+k*p)*k+u[1]*q*m+u[1]*q*k*c)/(D1*D2); B=(u[2]*ct*k-u[1]*k*k*st+u[1]*ct*m+u[1]*k*ct*c)/(D1*D2); M=np.maximum(M,A*A+B*B)
    M=M.reshape(n,ns).max(1); gx=np.linspace(16.25,57,int(round(40.75/h))*64+1); W=wW(gx); dx=gx[1]-gx[0]
    cW=np.concatenate([[0],np.cumsum((W[1:]+W[:-1])/2*dx)])[::64]; iW=1/W; Ph=np.concatenate([[0],np.cumsum((iW[1:]+iW[:-1])/2*dx)])[::64]; I=np.diff(cW)
    print('h',h,'hEA1 %.6e HEA1 %.6e'%((M*I).sum()**.5,(M*I*Ph[1:]).sum()**.5),'lit 7.981336e-12 1.302803e-9','lower (Phi left) %.6e'%(M*I*Ph[:-1]).sum()**.5); return t,M,I,Ph
for h in(1/64,1/256): r=run(h)
t,M,I,Ph=r; c=(M*I*Ph[1:]).cumsum(); print('H^2 share up to x=20,23,26,30,40:',[round(float(c[np.searchsorted(t,z)-1]/c[-1]),4) for z in(20,23,26,30,40)])
g=[16.25,18,20,23,26,30,35,45]; print('EA1 at',g,[float(M[min(np.searchsorted(t,z),len(M)-1)]**.5) for z in g]); print('k',km(np.array(g))[0],'W',wW(np.array(g)))
