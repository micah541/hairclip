"""third route: S1 profile by piecewise Chebyshev collocation (double precision, Newton), no shared code with INDEP_CHECK.
k'=m, m'=p/4, p'=-k q, q'=1+k p; m(0)=q(0)=0; k(X)=m(X)=0 at X=90.  Non-rigorous, accuracy ~1e-12."""
import numpy as np
from numpy.polynomial import chebyshev as Ch
N=16; X=90.0; H=0.25; nc=int(X/H)
xc=-np.cos(np.pi*np.arange(N+1)/N)          # nodes ascending
V=Ch.chebvander(xc,N); D=np.array([Ch.chebval(xc,Ch.chebder(np.eye(N+1)[i])) for i in range(N+1)]).T@np.linalg.inv(V)*2/H
def solve():
    from scipy.sparse import lil_matrix,csc_matrix
    from scipy.sparse.linalg import spsolve
    from scipy.integrate import solve_ivp
    M=N+1; n=4*M*nc; xs=(np.arange(nc)[:,None]+(xc+1)/2)*H; xs=xs.ravel()
    F=lambda x,y:[y[1],y[2]/4,-y[0]*y[3],1+y[0]*y[2]]
    s=solve_ivp(F,(0,9),[1.539820638,0,-2.500806277,0],rtol=1e-12,atol=1e-13,dense_output=True)
    Y=np.zeros((4,len(xs))); i=xs<=8; Y[:,i]=s.sol(xs[i]); Y[3,~i]=xs[~i]-2.2490776511
    I=lambda c,j:c*M*nc+j
    for it in range(20):
        A=lil_matrix((n,n)); r=np.zeros(n); k,m,p,q=Y; row=0; rows=[];cols=[];vals=[]
        def add(i,j,v): rows.append(i);cols.append(j);vals.append(v)
        for e in range(nc):
            for c in range(4):
                for a in range(M):
                    j=e*M+a; ii=I(c,j)
                    if a==0 and e>0: add(ii,I(c,j),1);add(ii,I(c,j-1),-1);r[ii]=Y[c,j]-Y[c,j-1];continue
                    if a==0 and e==0:
                        if c in(1,3): add(ii,I(c,0),1); r[ii]=Y[c,0]
                        else: c2=c//2; add(ii,I(c2,nc*M-1),1); r[ii]=Y[c2,nc*M-1]       # k(X)=m(X)=0
                        continue
                    for b in range(M): add(ii,I(c,e*M+b),D[a,b])
                    d=D[a]@Y[c,e*M:e*M+M]
                    if c==0: add(ii,I(1,j),-1); r[ii]=d-m[j]
                    if c==1: add(ii,I(2,j),-.25); r[ii]=d-p[j]/4
                    if c==2: add(ii,I(0,j),q[j]);add(ii,I(3,j),k[j]); r[ii]=d+k[j]*q[j]
                    if c==3: add(ii,I(0,j),-p[j]);add(ii,I(2,j),-k[j]); r[ii]=d-1-k[j]*p[j]
        A=csc_matrix((vals,(rows,cols)),shape=(n,n)); dY=spsolve(A,r).reshape(4,-1); Y-=dY
        print('newton',it,abs(dY).max(),flush=True)
        if abs(dY).max()<3e-13: break
    return Y.reshape(4,nc,M)
if __name__=='__main__':
    import sys; Y=solve(); np.save(sys.argv[1],Y); k,m,p,q=Y
    print('k0 %.14f D %.14f sigma_tip %.13f'%(k[0,0],-p[0,0],q[-1,-1]-X))
