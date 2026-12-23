import sys;sys.path.insert(0,'.')
from coer2 import *
fixed()
def Aof(SL,t):
    K,cs,bs=SL.at(t,1e-9); CU=Curve([k[0] for k in K]); G=[];M=np.zeros((3,3));W=[];VV=[]
    for i,S in enumerate(SUB):
        cap(N+1);g=CU.ser(i,0);sh=g['sh'];ih=1/(XT[S.e+1]-XT[S.e]);k2=K[S.e][0].derivative().derivative()*ih*ih
        V=cs[0]*g['p']+bs[0]*g['n']-ser(sh(k2)); F=S.F[0]
        ev=lambda z:np.array([fl(arb_poly(z.coeffs()[:N])(t_)) for t_ in S.t]);w=np.array([fl(x) for x in S.w])
        gv=np.array([ev(F['echi']*v) for v in (g['p'],g['n'],V)]);f=np.array([ev(z) for z in F['f']]);M+=(gv*w)@f.T;G.append(gv);W.append(w)
    G=np.hstack(G);W=np.hstack(W);return np.linalg.inv(M)@G,W,M,G     # A_j=sum g_i Minv[j,i]

for sl in (2,41,100,180):
    SL=Slab(sl);R=[Aof(SL,t) for t in (0,.3,-.3)];W=R[0][1];nn=lambda v:np.sqrt((W*v*v).sum(-1))
    ok,i=run(SL,0.,.3,.05); print(sl,ok,'true',np.maximum(nn(R[1][0]-R[0][0]),nn(R[2][0]-R[0][0])),'encl',i['dA'],i.get('eP'),flush=True)
