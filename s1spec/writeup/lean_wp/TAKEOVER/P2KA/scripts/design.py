# [float] table knots: rate of the interpolated W on every slab time between two knots.
import sys; sys.path.insert(0,"/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/P2KA/scripts")
from ric import *
H=1/100; _C={}
def init():
  global xs,out; xs,out=pickle.load(open(S+'ka_jets.pkl','rb')); return out
def C(i):
  if i not in _C:
    r=coef(out[i],H,xs)[1]; _C[i]=[{k:v[::2] for k,v in f.items()} for f in r]
  return _C[i]
def rate(T,i):
  r=9.;arg=0
  for s,sl in ((0,slice(0,-1)),(1,slice(1,None))):
    N=Nmat(T[0],T[1+s],C(i)[s],0.)[sl]
    if np.linalg.eigvalsh(N[:,1:,1:])[:,0].min()<=0: return -1.,0
    v=np.linalg.solve(N[:,1:,1:],N[:,1:,0][...,None])[...,0]; t=N[:,0,0]-(N[:,0,1:]*v).sum(-1)
    if t.min()<r: r=t.min(); arg=np.argmin(t)*H
  return r,arg
def tab(i,rho,D,E):
  x,W=solve(out[i],rho,xs,H,D,Wout(E))
  if x is None: raise SystemExit('blow-up %s %s'%(i,W))
  return (W,)+tuple(-(Nmat(W,0*W,f,rho)-np.diag(D)) for f in C(i))
mix=lambda A,B,t:[(1-t)*u+t*v for u,v in zip(A,B)]
def bestt(A,B,i,g=np.arange(0,1.001,.05)):
  return max((rate(mix(A,B,t),i)+(t,) for t in g),key=lambda z:z[0])
#        slab,node  rho    D                       E
KN=[((2,0),.072,[0,1e-2,1e-2,5e-3],6.46),((5,8),.072,[0,1e-2,1e-2,5e-3],6.23),((10,8),.072,[0,1e-2,1e-2,5e-3],5.89),((15,8),.072,[0,1e-2,1e-2,5e-3],5.44),((20,8),.072,[0,1e-2,1e-2,5e-3],5.03),((25,8),.07,[0,8e-3,8e-3,5e-3],4.56),((31,8),.07,[0,8e-3,8e-3,5e-3],3.98),((38,8),.068,[0,6e-3,6e-3,5e-3],3.32),
 ((47,8),.067,[0,5e-3,5e-3,5e-3],2.46),((60,8),.066,[0,3e-3,4e-3,5e-3],1.43),((80,8),.065,[0,2e-3,2e-3,5e-3],.57),((180,8),.064,[0,1e-3,2e-3,2e-3],.15)]
if __name__=='__main__':
  init(); TT=[]
  for k in KN: TT.append(tab(k[0],k[1],np.array(k[2]),k[3])); print(k,'Wbb0 %.4f  maxW %.2f'%(TT[-1][0][0][1,1],abs(TT[-1][0]).max()),flush=True)
  key=sorted(out,key=lambda i:out[i]['tau'])
  for n in range(len(KN)-1):
    a,b=KN[n][0],KN[n+1][0]; L=[i for i in key if a<=i<=b and i[1]!=4]; L=L[::max(1,len(L)//6)]
    print(a,b,' '.join('%d:%.4f@%.1f(t%.2f)'%(i[0],*bestt(TT[n],TT[n+1],i)) for i in L),flush=True)
