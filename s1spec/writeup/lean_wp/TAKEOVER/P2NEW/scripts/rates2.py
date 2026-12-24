# [float] final weight, all slabs, start/mid/end: worst rate; second line with u'' reserve 1/2 for x>=40 (used for the cut-off terms)
import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from fe import *
m=mk(h=.5); w=Wt([0,2,4,6,8,10,13,16],[0,.45,.5,.7,.6,.65,.6,5/32]); W=w(m.x)[0]; U2=m.B[2]; ex=np.where(m.x>=40,.45,0.)*W*m.wq
print('min ell',S[2:,:,0].min(),'at slab',2+S[2:,:,0].min(1).argmin(),'; c range',min(cc(i,j) for i in range(2,181) for j in range(3)),max(cc(i,j) for i in range(2,181) for j in range(3)))
E=(U2*ex[:,None]).T@U2; r=[]
for i in range(2,181):
  for j in (0,1,2):
    setbase(m,i,j); F,G,D,C,n=mats(m,w); f=lambda M:eigh(M,G,eigvals_only=True,subset_by_index=[len(G)-1]*2)[0]
    A=F+.05*D-8*np.outer(C,C); r.append((f(A),f(A+E) if j==1 else -9,n,i,j))
r=np.array(r)
b=r[r[:,0].argmax()]; print('worst rate theta=1/20: %.4f at slab %d.%d'%(-b[0],b[3],b[4]))
print('worst rate with reserve 1/2 beyond x=40 (mid times): %.4f'%(-r[:,1].max()),' n2 range %.3f %.3f'%(r[:,2].min(),r[:,2].max()))
for q in range(0,len(r),60): print(' slab %d.%d rate %.4f'%(r[q,3],r[q,4],-r[q,0]))
