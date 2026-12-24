import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from fe import *
m=mk(); N=[0,2,4,6,8,10,13,16]; q=2.5
C=[[.47,.47,.72,.57,.64,.9],[.45,.5,.7,.6,.6,.75],[.45,.5,.7,.6,.65,.6]]
for p in C:
  w=Wt(N,np.r_[0,p,q/16])
  for i in (2,20,180):
    setbase(m,i,0); print(p,i,'n2=%.3f'%mats(m,w)[4],[(th,kk,round(rate(m,w,th,kk),4)) for th,kk in ((.1,4),(.1,8),(.1,16),(.05,8),(.02,8),(0,8))],flush=True)
w=Wt(N,np.r_[0,C[0],q/16]); r=[]
for i in range(2,181):
  for j in (0,1,2): setbase(m,i,j); r.append((rate(m,w,.1,8.),rate(m,w,.05,8.),mats(m,w)[4],i,j))
r=np.array(r); np.save(SC+'rates.npy',r); print('ALL slabs 2..180, start/mid/end: worst rate th=.1',r[r[:,0].argmax()],'th=.05',r[r[:,1].argmax()],'n2 max',r[:,2].max(),r[:,2].min())
print(r[::45].round(4))
