import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from fe import *
from scipy.optimize import minimize
print('c check',[(i,round(cc(i,0),6),round((S[i,0,1]-S[i,2,1])/.15,6)) for i in (2,20,80,180)])
m=mk(); N=[0,2,4,6,8,10,13,16]
for q in (2.5,3.,3.5):
  def ob(p,full=False):
    if min(p)<0: return 9
    w=Wt(N,np.r_[0,p,q/16]); r=[]
    for i in (2,20,180): setbase(m,i,0); r.append(rate(m,w,.1,6.))
    return r if full else max(r)
  r=minimize(ob,[.5,.45,.7,.6,.6,.4],method='Nelder-Mead',options=dict(maxiter=220,xatol=2e-3,fatol=1e-4)); w=Wt(N,np.r_[0,r.x,q/16])
  print(q,np.round(r.x,3),r.fun,ob(r.x,True),'w(16),w(50),w(380)',w(np.array([16.,50,380]))[0],flush=True)
