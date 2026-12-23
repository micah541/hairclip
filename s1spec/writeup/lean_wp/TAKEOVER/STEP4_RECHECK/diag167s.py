import sys,time; sys.path.insert(0,'.')
from coer2 import *
fixed(); SL=Slab(167); cI=.05302569
for tc,hw,c in ((-.3682,1e-9,cI),(-.3682,1e-9,.06),(-.3682,1e-9,.065),(-.3682,1e-9,.069),(-.3682,1e-9,.0755),(-.3682,1.2e-3,cI),(-.3682,1e-2,cI),(-.3682,.05,cI),(.3,.2,cI),(0.,1.0,cI)):
    t=time.time(); ok,i=run(SL,tc,hw,c); print(tc,hw,c,ok,i.get('why'),{k:i.get(k) for k in('lam','left','eP','mu0','mu1')},round(time.time()-t,1),flush=True)
