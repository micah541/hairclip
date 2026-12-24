# [float] outer zone: smallest r0=1/W_GG(35)-1/K for the profile r(x)=r0[f sqrt(35/x)+(1-f)(sqrt X1-sqrt x)/(sqrt X1-sqrt 35)] with slope >= w x^2 k^2/slack
import sys, json, numpy as np
sys.dont_write_bytecode=True
sys.path.insert(0,'/home/claude/s1spec/step4/t1')
from polstore import load_slab
w16=np.exp(-(np.array([0,.45,.5,.7,.6,.65,.6,.15625])[1:]+np.array([0,.45,.5,.7,.6,.65,.6,.15625])[:-1])@np.diff([0,2,4,6,8,10,13,16.])/2)
for i in (2,5,10,15,20,25,31,38,47,60,80,120,180):
  SP,d=load_slab('/home/claude/s1spec/step4/t1/polished_v2/slab_%03d.pkl'%i); row=np.array([float(v.mid()) for v in SP.Yn[-1]]); n=SP.R.n; y,ell=row[:n],row[n]
  x=np.geomspace(35,1.9*ell,4000); xx=np.minimum(x,2*ell-x); k=SP.R.eval_at(y,ell,xx,0); X1=1.9*ell; den=X1**.5-35**.5
  sl=np.interp(x,[35,40,60,100,1e9],[.08,.088,.10,.11,.112])-k*k/.42*1.1; g2=w16*(16/x)**2.5*x*x*k*k; best=None
  for f in np.arange(0,.61,.05):
    r0=(g2/sl/(f*35**.5/2*x**-1.5+(1-f)*.5*x**-.5/den)).max(); best=min(best or (9,),(r0,f,x[np.argmax(g2/sl/(f*35**.5/2*x**-1.5+(1-f)*.5*x**-.5/den))]))
  print(i,'k(35) %.4f r0 %.4f f %.2f at x=%.0f -> E>=%.3f'%((k[0],)+best+(8-1/(1/8+best[0]),)),'min slack',sl.min())
