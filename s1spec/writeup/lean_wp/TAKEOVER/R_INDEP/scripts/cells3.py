"""float maximisation of (totS+F0)/lyap on the march cells / anchor and of hPart/hi on the HJW boxes: lower bounds of the true sup (Lean text via leanx, evaluated in floats). argv: scripts dir"""
import sys,math; sys.path.insert(0,sys.argv[1])
import leanx,numpy as np
from leanx import Rec,Fr
from scipy.optimize import minimize
FL=['EIS/ConstS.lean','EIS/ConstT.lean','EIS/Const.lean','EIS/Defs.lean','EIS/Expr.lean','EIS/DerivedSups.lean','E02S/Const.lean','E02S/Defs.lean','E02S/Expr.lean','Cells/Defs.lean','Cells/Table.lean','Cells/TotS.lean','HJW/Defs.lean','HJWN/Defs.lean']
L=leanx.Lean().load(*FL)
E=leanx.Ev(L,float,{'phi':lambda x:(1+x*x)**(2/3)/4,'Real.exp':math.exp},lambda x:math.sqrt(x),max,min,abs,None,lambda a,b:float(a)**float(b))
NS='CWFlow.Hairclip.'; e,m,ei=[float(E[NS+'Cells.'+z]) for z in('epsQ','muQ','epsIQ')]; tot=E[NS+'Cells.totS']; hP=E[NS+'HJW.hPart']
def st(z,Ly):
    y=np.abs(z[:4])+1e-300; r=math.sqrt(Ly/(y[0]**2+e*y[1]**2+m*(y[2]**2+ei*y[3]**2))); y=y*r; s=math.sqrt(Ly/1e-15)
    return Rec(A=float(y[0]),B=float(y[1]),D4=abs(float(z[4]))*3e-7*s,V0=float(y[2]),V2=float(y[3]),V4=abs(float(z[5]))*3e-7*s)
rng=np.random.default_rng(1)
def mx(f,n=4):
    b=-1e9
    for _ in range(n):
        z0=np.abs(rng.normal(size=6))*np.array([1,e**-.5,m**-.5,(m*ei)**-.5,1,1]); s=z0.copy(); r=None
        for k in range(3): r=minimize(lambda u:-f(u*s),z0/s,method='Nelder-Mead',options=dict(maxiter=2500,maxfev=2500,xatol=1e-7,fatol=1e-9)); z0=r.x*s; s=np.maximum(np.abs(z0),1e-3*s)
        b=max(b,-r.fun)
    return b
T=E[NS+'Cells.A15.table']; F0=float(T.F0)
for i in (0,5,len(T.steps)-1):
    c=T.steps[i].cell; v=max(mx(lambda z:(tot(float(c.aup),st(z,Ly))+F0)/Ly) for Ly in(float(c.lo),float(c.hi))); print('A15 march',i,'float max %.6e  U %.6e  U-max %.2e'%(v,float(c.U),float(c.U)-v),flush=True)
t=T.tail; v=mx(lambda z:tot(float(t.astar),st(z,float(t.hi)))/float(t.hi)); print('A15 anchor %.6e  Us %.6e  diff %.2e'%(v,float(t.Us),float(t.Us)-v),flush=True)
for n in('U','T'):
    c=E[NS+f'HJWN.cell{n}Q']; hi=float(c.hi); v=mx(lambda z:hP(float(c.aup),st(z,hi))/hi); print('HJW',n,'float max hPart/hi %.6e  r1 %.6e diff %.2e'%(v,float(c.r1),float(c.r1)-v),flush=True)
