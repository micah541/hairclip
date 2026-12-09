import json, numpy as np
from fractions import Fraction
f={k:float(Fraction(v)) for k,v in json.load(open('fsl.json')).items()}
P=np.poly1d([-20,70,-84,35,0,0,0,0])
def zf(i):
    Pi=P.deriv(i) if i else P
    return lambda X: Pi((60-X)/3)*(-1/3)**i
z=[zf(i) for i in range(5)]
dps=lambda X: X/3*(1+X**2)**(-1/3)
p2=lambda X: (1+X**2)**(-1/3)/3 - 2*X**2/9*(1+X**2)**(-4/3)
X=np.linspace(57,60,200001)[1:-1]
zz=[g(X)*np.ones_like(X) for g in z]; d=dps(X); psi2W=d**2-p2(X)
q=X-2.2491; cc=q/4; k2=0.0
out={}
for i in (1,2,3,4): out['z%d'%i]=np.abs(zz[i]).max()
cd=[zz[4]-2*d*zz[3]+psi2W*zz[2], 4*zz[3]-6*d*zz[2]+2*psi2W*zz[1], 6*zz[2]-6*d*zz[1]+psi2W*zz[0], 4*zz[1]-2*d*zz[0]]
for i in range(4): out['fa%d'%i]=np.abs(cd[i]).max()
out['kap2']=np.abs(2*zz[0]*zz[1]-d*zz[0]**2).max()
cb=f['cbar']; c1=f['c1bar']; G={'G20':0,'G21':0,'G10':0,'G00':-1e9}; X0=0
for J in (1-cb,1+cb):
  G['G21']=max(G['G21'],np.abs(-4*zz[0]*zz[1]*J).max())
  for Jp in (-c1,c1):
    G['G20']=max(G['G20'],np.abs(J*(2*zz[0]*zz[2]-4*zz[1]**2+4*d*zz[0]*zz[1])-zz[0]*zz[1]*Jp).max())
    G['G10']=max(G['G10'],np.abs(4*zz[0]*zz[3]*J+3*zz[0]*zz[2]*Jp).max())
    for sg in (-1,1):
      Ce=cc-sg*1e-6*(np.abs(q)+1)
      G['G00']=max(G['G00'],(zz[0]*zz[4]*J+zz[0]*zz[3]*Jp+zz[0]*zz[1]*Ce).max())
      X0=max(X0,((1+cb)*np.abs(zz[4])+np.abs(Ce*zz[1])).max())
out.update(G); out['X0lin']=X0
for k,v in out.items(): print('%-6s grid %.12g lit %.12g ratio %.9f'%(k,v,f[k],v/f[k]))
