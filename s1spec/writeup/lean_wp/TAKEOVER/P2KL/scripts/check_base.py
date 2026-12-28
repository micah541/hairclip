"""point check (not a certificate): curvature and derivatives 0..4 of the Lean formula (P2K/Spline.lean `ec` parsed from the file, `el`; P2K/Base.lean x, H, v transcribed) against t6/base.py,
 all elements of slabs 2, 90, 180, at s = -1, .3, 1."""
import sys,re; sys.dont_write_bytecode=True
import json,numpy as np
S4='/home/claude/s1spec/step4/'; sys.path[:0]=[S4+'t6',S4+'t1']
from base import SlabBase
from math import factorial
from flint import arb,arb_poly,fmpq
from fractions import Fraction
L=open('/mnt/c/Users/micahw/hairclip/lean/CWFlow/Hairclip/P2K/Spline.lean').read(); b=re.search(r'def ec .*?\n(.*?)\n  \| _ => 0',L,re.S).group(1)
EX=[re.sub(r'([ab]) (\d)',r'\1[\2]',t.split('=>')[1].replace('\n',' ')).strip() for t in re.split(r'\n  \| (?=\d)','\n'+b)[1:]]; assert len(EX)==12
EC=lambda a,b,p,q:[eval(t,{},dict(a=a,b=b,p=p,q=q)) for t in EX]
XT=[float.fromhex(v) for v in json.load(open(S4+'p2/out_v42/tip_knots.json'))['xtip']]
w=0; wx=0; cnt=0
for i in (2,90,180):
  B=SlabBase(i,D=20,poldir=S4+'t1/polished_v2'); m=B.mesh; m.xtip=np.array(XT); B._mesh_tms(); B._scalars(); R=B.R; nrm=[arb(fmpq(v.numerator,v.denominator)) for v in B.nrm]; n=B.n
  for s in (arb(-1),arb('0.3'),arb(1)):
    l=B.Y[n](s); nC=len(m.C); last=40+nC; assert last+1==B.N
    x=[arb(XT[j]) if j<=40 else 40*(1+arb(float(m.C[j-41]))*l**3)**(arb(1)/3) if j<=40+nC else l for j in range(last+2)]
    h=[x[e+1]-x[e] for e in range(last+1)]; H=[h[0] if j==0 else h[last] if j==last+1 else (h[j-1]*h[j]).sqrt() for j in range(last+2)]
    def v(j,mm):
      if j in(0,last+1) and mm in(1,3): return arb(0)
      if j==0 and mm==0: return arb(1.5398206378719341)
      return B.Y[R.nidx[j,mm]](s)/nrm[mm]/H[j]**mm
    for e in range(last+1):
      q0=B.Y[R.bidx[e,0]](s)/nrm[10]; q1=B.Y[R.bidx[e,1]](s)/nrm[11]     # bubbles: Leg_0 = 1, Leg_1 = 2u - 1
      c=arb_poly(EC([h[e]**k*v(e,k) for k in range(5)],[h[e]**k*v(e+1,k) for k in range(5)],q0-q1,2*q1))
      d,_=B.local_coeffs(e); P=sum((B.Ns[q]*dq(s) for q,dq in enumerate(d)),arb_poly([0]))
      wx=max(wx,float(abs(B.x[e](s)-x[e]).upper()/x[e+1].lower()))
      for j in range(5):
        for u in ('0','0.37','1'):
          U=arb(u); w=max(w,float(abs(c(U)-P(2*U-1)).upper())); cnt+=1
        c=c.derivative(); P=P.derivative()*2
print('values compared',cnt,'max |difference| of d^j/du^j',w,'max relative knot difference',wx)
