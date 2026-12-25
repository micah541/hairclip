import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import time; from common import *
import slabc as SC, resource
t0=time.time()
for i in (2,90,180):
  t0=time.time(); B=base(i); t1=time.time()
  rad=max(float(v.rad()) for r in B.Yn for v in r); nd=BM.radau_nodes(8)
  st=st0(); 
  for e in range(B.N):
    A=SC.std_element(B,e,st); st=nxt(A)
  t2=time.time()
  m=arb('0.3'); r=A['rt']
  print(i,'load',t1-t0,'elements',t2-t1,'N',B.N,'P',B.P,'maxrad Yn',rad,'deg t,s of rt',r.tdeg(),r.sdeg(),'xk outer',float(B.x[41](m).mid()),'ell',B.ell(m).str(20),'tau0',B.tau0,'dt',B.dt,'rt(l) rad',st['rte'](m).str(10),'Q',st['Qe'](m).str(10),resource.getrusage(resource.RUSAGE_SELF).ru_maxrss//1024,'MB')
  print([c.str(5) for c in st['rte'].coeffs()][:21])
import sys; sys.path.insert(0,'/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/STEP4_RECHECK')
import mybase as MB
L=MB.lagr(); d=MB.fmpq_poly.legendre_p if 0 else None
# are the rational nodes inside mybase's certified balls of the Radau roots?
import inspect
a,b=MB.fmpq_poly([1]),MB.fmpq_poly([0,1]); P=[a,b]
for k in range(1,8): P.append((P[-1]*MB.fmpq_poly([0,2*k+1])-P[-2]*k)*fmpq(1,k+1))
dl=P[8]-P[7]
print('Radau poly at the rational nodes:',[float(abs(arb(dl(2*v-1))).upper()) for v in nd])
