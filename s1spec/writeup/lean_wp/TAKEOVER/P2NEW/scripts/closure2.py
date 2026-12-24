# [float arithmetic, closed formulas of PROOF_v2 sections 5-7] level-0 zone cost, C4 by the ratio lemma, closing without level 3. Inputs: out/v2num.jsonl, out/resid.txt
import json,os,sys,numpy as np
H=os.path.dirname(os.path.abspath(__file__))+'/../out/'
J=[json.loads(l) for l in open(H+'v2num.jsonl')]; R=np.array([[float(v) for v in l.split()[:6]] for l in open(H+'resid.txt') if l[0]!='#'])
mx=lambda k:max(j[k] for j in J); K=[mx('K%d'%n) for n in range(5)]; KK=[mx('KK%d'%n) for n in range(4)]
sa=[max(j['sa'][n] for j in J) for n in range(3)]; sn=[max(j['sn'][n] for j in J) for n in range(3)]
KP=8.1; th=1/20; r0=3/50; nw=.27; DT=27.15-.44048   # s2: +kS forcing (nl2.py at 2x set) + zeta' term
def zone(j,B):                     # cost of all zone terms for N0=1 as function of B=|z''|
  h2=(2/(j['l']/2)+2*np.sqrt(B+nw))/j['wl']; h=np.sqrt(h2)     # cell of length l/2 (w decreasing): h^2 w(l) <= N0^2/(l/2)+2 N0 N1
  U1=B+nw; UZ=np.sqrt(2)+j['UZh']*h
  t=dict(q1=j['a1']*U1+j['a1h']*h2, q0=j['a0']+j['a0h']*h2, R=2*j['kz']*(j['k3n']+j['k3z']*UZ), R2=2*j['kpz']*UZ, e2=648*(j['e1']+j['e2']*h)**2)
  return t
def lvl4(rho,j=None):
  s3,s4,s5=sa; r5,r4,r3=rho          # M5<=D/r5+e5 g, M4<=M5/r4+e4 g, M3<=M4/r3+e3 g  (g=M2)
  e5=(r5+s3+s4+s5)*(r5+s4+s5)*(r5+s5); e4=(r4+s3+s4)*(r4+s4); e3=r3+s3
  P=lambda a,b:np.array([a,b])       # vectors (coef of D, coef of g)
  M5=P(1/r5,e5); M4=M5/r4+P(0,e4); M3=M4/r3+P(0,e3); M2=P(0,1); M1=P(0,1); D=P(1,0)
  o1,o2p,o2=mx('o1'),mx('o2p'),mx('o2'); qd=lambda a,b:np.array([[a[0]*b[0],(a[0]*b[1]+a[1]*b[0])/2],[(a[0]*b[1]+a[1]*b[0])/2,a[1]*b[1]]])
  Pl=KK[0]*M4+(3*KK[1]+2*K[0]*K[1])*M3+(3*KK[2]+4*K[1]**2+2*K[0]*K[2]+mx('qR')*2*mx('dk'))*M2+KK[3]*M1
  L=D+2*o1*M5+o2*M4
  T=o2p*qd(M5,M5)
  # -int (om v)'' v'' = -D^2 + int om'' v'^2 - int om'' v v''
  T=T+o2*qd(M4,D)+qd(L,Pl)+mx('Dd')*qd(M4,M4)+12*K[1]*K[2]*qd(M4,M3)+8*(K[2]**2+K[1]*K[3])*qd(M4,M2)+(6*K[2]*K[3]+2*K[1]*K[4])*qd(M4,M1)
  # want T <= (1-th4) D^2 + C g^2 ; th4=1/4 kept for the residual
  a=.75-T[0,0]; return (T[1,1]+T[0,1]**2/a if a>0 else np.inf),T,M5,M4
def best():
  b=(np.inf,)
  for r5 in np.geomspace(3,200,40):
    for r4 in np.geomspace(3,300,30):
      for r3 in np.geomspace(1,300,20):
        C=lvl4((r5,r4,r3))[0]
        if C<b[0]: b=(C,r5,r4,r3)
  return b
if __name__=='__main__':
  print('slabs',len(J)//2,'minbracket',min(j['bracket'] for j in J),'min km_l',min(j['km_l'] for j in J)); print('K',K,'KK',KK,'sa',sa,'sn',sn); print({k:mx(k) for k in ('o1','o2p','o2','o2in','dfar','Dd','qR','qF','dk','xk','kw','k3n','k3z','kz','kpz','a1','a0','e1','e2','c2')})
  Bs=np.geomspace(1e-3,1e3,2000); w=max((max(sum(zone(j,B).values())-.01*B*B for B in Bs),j['slab'],j['row']) for j in J); print('zone cost minus .01 B^2, max over slabs/B, in units N0^2:',w); print(' split at B=1, slab 2',zone(J[0],1.))
  # forcing by the bracket constants (h, delta_e) done in PROOF; level 0 closing
  s1,s2,s4=R[:,1].max(),R[:,2].max(),R[:,4].max(); A0=7.9e-15*1.01
  a=.02;AA=np.geomspace(1e-16,1e-9,1500)[:,None];B=np.geomspace(1e-16,1e-9,3000)
  # rate budget: r0=.06 -> .04 kept, .02 : zone+cubic .002, forcing .018 ; theta: .05 -> .025 kept, .01 zone, .001 cubic, .014 forcing
  F=np.max(s1*np.sqrt(AA*B+nw*AA**2)+(s2+3.4e-15+s1*.005)*AA-.016*AA**2-.0145*B**2); Y2=A0**2+F/.04; Y=Y2**.5; print('Phi0',F,'Y0',Y)
  C=best(); print('C4 for g^2 (g^2>=M2^2,M1^2)',C)
  g2=3.0; C4=C[0]*g2; print('C4 in (N0^2+B^2) with M^2<=%.1f(N0^2+B^2):'%g2,C4)
  _,T,M5,M4=lvl4(C[1:]); L=np.array([1,0])+2*mx('o1')*M5+mx('o2')*M4      # residual factor (D+..)
  # ½(N4²)' ≤ -.1875 N4² - .25D² + C4(..)+ s4*(L0 D+L1 g) + fb ; residual:  s4 L0 D <= .25D²+ L0² s4² ; s4 L1 g <= .5*g²*L1²/L1².. -> s4²/2+L1² g²/2
  C4t=C4+L[1]**2/2*g2; Ph=1.25*L[0]**2*s4**2+s4**2/2+(8.6e-8)**2/(4*.1); N4=np.sqrt((1.2e-9)**2+2*C4t*Y2*(1/.08+1/.05)+Ph/.04); print('L',L,'C4 total',C4t,'N4',N4,'residual part',np.sqrt(Ph/.04))
