"""second transcription of the Lean matrix P2.Nm (Hairclip/P2/Coer.lean) with M = W4, dM = dW4 (P2K/Defs.lean), weight rW, phW, ph1W (P2K/Weight.lean, H as hinges, exact primitive),
 matrix products as in Lean, data parsed from the Lean files, against the polynomial entries used by cert_lean.py, at points; and OutCert's alpha.  (consistency check of the program, not a certificate)"""
import sys; sys.path[:0]=["/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/P2KA/scripts","/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/P2KL/scripts"]
from cert import *
import cert, leandata as LD, random, re
from flint import arb_mat
cert.TB[:]=[dict(t,slab=0) for t in LD.tables()]; PC=LD.pieces(); q=lambda a,b=1:arb(fmpq(a,b)); random.seed(1)
W=LD.rd('Weight.lean'); C=[(0,q(9,40))]+[(int(a),q(-int(n),int(d)) if s=='-' else q(int(n),int(d))) for s,n,d,a in re.findall(r'([+-]) (\d+) / (\d+) \* hg (\d+) x',W.split('def Hw (x')[1].split('\n')[0])]
C1=[(0,q(9,40))]+[(int(a),q(-int(n),int(d)) if s=='-' else q(int(n),int(d))) for s,n,d,a in re.findall(r'([+-]) (\d+) / (\d+) \* hg1 (\d+) x',W.split('def Hw1 (x')[1].split('\n')[0])]
assert len(C)==7 and len(C1)==7
def weight(x): # x fmpq
  X=arb(x)
  if x<16: H=sum((c*arb(x-a) for a,c in C if x>=a),arb(0)); return -H,-sum((c for a,c in C1 if x>=a),arb(0)),(-sum((c*arb(x-a)**2/2 for a,c in C if x>=a),arb(0))/2).exp()
  I=sum((c*q(16-a)**2/2 for a,c in C),arb(0)); return -q(5,2)/X,q(5,2)/X**2,((-I-q(5,2)*(X/16).log())/2).exp()
eIx=lambda i,j:max(i,j)*(max(i,j)+1)//2+min(i,j)
def tabw(R,n,e,x):
  Y=lambda m:q(R['Y'][m][e],2**30); c=[q(v,2**30) for v in R['C'][n][e]]; t=2*x-n
  p=c[0]+t*(c[1]+t*(c[2]+t*(c[3]+t*c[4]))); d=c[1]+t*(2*c[2]+t*(3*c[3]+t*(4*c[4])))
  return (1-t)*Y(n)+t*Y(n+1)+t*(1-t)*p, 2*(Y(n+1)-Y(n)+(1-2*t)*p+t*(1-t)*d)
mx=arb(0); cn=0
for i in (2,17,50,80,121,180):
  s=Slab(i); p=random.choice([p for p in PC if p[0]==i]); s.k=p[3]; tc=fmpq(p[1]+p[2],2048); tb=arb(tc); cc=s.T.c(tb); Q=arb(0); tq=q(p[4],64)
  for lo,hi in BR:
    c=cell((lo,hi)); N,Q1=s.matrix(c,tb,tq,cc,Q,q(3,50)); x=c.m
    k=arb_poly([u(tb) for u in s.kap(c)]); kk=[]; v=k
    for _ in range(4): kk.append(v(arb(0))); v=v.derivative()
    k1=k.derivative(); QI=(k1*k1).integral(); Qx=Q+QI(arb(0))-QI(-c.r); xf=(fmpq(int(lo*2**20),2**20)+fmpq(int(hi*2**20),2**20))/2
    if lo*2**20==int(lo*2**20) and hi*2**20==int(hi*2**20):
      ph,ph1,r=weight(xf); n=int(lo*2+1e-9); A_,B_=TB[p[3]],TB[p[3]+1]
      mt=[[tuple((1-tq)*a+tq*b for a,b in zip(tabw(A_,n,eIx(a1,b1),x),tabw(B_,n,eIx(a1,b1),x))) for b1 in range(4)] for a1 in range(4)]
      M=arb_mat([[u[0] for u in row] for row in mt]); D=arb_mat([[u[1] for u in row] for row in mt])
      A=arb_mat([[ph/2,1,0,0],[0,ph/2,0,0],[kk[3],0,ph/2,0],[r*(x*kk[0]),0,0,0]]); Z=arb_mat(4,4)
      Z[0,0]=-(cc-kk[1]**2)/2-ph*(cc*x-Qx)/2+2*kk[0]*kk[2]-q(3,50); Z[0,2]=Z[2,0]=-kk[0]
      sg=[M[0,1]+(ph**2+ph1+kk[0]**2)/2,M[1,1]+ph,M[2,1],M[3,1]]
      L=D+(A.transpose()*M+M*A)+Z-arb_mat([[a*b for b in sg] for a in sg])*(1/(1-q(1,20)))
      for a in range(4):
        for b in range(4): d=L[a,b]-N[max(a,b),min(a,b)](arb(0)); assert d.contains(0) and d.rad()<1e-6,(i,x,a,b,d); mx=mx.max(abs(d).upper()); cn+=1
    Q=Q1
print('Lean transcription = matrix of cert_lean.py at',cn,'entries, max |difference| <=',mx.str(3)); assert cn>4000
