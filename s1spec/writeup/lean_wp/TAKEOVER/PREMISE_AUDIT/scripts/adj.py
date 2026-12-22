"""Own adjoint solution F: L^T w = lamt w decaying at +inf, F = w/rho, F'(0)=F'''(0)=0 up to the double-rounding of lamt; f3 = chi F - a eta1 - b eta3."""
from lib import *
LAMT=arb(fmpq(-576805778605229,2**51)); N=60
def segser(i): return [[a for a in c[:N+4]] for c in SEG[i]]
def mul(a,b,n): return [sum((a[j]*b[i-j] for j in range(i+1)),arb(0)).mid() for i in range(n)]
AB=[]
def ab(i):
    k,m,p,q,th=segser(i); n=N
    kk=mul(k,k,n); km=mul(k,m,n); mm=mul(m,m,n); kp=mul(k,p,n)
    return kk,[5*km[j]+q[j]/4 for j in range(n)],[(arb(1)/4 if j==0 else 0)-3*mm[j]-kp[j] for j in range(n)]
def tay(i,st):   # Taylor coefs of w around left end of segment i, from the state there? (we march backward: expand at right end)
    pass
def solve(state,X=60):
    """march backward from x=X; expansions about the right end of each segment (re-expanded coefficients)"""
    out={}; st=state
    for i in range(X*4-1,-1,-1):
        x=arb(fmpq(i+1,4)); n=48
        k,m,p,q,th=[ [cf(s,j) for j in range(n)] for s in prof(x,n)]
        kk=mul(k,k,n);km=mul(k,m,n);mm=mul(m,m,n);kp=mul(k,p,n)
        b=[5*km[j]+q[j]/4 for j in range(n)]; c=[(arb(1)/4-LAMT if j==0 else 0)-3*mm[j]-kp[j] for j in range(n)]
        w=[st[0],st[1],st[2]/2,st[3]/6]
        for r in range(n-5):
            # coefficient r of w4 = (r+1..r+4) w_{r+4}
            aw=sum((kk[j]*w[r+2-j] for j in range(r+3)),arb(0)); bw=sum((b[j]*w[r+1-j] for j in range(r+2)),arb(0)); cw=sum((c[j]*w[r-j] for j in range(r+1)),arb(0))
            w.append(((-aw*(r+2)*(r+1)+bw*(r+1)+cw)/((r+1)*(r+2)*(r+3)*(r+4))).mid())
        out[i]=w; h=arb(-1)/4; ns=[]
        for d in range(4):
            v=arb(0)
            for j in range(len(w)-1,d-1,-1): v=v*h+w[j]*(FACT[j]/FACT[j-d] if False else FACT[j]//FACT[j-d])
            ns.append(v.mid())
        st=ns
    return st,out
import cmath
z=[r for r in __import__('numpy').roots([1,0,0,-(60-2.249)/4]) if r.real<0 and r.imag>0][0]
ia=[arb((z**j).real) for j in range(4)]; ib=[arb((z**j).imag) for j in range(4)]
sa,oa=solve(ia); sb,ob=solve(ib)
def F0ders(st): # F=w e^phi at 0 : series
    s=S_([st[0],st[1],st[2]/2,st[3]/6],4)*phi(arb(0),4).exp(); return [dj(s,j) for j in range(4)]
fa,fb=F0ders(sa),F0ders(sb)
# combination with F'(0)=0; residual F'''(0)
ca,cb=(-fb[1]/fa[1]).mid(),arb(1)
def Wser(x,n=6):
    x=arb(x); i=min(int(float(x)*4),239); h=x-arb(fmpq(i+1,4)); w=[ca*u+cb*v for u,v in zip(oa[i],ob[i])]; r=[]
    for d in range(n):
        v=arb(0)
        for j in range(len(w)-1,d-1,-1): v=v*h+w[j]*(FACT[j]//FACT[j-d])
        r.append((v/FACT[d]).mid())
    return S_(r,n)
SC=arb(1)
def Fs(x,n=6): return SC*Wser(x,n)*phi(x,n).exp()
def f3(x,n=6): return chi(x,n)*Fs(x,n)
f0=[dj(Wser(0,4)*phi(0,4).exp(),j) for j in range(4)]
if __name__=='__main__':
    print("F'(0),F'''(0) rel to F(0):",float(f0[1]/f0[0]),float(f0[3]/f0[0]))
