"""Generate the certificate (not trusted). python3 -I gen.py outfile rho B deg nu N etaexp
mu0=7/4, S=343/16.  Two runs eps-,eps+ = eps*(1 -/+ 2^-etaexp). Pieces: centre S-(2i+1)r, r=2^-rho, reversed local variable tau in [-1,1], sigma=centre-r*tau.
coefficients: Int / 2^B of P(tau).  W data: Int / 2^B, nu substeps per piece, for three recursions (tight -, wide, tight +)."""
import sys,json; sys.path.insert(0,'.')
import os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from explore import *
from fractions import Fraction as F
import tailgate
out,rho,B,deg,nu,N,ex=sys.argv[1],*map(int,sys.argv[2:8])
mu=F(sys.argv[8]) if len(sys.argv)>8 else F(7,4); S=4*mu**3; A=ansatz(N); r=F(1,2**rho); npc=-(-(S+F(2249,1000)+F(1,50))//(2*r))
Lf=fmpq(S.numerator,S.denominator)+fmpq(9,4)-fmpq(1,16)
e,s,v,_=solve(A,mu,fmpq(int(Lf*8),8)); tipv=s+arb(fmpq(S.numerator,S.denominator))
toF=lambda z:(lambda me:F(int(me[0]))*F(2)**int(me[1]))(arb(z).mid().man_exp())
eps=toF(e); g_=2**(B+40); eps=F(int(eps*g_),g_); q=F(1,2**ex); em,ep=[F(int(x*g_),g_) for x in (eps*(1-q),eps*(1+q))]
def coefs(ep_):
    u=[arb(fmpq(z.numerator,z.denominator)) for z in ini(ep_)]; pcs=[]; ar=arb(fmpq(r.numerator,r.denominator)); prev=None
    for i in range(npc):
        cc=tay(u,60); uc=[mid(hor(z,-ar)) for z in cc]        # centre
        c=tay(uc,60); u=[mid(hor(z,-ar)) for z in c]
        pc=[]
        for j in range(4):
            L=[]; t=arb(1)
            for n in range(deg+1):
                x=toF(c[j][n]*t); L.append((2*x.numerator*2**B+x.denominator)//(2*x.denominator)); t=t*(-ar)
            while len(L)>1 and L[-1]==0: L.pop()
            if prev is not None: L[0]+=prev[j]-sum((-1)**n*z for n,z in enumerate(L))
            pc.append(L)
        prev=[sum(L) for L in pc]; pcs.append(pc)
    return pcs
def ini(e_): y=[sum(a[j]/(3*mu**4)**n for n,a in enumerate(A)) for j in range(3)]; return [e_*y[0],e_*mu*y[1],e_*4*mu*mu*y[2],S]
import check
cert=dict(mu=str(mu),rho=rho,B=B,deg=deg,nu=nu,N=N,npc=int(npc),em=[str(em.numerator),str(em.denominator)],ep=[str(ep.numerator),str(ep.denominator)],Pm=coefs(em),Pp=coefs(ep))
z=tailgate.zeta(ep,N,mu); cert['zeta']=[str(z[0].numerator),str(z[0].denominator)]; cert['varrho']=[str(z[1].numerator),str(z[1].denominator)]
Y=ini(F(1)); 
def up(x): return -((-x.numerator*2**B)//x.denominator)
sc=[F(1),mu,4*mu*mu]
def E0(pcs,e_,wide):
    st=[F(sum((-1)**n*z for n,z in enumerate(L)),2**B) for L in pcs[0]]
    E=[abs(st[j]-e_*Y[j])+2*z[0]*sc[j]+(abs(Y[j])*(ep-em) if wide else 0) for j in range(3)]+[abs(st[3]-S)+z[1]]
    return [up(x) for x in E]
def rec(pcs,E):
    Ws=[]
    for pc in pcs:
        d=check.defect(pc,rho,B); l=[sum(map(abs,L)) for L in pc]; row=[]
        for _ in range(nu):
            W=[F(x) for x in E]
            for it in range(40): W=[F(-((-x.numerator)//x.denominator)+4) for x in (x*(1+F(1,2**30)) for x in check.rhs(E,W,d,l,rho,B,nu))]
            W=[int(x) for x in W]
            row.append(W); E=W
        Ws.append(row)
    return Ws
cert['Em'],cert['Ew'],cert['Ep']=E0(cert['Pm'],em,0),E0(cert['Pm'],em,1),E0(cert['Pp'],ep,0)
cert['Wm'],cert['Ww'],cert['Wp']=rec(cert['Pm'],cert['Em']),rec(cert['Pm'],cert['Ew']),rec(cert['Pp'],cert['Ep'])
# tip abscissae in the last piece, 2^-40 grid... tau = (centre - sigma)/r
def taustar(ep_):
    u=run([arb(fmpq(x.numerator,x.denominator)) for x in ini(ep_)],fmpq(int(Lf*8),8)); t,_=tip(u); sg=t+arb(fmpq(S.numerator,S.denominator))-arb(fmpq(int(Lf*8),8))
    cen=S-(2*(npc-1)+1)*r; return int(round((cen-toF(sg))/r*2**60))
cert['taum'],cert['taup']=taustar(em),taustar(ep)
json.dump(cert,open(out,'w'))
print('pieces',npc,'eps',float(eps),'tip',tipv.str(25),'zeta/eps',float(z[0]/eps))
