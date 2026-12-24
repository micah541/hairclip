# Own evaluation of premises of hairclip_blowupF3S, written from the Lean text. No project code imported.
# Label: FLOAT (high precision profile in mpmath dps 60, Gauss quadrature in float64/longdouble).
import re, sys, pickle
from mpmath import mp, mpf, exp, cos, sin
import numpy as np
mp.dps=60
L='/mnt/c/Users/micahw/hairclip/lean/CWFlow/Hairclip/'
N=34
# ---------- S1: k'=m, m'=p/4, p'=-kq, q'=1+kp, Th'=k
def tay(st,n=N):
    k=[st[0]];m=[st[1]];p=[st[2]];q=[st[3]];th=[st[4]]
    for i in range(n):
        kq=mp.fdot((k[j],q[i-j]) for j in range(i+1)); kp=mp.fdot((k[j],p[i-j]) for j in range(i+1))
        k.append(m[i]/(i+1)); m.append(p[i]/4/(i+1)); p.append(-kq/(i+1)); q.append(((1 if i==0 else 0)+kp)/(i+1)); th.append(k[i]/(i+1))
    return k,m,p,q,th
def hor(c,t): return mp.polyval(c[::-1],t)
def run(k0,p0,X,keep=False):
    h=mpf(1)/8; st=[k0,mpf(0),p0,mpf(0),mpf(0)]; cs=[]
    for i in range(int(X*8)):
        c=tay(st); 
        if keep: cs.append(c)
        st=[hor(a,h) for a in c]
    return (st,cs) if keep else st
k0=mpf('1.539820637871967');p0=mpf('-2.500806276619851')
for X in (20,30,40,50):
    for it in range(4):
        e=mpf(10)**-28
        a=run(k0,p0,X);b=run(k0+e,p0,X);c=run(k0,p0+e,X)
        J=mp.matrix([[(b[0]-a[0])/e,(c[0]-a[0])/e],[(b[1]-a[1])/e,(c[1]-a[1])/e]])
        d=mp.lu_solve(J,mp.matrix([a[0],a[1]])); k0-=d[0];p0-=d[1]
        if abs(d[0])+abs(d[1])<mpf(10)**-34: break
    print('X',X,'k0',mp.nstr(k0,30),'p0',mp.nstr(p0,30),mp.nstr(d[0],3),flush=True)
end,cells=run(k0,p0,46,True)
sig=end[3]-46
print('sigma_tip',mp.nstr(sig,25),' m(46)',mp.nstr(end[0],3))
print('S1Facts: k0',mp.nstr(abs(k0-mpf('1.539820637871967')),3),'<=2e-13; p0',mp.nstr(abs(p0+mpf('2.500806276619851')),3),'<=2e-12; sig',mp.nstr(abs(sig+mpf('2.249077651121065')),3),'<=4e-13')
def S(x):
    i=min(int(x*8),len(cells)-1); t=x-mpf(i)/8
    return [hor(a,t) for a in cells[i]]
xc0=29-sig; xc1=32-sig
phi=lambda x:(1+x*x)**(mpf(2)/3)/4
rho=lambda x:exp(-phi(x))
# ---------- F: W''''=-k^2W''+(km+q/4)W'+(1/2-lam)W
lam=mpf(-576805778605229)/2251799813685248
ws=[mpf(7672120421526703)/2**55,-mpf(2183222378806619)/2**50,mpf(6564310492207823)/2**51,mpf(4495853612601463)/2**51]
def wt(x,W,n=N):
    k,m,p,q,_=tay(S(x),n)
    k2=[mp.fdot((k[j],k[i-j]) for j in range(i+1)) for i in range(n)]
    r=[mp.fdot((k[j],m[i-j]) for j in range(i+1))+q[i]/4 for i in range(n)]
    c=[W[0],W[1],W[2]/2,W[3]/6]
    for i in range(n-4):
        s=(mpf(1)/2-lam)*c[i]
        for j in range(i+1):
            s+= -k2[j]*(i-j+2)*(i-j+1)*c[i-j+2]+r[j]*(i-j+1)*c[i-j+1]
        c.append(s/((i+1)*(i+2)*(i+3)*(i+4)))
    return c
def jets(c,t):
    out=[];d=list(c)
    for j in range(4):
        out.append(hor(d,t)); d=[d[i]*i for i in range(1,len(d))]
    return out
x=xc1;W=[rho(xc1)*w for w in ws]; Fc=[]
while x>0:
    c=wt(x,W); h=min(mpf(1)/8,x); Fc.append((x,c)); W=jets(c,-h); x-=h
W0=W
def Wj(x):
    i=min(int((xc1-x)*8),len(Fc)-1); return jets(Fc[i][1],x-Fc[i][0])
# F jets at 0 from W/rho, series: 1/rho=exp(phi), phi=1/4+x^2/6+..
g=mp.taylor(lambda x:exp(phi(x)),0,3)
w=[W0[0],W0[1],W0[2]/2,W0[3]/6]
F0=[sum(w[j]*g[i-j] for j in range(i+1)) for i in range(4)]
T0=mpf(2884857583980813)/281474976710656; cc=(8-sig)/T0; LL=4*cc
aa=cc*F0[1]; bb=cc**3*6*F0[3]+cc*F0[1]*mpf(24)/16
print('F(0),F\'(0),F\'\'\'(0)',[mp.nstr(v,12) for v in (F0[0],F0[1],6*F0[3])],'L',mp.nstr(LL,12),'a',mp.nstr(aa,8),'b',mp.nstr(bb,8))
# ---------- slow functions
def lists(name):
    s=open(L+'SDDef/Data.lean').read(); i=s.index('def %s '%name); s=s[i:]; s=s[:s.index('\n]')] if '\n]' in s else s[:s.index(']]')+2]
    rows=re.findall(r'\[((?:\(-?\d+ / \d+ : ℝ\)(?:, )?|\(-?\d+ : ℝ\)(?:, )?|0(?:, )?)+)\]',s)
    return [[mpf(int(a))/int(b or 1) for a,b in re.findall(r'\((-?\d+)(?: / (\d+))? : ℝ\)',r)] for r in rows]
def scal(name):
    a,b=re.search(r'def %s : ℝ := \((-?\d+)(?: / (\d+))? : ℝ\)'%name,open(L+'SDDef/Data.lean').read()).groups(); return mpf(int(a))/int(b or 1)
bs=open(L+'SDDef/Basis.lean').read()
def basis(nm):
    B=[[mpf(0)]*10 for _ in range(5)]; s=bs[bs.index('def %s '%nm):]; s=s[:s.index('| _, _')]
    for d,i,v in re.findall(r'\| (\d), (\d) => (.+)',s):
        v=v.strip('() ').replace(' ',''); a=v.split('/'); B[int(d)][int(i)]=mpf(int(a[0]))/int(a[1] if len(a)>1 else 1)
    return B
PL,PR=basis('phiL'),basis('phiR')
br=[mpf(v) for v in '0 .5 1 1.5 2 2.5 3 3.5 4 5 6 7 8 10 12 14 17 20 23 26 28'.split()]
def cheb(c,):  # coefficients in h=(x-a)/L : y=1-2h
    T=[[mpf(1)],[mpf(1),mpf(-2)]]
    while len(T)<15:
        u=T[-1]; r=[mpf(0)]*(len(u)+1)
        for i,v in enumerate(u): r[i]+=2*v; r[i+1]-=4*v
        for i,v in enumerate(T[-2]): r[i]-=v
        T.append(r)
    out=[mpf(0)]*15
    assert len(c)==15
    for ck,t in zip(c,T):
        for i,v in enumerate(t): out[i]+=ck*v
    return out
def pj(c,L,h,n=5):
    o=[];d=list(c)
    for k in range(n): o.append(mp.polyval(d[::-1],h)/L**k); d=[d[i]*i for i in range(1,len(d))]
    return o
def spline(cf,LAM,ST,XC,C1,C2):
    A=1-4*LAM; AJ=[mpf(1)]
    for j in range(3): z=A-4*(j+1); AJ.append(AJ[j]*(z+4)*(z+3)*(z+2)*(z+1)/(j+1))
    E=lambda x:C1*sum(AJ[j]*(x+ST)**(A-4*j) for j in range(4))+C2*exp(-3*((x+ST)/4)**(mpf(4)/3)+3*((XC+ST)/4)**(mpf(4)/3))
    P=[cheb(c) for c in cf]; assert len(P)==20
    Ej=[mp.diff(E,28,k) for k in range(5)]
    Q=[]
    for e in range(20):
        Le=br[e+1]-br[e]; l=pj(P[e],Le,mpf(0)); 
        if e==0: Hl=[0,-l[1],0,-l[3],0]
        else:
            pr=pj(P[e-1],br[e]-br[e-1],mpf(1)); Hl=[pr[k]-l[k] for k in range(5)]
        Hr=[mpf(0)]*5
        if e==19:
            r=pj(P[e],Le,mpf(1)); Hr=[Ej[k]-r[k] for k in range(5)]
        c=list(P[e])
        for i in range(10): c[i]+=sum(Hl[d]*Le**d*PL[d][i]+Hr[d]*Le**d*PR[d][i] for d in range(5))
        Q.append((Le,c))
    print(' spline max correction',mp.nstr(max(abs(Q[e][1][i]-P[e][i]) for e in range(20) for i in range(15)),3))
    def f(x):
        if x>=28: return E(x),mp.diff(E,x)
        e=max(i for i in range(20) if br[i]<=x); Le,c=Q[e]; r=pj(c,Le,(x-br[e])/Le,2); return r[0],r[1]
    return f
psi=spline(lists('psiCoefL'),lam,scal('psiSTIP'),scal('psiXC'),scal('psiC1'),scal('psiC2'))
h2=spline(lists('h2CoefL'),2*lam,scal('h2STIP'),scal('h2XC'),scal('h2C1'),scal('h2C2'))
# ---------- nodes
def data(xs):
    R=[]
    for x in xs:
        s=S(x); W=Wj(x); a,b=psi(x); u,v=h2(x); r=rho(x)
        R.append([float(x)]+[float(v_) for v_ in s]+[float(w_/r) for w_ in W]+[float(a),float(b),float(u),float(v),float(r)])
    return np.array(R).T
bp=sorted(set([mpf(i)/4 for i in range(137)]+[xc0,xc1,LL])); bp=[b for b in bp if b<=xc1]
gx,gw=np.polynomial.legendre.leggauss(14)
xs=[];wq=[]
for a,b in zip(bp,bp[1:]):
    for u,w_ in zip(gx,gw): xs.append((a+b)/2+(b-a)/2*mpf(u)); wq.append(float(b-a)/2*w_)
D=data(xs)
TH=[]
for n in range(69):
    for t in [mpf(j)/24 for j in range(25)]:
        x=(n+t)/2
        if n==68 and x>xc1: continue
        TH.append(x)
TH.append(xc1); DT=data(TH)
pickle.dump(dict(D=D,wq=np.array(wq),DT=DT,TH=[float(x) for x in TH],sig=float(sig),L=float(LL),a=float(aa),b=float(bb),k0=str(k0),p0=str(p0),sigs=str(sig)),open(sys.argv[1],'wb'))
print('done')
