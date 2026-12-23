"""Independent recheck of S1EX (own code; reads only cert_mu15_8.json). Exact fmpq; reference trajectory in 400-bit floats (Taylor in sigma)."""
import json,itertools,time
from fractions import Fraction as F
from flint import fmpq,fmpq_poly,fmpz_poly,arb,ctx,fmpq_mat
ctx.prec=500
c=json.load(open('../../S1EX/out/cert_mu15_8.json')); b=2**c['B']; r=fmpq(1,2**c['rho']); n=c['npc']; N=c['N']
fr=lambda k:fmpq(int(c[k][0]),int(c[k][1])); em,ep,ze,vr=map(fr,('em','ep','zeta','varrho'))
mu=fmpq(15,8); s0=3*mu**4; S=4*mu**3; fl=lambda x:float(arb(x)) 
# --- 1. own ansatz: plug sum a_n s^-n into (C+1)eta+(I-D)/(4s) eta - eta' =0, unknown (a_n, solvability at order n+1) as a 4x3 linear system
A=[[fmpq(1),fmpq(-1),fmpq(1)]]
for k in range(N):
    a=A[-1]; rhs=[-(fmpq(1-j,4)+k)*a[j] for j in range(3)]
    # (C+1)x=rhs (rows 0,1) and u.( (I-D)/4+(k+1) )x=0
    M=fmpq_mat(3,3,[1,1,0, 0,1,1]+[sg*(fmpq(1-j,4)+k+1) for j,sg in enumerate((1,-1,1))]); x=M.solve(fmpq_mat(3,1,[rhs[0],rhs[1],0])); x=[x[i,0] for i in range(3)]
    assert x[2]-x[0]==rhs[2]; A.append(x)
bt=[-(fmpq(1-j,4)+N)*A[N][j] for j in range(3)]; assert bt[0]-bt[1]+bt[2]==0
Yv=[sum((A[k][j]/s0**k for k in range(N+1)),fmpq(0)) for j in range(3)]; Y=max(sum((abs(A[k][j])/s0**k for k in range(N+1)),fmpq(0)) for j in range(3))
zb=(arb(sum(x*x for x in bt))/6).sqrt()/arb(s0)**(N+1); s3=arb(3).sqrt()
def tail(al,z,rh,e):
    H=arb(e*Y+al+2*z); q=H*arb(rh)
    return (s3/6*arb(z)+q/arb(6*S))/arb(al),(arb(2)/3*(s3/arb(12*s0)*arb(al+z)+arb(e)*zb+q/arb(3*S)))/arb(z),2*arb(mu)*H*H/arb(rh),H
al=ze*fmpq(3,10); T=tail(al,ze,vr,ep); H=T[3]; print('T1-3 lhs/rhs with alpha=0.3 zeta:',[fl(t) for t in T[:3]],'H %.4g zeta %.4g rho %.4g'%(fl(H),fl(ze),fl(vr)))
kap=20*arb(mu)*H; w=3*arb(vr)+H*kap
print('Lipschitz',fl(s3/6+w/arb(6*S)),fl(arb(2)/3*(s3/arb(6*s0)+w/arb(3*S))),fl(12*arb(mu)*H/kap))
# --- 2. own replay with fmpz_poly; E0 as designed and E0 with +alpha (truncated tail, a normalised at L instead of s0)
sc=[fmpq(1),mu,4*mu*mu]; l1=lambda p:sum(abs(int(x)) for x in p.coeffs()); R=fmpq(b,1024); h=2*r/c['nu']
def replay(P,e,wide,extra,pert=1):
    P=[[fmpz_poly(x) for x in pc] for pc in P]; E=[(abs(fmpq(int(P[0][j](-1)),b)-e*sc[j]*Yv[j])+(2*ze+extra)*sc[j]+(sc[j]*abs(Yv[j])*(ep-em) if wide else 0))*b*pert for j in range(3)]+[(abs(fmpq(int(P[0][3](-1)),b)-S)+vr)*b*pert]
    Ws=[]; up=lambda x:fmpq(-((-x.p)//x.q)+2)
    for i,(K,M,Pp,Q) in enumerate(P):
        if i: assert all(P[i][j](-1)==P[i-1][j](1) for j in range(4))
        q=2**c['rho']; d=[fmpq(l1(q*K.derivative()+M)),fmpq(l1(4*q*M.derivative()+Pp),4),fmpq(l1(q*b*Pp.derivative()-K*Q),b),fmpq(l1(q*b*Q.derivative()+K*Pp+b*b),b)]
        k,p_,q_=l1(K)+R,l1(Pp),l1(Q); row=[]
        for _ in range(c['nu']):
            W=list(E)
            for it in range(60):
                W2=[up(x*(1+fmpq(1,2**33))) for x in (E[0]+h*W[1]+h*d[0],E[1]+h*W[2]/4+h*d[1],E[2]+h*(q_*W[0]+k*W[3])/b+h*d[2],E[3]+h*(p_*W[0]+k*W[2])/b+h*d[3])]
                if W2==W: break
                W=W2
            for l,rr in zip((E[0]+h*W[1]+h*d[0],E[1]+h*W[2]/4+h*d[1],E[2]+h*(q_*W[0]+k*W[3])/b+h*d[2],E[3]+h*(p_*W[0]+k*W[2])/b+h*d[3]),W): assert l<rr<=R
            row.append(W); E=W
        Ws.append(row)
    return Ws
W={}
for nm,PP,e,wi in (('-','Pm',em,0),('wide','Pm',em,1),('+','Pp',ep,0)):
    for ex,lab in ((fmpq(0),'design'),(al,'truncated tail: E0+alpha')):
        w=replay(c[PP],e,wi,ex); W[nm,lab]=w; print(nm,lab,'final W',['%.4g'%fl(x/b) for x in w[-1][-1]])
# --- 3. reference: true solution. Start at sigma_L (s about 90) with the ansatz at order 60, eps free; backward Taylor
A60=A[:]
for k in range(N,60):
    a=A60[-1]; rhs=[-(fmpq(1-j,4)+k)*a[j] for j in range(3)]; M=fmpq_mat(3,3,[1,1,0,0,1,1]+[sg*(fmpq(1-j,4)+k+1) for j,sg in enumerate((1,-1,1))]); x=M.solve(fmpq_mat(3,1,[rhs[0],rhs[1],0])); A60.append([x[i,0] for i in range(3)])
mid=lambda z:arb(z.mid())
def tay(u,D=70):
    k,m,p,q=[[x] for x in u]
    for i in range(D):
        kq=sum((k[j]*q[i-j] for j in range(i+1)),arb(0)); kp=sum((k[j]*p[i-j] for j in range(i+1)),arb(0))
        k.append(m[i]/(i+1)); m.append(p[i]/4/(i+1)); p.append(-kq/(i+1)); q.append((kp+(i==0))/(i+1))
    return k,m,p,q
def ev(cf,t):
    s=arb(0)
    for x in reversed(cf): s=s*t+x
    return s
def asym(e,sg,A):   # state at sigma from the ansatz (normalised at s0)
    m_=(arb(sg)/4).root(3); s=3*m_**4; y=[sum((arb(A[k][j])/s**k for k in range(len(A))),arb(0)) for j in range(3)]; f=(-(s-arb(s0))).exp()*arb(mu)/m_*e
    return [f*y[0],f*m_*y[1],f*4*m_*m_*y[2],arb(sg)],m_,s
def back(u,sg,to,st=fmpq(1,8)):
    while sg>to:
        q=min(st,sg-to); cf=tay(u); u=[mid(ev(x,-arb(q))) for x in cf]; sg-=q
    return u
def shoot(e,L,A_,Sg=None):
    u=[mid(x) for x in asym(e,L,A_)[0]]; uS=back(u,L,S); return uS
import random
def tipm(uS):
    u=back(uS,S,fmpq(-22,10)); cf=tay(u); t=arb(0)
    for _ in range(9): v=[ev(x,t) for x in cf]; t=mid(t-v[3]/(1+v[0]*v[2]))
    v=[ev(x,t) for x in cf]; return v,arb(fmpq(-22,10))+t
# the design's truncated family: exact N=22 ansatz at L, normalised there
for L in (fmpq(30),fmpq(40),fmpq(55)):
    uS=shoot(arb(ep),L,A[:N+1]); d=[(uS[j]/arb(sc[j])-arb(ep*Yv[j])) for j in range(3)]; a=(d[0]-d[1]+d[2])/3; v=[d[0]-a,d[1]+a,d[2]-a]; z=(sum((x*x for x in v),arb(0))/6).sqrt()
    print('L',L,'|da|/alpha %.3g |dz|/zeta %.3g |r|/rho %.3g'%(abs(fl(a))/fl(al),fl(z)/fl(ze),abs(fl(uS[3]-arb(S)))/fl(vr)))
u1,u2=[shoot(arb(e),fmpq(55),A60) for e in (em,ep)]
(v1,s1),(v2,s2)=tipm(u1),tipm(u2); print('m at zero of q: eps- %.6g  eps+ %.6g'%(fl(v1[1]),fl(v2[1])))
es=arb(em)+(arb(ep)-arb(em))*v1[1]/(v1[1]-v2[1]); es=mid(es)
for _ in range(2):
    v,s=tipm(shoot(es,fmpq(55),A60)); es=mid(es-v[1]*(arb(ep)-arb(em))/(v2[1]-v1[1]))
v,s=tipm(shoot(es,fmpq(55),A60)); print('eps* in bracket fraction %.4f'%fl((es-arb(em))/(arb(ep)-arb(em))),'k0',v[0].str(25,radius=False),'p0',v[2].str(25,radius=False),'tip',s.str(25,radius=False),'m',fl(v[1]))
# --- 4. attack: worst-corner starting errors, compare true deviation with W (truncated and design)
Pm=[[fmpz_poly(x) for x in pc] for pc in c['Pm']]
def dev(u,Ws,nmax=n):
    """max |u-P|/W over piece ends"""
    m=0; sg=S
    for i in range(nmax):
        for sub in range(2):
            cf=tay(u,45); u=[mid(ev(x,-arb(r))) for x in cf]; sg-=r
            t=0 if sub==0 else 1; k=1 if sub==0 else 3
            m=max(m,max(abs(fl(u[j]-arb(fmpq(int(Pm[i][j](t)),b))))/fl(Ws[i][k][j]/b) for j in range(4)))
    return m
Wd=W['wide','design']; mx=0
for sg in itertools.product((1,-1),repeat=3):
    E=[(2*ze*sc[j]+sc[j]*abs(Yv[j])*(ep-em)) for j in range(3)]
    u=[arb(em*sc[j]*Yv[j])+arb(E[j])*g for j,g in enumerate(sg)]+[arb(S)-arb(vr)]
    x=dev(u,Wd); mx=max(mx,x)
print('attack, 8 corners of the wide start box: max |dev|/W = %.4f (must be <=1)'%mx)
u=[arb(em*sc[j]*Yv[j])+arb(40*E[j])*(1,-1,1)[j] for j in range(3)]+[arb(S)]; print('start error x40: max |dev|/W = %.3f (should exceed 1)'%dev(u,Wd))
# --- 5. explicit tail constants, value at sigma=8
f0=H*4*arb(mu)**2; print('explicit tail sup |p| <= 4mu0^2 H = %.4g ; |k|<=H= %.4g'%(fl(f0),fl(H)))
def rng(P,lo,hi,k=64):
    a=arb(0)
    m=0
    for i in range(k):
        x=arb(lo+(hi-lo)*fmpq(2*i+1,2*k),float((hi-lo)/ (2*k))*1.0001); m=max(m,float(abs(ev([arb(int(z)) for z in P.coeffs()],x)).upper())/b)
    return m
g=[0,0,0]; qmin=1e9
for i in range(n):
    ce=S-(2*i+1)*r
    if ce+r<=8: break
    hi=min(fmpq(1),(ce-8)/r); m=[rng(Pm[i][j],fmpq(-1),hi) for j in (0,1,2)]; g=[max(x,y) for x,y in zip(g,m)]
print('sup on sigma>=8 of |k|,|m|,|p| from tube centre:',g)
