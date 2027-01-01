"""Own float evaluation (numpy, dense grid + local refinement) of every clause of NumUFin, transcribed from Redux2/{KerSys,KerChart,KerMisc,NumUFin}.lean. [sampled]"""
import re,numpy as np
from math import log,exp,comb
from scipy.optimize import minimize
L='/mnt/c/Users/micahw/hairclip/lean/CWFlow/Hairclip/'; rd=lambda f:open(L+f,encoding='utf8').read()
def struct(f,name):
    t=rd(f); t=t[t.index('def '+name+' :'):]; return {m[1]:float(m[2]) for m in re.finditer(r'^  (\w+) := (\d\S*)$',t,re.M)}
QH=struct('LemmaU/QHLink.lean','QHair'); QO=struct('LemmaU/QLinkOuter.lean','QoHair')
comps={}
for f in('LemmaU/NumUHairComps.lean','LemmaU/NumUOuter.lean'):
    for m in re.finditer(r'def (comps_\w+) : UComps := \[(.*?)\]',rd(f),re.S): comps[m[1]]=[(int(a),float(b)) for a,b in re.findall(r'\((\d+), ([^)]+)\)',m[2])]
Yn={m[1]:float(m[2]) for m in re.finditer(r'def (lit_Ynext_\d) : ℝ := (\S+)',rd('LemmaU/NumUHair.lean'))}
Kb=1e-3; gU=361147.; l2=log(2); ell1=log(1.5); EE=exp(-1.2); BB=exp(-4*ell1-1.2)
def r1(P,Q,R,F): return 4*(P-Q)-4*R-F
rP=lambda P,Q:P*(4*(P-Q)-4); rQ=lambda P,Q:Q*(4*(P-Q)+4); rR=lambda R:R*(4*R-4)
r1d=lambda P,Q,R,F:4*(rP(P,Q)-rQ(P,Q))-4*rR(R)+F
rPd=lambda P,Q:rP(P,Q)*(4*(P-Q)-4)+P*(4*(rP(P,Q)-rQ(P,Q)))
rQd=lambda P,Q:rQ(P,Q)*(4*(P-Q)+4)+Q*(4*(rP(P,Q)-rQ(P,Q)))
rRd=lambda R:rR(R)*(4*R-4)+R*(4*rR(R))
r1dd=lambda P,Q,R,F:4*(rPd(P,Q)-rQd(P,Q))-4*rRd(R)-F
r2=lambda *a:r1d(*a)+r1(*a)**2
r3=lambda *a:r1dd(*a)+3*r1(*a)*r1d(*a)+r1(*a)**3
rk=lambda k,*a:[lambda *a:1.,r1,r2,r3][k](*a)
def sqk(l,a,b,c,d): return [a**2,2*a*b,2*(b**2+a*c),2*(3*b*c+a*d)][l]
def rem(m,a,b,c,d,*X): return sum(comb(m,l)*sqk(l,a,b,c,d)*rk(m-l,*X) for l in range(1,m+1))
rhoV=lambda a,b,c,d,*X:(sqk(2,a,b,c,d)+2*(r1(*X)-4)*sqk(1,a,b,c,d))/2
kerV=lambda cs,Y,a,b,c,d,*X:sum(w*abs(rem(m,a,b,c,d,*X)) for m,w in cs)+Y*abs(rhoV(a,b,c,d,*X))
cxV=lambda a,b,c,*X:(r1(*X)-4)*a*b+b**2+a*c
uS=lambda t:10*t**3-15*t**4+6*t**5; uS1=lambda t:30*t**2-60*t**3+30*t**4; uS2=lambda t:60*t-180*t**2+120*t**3; uS3=lambda t:60-360*t+360*t**2
iA=lambda t:np.exp(-4*((t-1)*l2+.3)); iB=lambda t:np.exp(4*((t-1)*l2-ell1-.3)); iE=lambda t:np.exp(-4*(log(28)+t*l2)); iF=lambda t:Kb*np.exp(-(log(28)+t*l2))
def iX(t,u,g): d=iA(t)+u+iB(t)*u*u; e=g*iE(t); return iA(t)/d,iB(t)*u*u/d,e/(1+e),iF(t)
oA=lambda t:np.exp(-4*(t*ell1+.3)); oB=lambda t:np.exp(4*((t-1)*ell1-.3)); oE=lambda t:np.exp(-4*(log(253)+t*ell1)); oF=lambda t:Kb*np.exp(-(log(253)+t*ell1)); oD=lambda t:np.exp(-4*t*ell1)
def oX(t,u,g,c): d=oB(t)+u+oA(t)*u*u; e=g*oE(t)*c**4; return oA(t)*u*u/d,oB(t)/d,e/(1+e),oF(t)*c
ci=lambda t:(uS(t),uS1(t)/l2,uS2(t)/l2**2,uS3(t)/l2**3); co=lambda t:(1-uS(t),-uS1(t)/ell1,-uS2(t)/ell1**2,-uS3(t)/ell1**3)
def sup(f,box,n):
    ax=[np.linspace(a,b,k) for (a,b),k in zip(box,n)]; G=np.meshgrid(*ax,indexing='ij'); G=[g.ravel() for g in G]; v=f(*G); assert np.isfinite(v).all(); idx=np.argsort(v)[-3:]; best=v.max(); bx=None
    for i in idx:   # local zoom
        c=[g[i] for g in G]; h=[(b-a)/max(k-1,1) for (a,b),k in zip(box,n)]; m=9 if len(box)>2 else 41
        for _ in range(14):
            ax=[np.clip(np.linspace(x-d,x+d,m),a,b) for x,d,(a,b) in zip(c,h,box)]; H=[g.ravel() for g in np.meshgrid(*ax,indexing='ij')]; w=f(*H); j=int(w.argmax()); c=[g[j] for g in H]; h=[d*.35 for d in h]
            if w[j]>best: best=w[j]; bx=[float(z) for z in c]
    return float(best),bx
src=rd('Redux2/NumUFin.lean'); src=src[src.index('structure NumUFin'):src.index('theorem hq_')]; F=re.findall(r'^  (\w+) : (.*?)(?=^  \w+ : |\Z)',src,re.S|re.M)
done=[]
def out(n,v,l,where=None): done.append(n); print('%-22s ratio-1 %+.3e  val %.12g lit %.12g %s %s'%(n,v/l-1,v,l,'***VIOLATED' if v>l*(1+1e-13) else '',where or ''))
Ic=[(0,1),(0,1)]
for n,ty in F:
    ty=' '.join(ty.split())
    if ty.startswith('WtTab'):
        V={'G2_Theta_phi':lambda *a:abs(r2(*a)),'G3_Theta_phi':lambda *a:abs(r3(*a)),'kap2_Theta_phi':lambda *a:np.maximum(0,r2(*a)-8*r1(*a)+16)}[n]
        c1=lambda q,e:V(EE/(EE+q+BB*q*q),BB*q*q/(EE+q+BB*q*q),gU*e**4/(1+gU*e**4),Kb*e)
        def c2(r,m): d=BB+r**4+EE*r**8; e=m*r/56; return V(EE*r**8/d,BB/d,gU*e**4/(1+gU*e**4),Kb*e)
        a=sup(c1,[(0,1/16),(0,1/28)],(401,401)); b=sup(c2,[(0,2),(0,1)],(801,401)); v=max(a,b); out(n,v[0],QH[n],v[1])
    elif ty.startswith('InnerTab'):
        _,cs,Y,_q=ty.split(); Y=Yn.get(Y,0.) ; f=lambda t,u,g:kerV(comps[cs],Y,*ci(t),*iX(t,u,g)); v=sup(f,Ic+[(3e5,6.4e5)],(301,81,9)); assert _q.split('.')[1]==n; out(n,v[0],QH[n],v[1])
    elif ty.startswith('OuterTab'):
        _,cs,Y,_q=ty.split(); Y=Yn.get(Y,0.); f=lambda t,u,g,c:oD(t)*kerV(comps[cs],Y,*co(t),*oX(t,u,g,c)); v=sup(f,Ic+[(3e5,6e5),(0,1)],(201,41,4,9)); assert _q.split('.')[1]==n; out(n,v[0],QO[n],v[1])
    elif n=='L_max': v=sup(lambda t,u:abs(r1(*iX(t,u,gU))-4),Ic,(801,401)); out(n,v[0],QH[n],v[1])
    elif n=='C_eta': v=sup(lambda t,u,g:abs(cxV(*ci(t)[:3],*iX(t,u,g))),Ic+[(3e5,6.4e5)],(401,101,9)); out(n,v[0],QH[n],v[1])
    elif n=='CXI': v=sup(lambda t,u,g,c:oD(t)*abs(cxV(*co(t)[:3],*oX(t,u,g,c))),Ic+[(3e5,6e5),(0,1)],(201,41,4,9)); out(n,v[0],QO[n],v[1])
WU=lambda s:1/(np.exp(-4*(s+.3))+1+np.exp(4*(s-ell1-.3))); DU=lambda s:1+gU*np.exp(-4*s); ph=lambda s:np.exp(Kb*np.exp(-s))
c2F=lambda yc,y:WU(np.log(y/yc))*DU(np.log(y))*ph(np.log(y))*y/28; Wz=lambda z:z**4/(EE+z**4+BB*z**8)
val=lambda s:eval(s.replace(':',' ').replace('ℝ',''))
for n,ty in F:
    ty=' '.join(ty.split())
    if n.startswith('c2_'):
        m=re.match(r'∀ yc ∈ Icc \((.*?) : ℝ\) \((.*?)\), ∀ y ∈ Icc \(28 : ℝ\) 60, c2Fun yc y ≤ QHair\.(\w+)',ty); assert m[3]==n; v=sup(c2F,[(eval(m[1]),eval(m[2])),(28,60)],(41,2001)); out(n,v[0],QH[n],v[1])
    elif n.startswith('c3_'):
        m=re.match(r'C3Tab \((.*?)\) \((.*?)\) QHair\.(\w+)',ty); assert m[3]==n; a,b=eval(m[1]),eval(m[2]); t=0
        for k in range(5):
            y=50*1.5**k; t+=sup(Wz,[(y/b,1.5*y/a)],(4001,))[0]*(1.5*y/28)*(1+gU/y**4)*exp(Kb/y)
        out(n,t,QH[n])
    elif n=='CA_D': v=sup(lambda y:c2F(56,y),[(28,350)],(20001,)); out(n,v[0],QH[n],v[1])
    elif n=='qD':
        N=60; v=(1+gU/350**4)*exp(Kb/350)*(sum(Wz(350/56*1.5**i) for i in range(N))+exp(1.2)*(56/350*1.5)**4*(16/81)**N/(1-16/81))/.73492; out(n,v,QH[n])
    elif n=='int_W_em2s':
        from scipy.integrate import quad
        R=12; v=sum(quad(lambda s:WU(s)*np.exp(-2*s),a,a+1,epsabs=1e-14,epsrel=1e-13)[0] for a in range(-R,R))+exp(1.2-2*R)/2+exp(4*ell1+1.2-6*R)/6; out(n,v,QH[n])
    elif n.startswith('cprime'):
        p=1.0246; stp=lambda c,a:[(p-c-4*p)*a[0],(p-c-6*p)*a[1]+4*p*a[0],(p-c-8*p)*a[2]+6*p*a[1],(p-c-10*p)*a[3]+8*p*a[2],(p-c-12*p)*a[4]+10*p*a[3],12*p*a[4]]
        a=stp(2,stp(3,[p*p-p-3*p*p,3*p*p,0,0,0,0]))
        for _ in range(int(n[-1])): a=stp(4,a)
        v=sup(lambda t:abs(sum(a[i]*t**(i+2) for i in range(6))),[(100/101,1)],(2001,)); out(n,v[0],QH[n],v[1])
    elif re.match(r'F[ab]_',n):
        m=re.match(r'PwLe \(kF(.) (\d)\) \(Icc \(-\((.*?)\)\) \((.*?)\)\) QHair\.(\w+)',ty); assert m[5]==n and m[3]==m[4]; k=int(m[2]); M=eval(m[3])
        import mpmath as mp; mp.mp.dps=40
        # exact derivative through the Taylor recursion in rational functions: series of (1+(f+h)^2)^-j
        def der(f):
            f=mp.mpf(f); j=2 if m[1]=='a' else 3; d=[1+f*f,2*f,mp.mpf(1)]; s=[1/d[0]]
            for i in range(1,k+2): s.append(-(d[1]*s[i-1]+(d[2]*s[i-2] if i>1 else 0))/d[0])
            pr=s
            for _ in range(j-1): pr=[sum(pr[a]*s[i-a] for a in range(i+1)) for i in range(k+2)]
            if m[1]=='b': pr=[-3*(f*pr[i]+(pr[i-1] if i else 0)) for i in range(k+2)]
            return abs(pr[k]*mp.factorial(k))
        xs=[M*i/200 for i in range(201)]; w=[der(x) for x in xs]; i=max(range(201),key=lambda i:w[i]); a,b=xs[max(i-1,0)],xs[min(i+1,200)]
        for _ in range(60): c,d=a+(b-a)*.382,a+(b-a)*.618; (a,b)=(a,d) if der(c)>der(d) else (c,b)
        out(n,float(max(w[i],der(a),der(b))),QH[n],float(a))
G=3.4276835e5; ab=float(re.search(r'def abar : ℝ := (\S+)',rd('SA/Consts.lean'))[1]); tU=lambda y:np.log(y/28)/l2
f_={'inn':lambda y:abs(2*uS(tU(y))*uS1(tU(y)))/l2*DU(np.log(y))*ph(np.log(y))*y/28,'E':lambda y:(28/y)**3*DU(np.log(y))*ph(np.log(y)),'X':lambda y:DU(np.log(y))*ph(np.log(y))*y/28,'rs':lambda y:y**-4*np.maximum(0,G*DU(np.log(y))-(1-4*ab)*gU)*uS(tU(y))**2*ph(np.log(y))*y/28}
sw=rd('LemmaU/NumUHairSweeps.lean'); lst=lambda n:np.array([float(z) for z in re.search(r'def '+n+r' : List ℝ := \[(.*?)\]',sw,re.S)[1].split(',')]); grid=lst('uGrid'); yN=6.14115e4; print('grid',len(grid),grid[0],grid[-1],(np.diff(grid)>0).all())
y=28*2**np.linspace(0,1,8001)
for n,ty in F:
    if n.startswith('SW_'):
        k=n[3:]; l=lst('SWlist_'+k); assert len(l)+1==len(grid); fy=f_[k](y); worst=-1
        for i in range(len(l)):
            z=np.clip((EE/BB)**.125,y/grid[i+1],y/grid[i]); q=(fy*Wz(z)).max()/l[i]; worst=max(worst,q); wi=i if worst==q else wi
        out(n,worst,1,(wi,float(grid[wi])))
    elif n.startswith('ST_'):
        m=re.search(r'≤ (\S+) \* uYN \^ 4',ty); v=(f_[n[3:]](y)*exp(1.2)*y**4).max(); out(n,v,float(m[1])*yN**4)
print('not evaluated here:',[n for n,_ in F if n not in done],'total',len(F))
