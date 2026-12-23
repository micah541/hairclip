"""Delta check M-1, third route (point values, high precision, not rigorous): the f3 that step 4 uses against the Lean definition f3Of.
(a) own joint Taylor integration: profile forward from (k0,D) (first digits of prof.pkl only), adjoint IVP backward from sigma=32 with ws0..3 read from step3/inA5.txt.
(b) own transcription of Lean f3Half (Def.lean, Bump.lean), F1, F3 from the solution at 0.
(c) step 4's own generator ibp_boxes.boxes() is run unchanged; in every box chi*f1, chi*f2, chi*f3, rho and the quadrature weight are compared with (a),(b) at 3 points."""
import sys,pickle,time
sys.path.insert(0,'/home/claude/s1spec/step3nl/agent_mod/ibp')
from flint import arb,ctx
sys.dont_write_bytecode=True
import ibp_boxes as IB
ctx.prec=500; M=40; t0=time.time(); m=lambda z:arb(arb(z).mid())
d=pickle.load(open('/home/claude/s1spec/indep_check_scratch/prof.pkl','rb')); k0,p0=m(arb(*d['k0'])),m(arb(*d['p0'])); del d
LT=arb(-0.2561532224577463); H=arb(1)/16
def prof(u):       # coefficients of k,m,p,q,th-frame C=cos(th),S=sin(th) with th'=k, th(0)=0
    c=[[z] for z in u]; K,Mm,P,Q,C,S=c
    for n in range(M):
        cv=lambda A,B:sum((A[i]*B[n-i] for i in range(n+1)),arb(0))
        a=[Mm[n],P[n]/4,-cv(K,Q),(1 if n==0 else 0)+cv(K,P),-cv(K,S),cv(K,C)]
        for w,z in zip(c,a): w.append(m(z/(n+1)))
    return c
def ev(c,h,dd=0):
    s=arb(0)
    for j in range(len(c)-1,dd-1,-1):
        b=1
        for t in range(dd): b*=j-t
        s=s*h+c[j]*b
    return m(s)
u=[k0,arb(0),p0,arb(0),arb(1),arb(0)]; PC=[]; sig=None
for i in range(560):
    c=prof(u); PC.append(c); u=[ev(z,H) for z in c]
# sigma_tip: q - sigma -> 0 at infinity: sigma_tip = -lim(q - x); q+4km.. use q-x at 35
sig=m(-(u[3]-35)+0*u[0]); # correction q=sigma+4kk'+4J, J=int k'^2 (tiny)
sig=m(35*0+ (u[3]-4*u[0]*u[1])-35); print('sigma_tip',sig.str(20))
def shift(c,h):    # Taylor shift of the polynomial
    c=list(c); n=len(c)
    for i in range(n):
        for j in range(n-2,i-1,-1): c[j]=c[j]+h*c[j+1]
    return [m(z) for z in c]
def adj(i,tb,W):   # W=(W,W',W'',W''') at x_i+tb -> coefficients about it
    K,Mm,P,Q,_,_=[shift(z,tb) for z in PC[i]]; w=[W[0],W[1],W[2]/2,W[3]/6]
    n1=len(K); k2=[sum((K[a]*K[b-a] for a in range(b+1)),arb(0)) for b in range(n1)]; km=[sum((K[a]*Mm[b-a] for a in range(b+1)),arb(0))+Q[b]/4 for b in range(n1)]
    for n in range(M-3):
        s=(arb(1)/2-LT)*w[n]
        for a in range(n+1): s+=-k2[a]*w[n-a+2]*(n-a+2)*(n-a+1)+km[a]*w[n-a+1]*(n-a+1)
        w.append(m(s/((n+1)*(n+2)*(n+3)*(n+4))))
    return w
L=open('/home/claude/s1spec/step3/inA5.txt').read().splitlines(); nB=int(L[0].split()[0]); names=[z for z in L if z.startswith('time:')][0].split('var:')[1].split(';')[0].split(',')
i0=[j for j,z in enumerate(L) if z.startswith('time:')][0]
# find the first block of nB two-number rows containing C=(1,1),S=(0,0) in the order of names
for s in range(i0,len(L)):
    try: rows=[tuple(map(float,z.split())) for z in L[s:s+nB]]
    except ValueError: continue
    if all(len(r)==2 for r in rows) and rows[1]==(1.,1.) and rows[2]==(0.,0.) and len(rows)==nB: break
ws=[rows[names.index('ws%d'%j)] for j in range(4)]; print('row',s,'ws',ws)
rho=lambda x:(-(((1+x*x).log()*2/3).exp())/4).exp()
x0=32-sig; i=int(float(x0)*16); W=[rho(x0)*arb(z[0]) for z in ws]; tb=x0-arb(i)/16; w=adj(i,m(tb),W); W=[ev(w,-m(tb),e) for e in range(4)]; WC={}
AT=[None]*(i+1)
AT[i]=adj(i,arb(0),W)
for j in range(i-1,-1,-1): w=AT[j+1]; W=[ev(w,-H,e) for e in range(4)]; AT[j]=adj(j,arb(0),W)
e4=(arb(1)/4).exp(); F1=ev(AT[0],arb(0),1)*e4; F3=(ev(AT[0],arb(0),3)+ev(AT[0],arb(0),1))*e4; print('F0',(ev(AT[0],arb(0))*e4).str(12),'F1',F1.str(6),'F3',F3.str(6),round(time.time()-t0))
T0=arb(2884857583980813)/281474976710656; c=(8-sig)/T0; LF=4*c; aa=c*F1; bb=c**3*F3+c*F1*24/16
def S7(t): return arb(0) if bool(t<=0) else arb(1) if bool(t>=1) else t**4*(35-84*t+70*t*t-20*t**3)
def pts(x):
    j=min(int(float(x)*16),len(AT)-1); h=x-arb(j)/16; k,_,p,q,C,_=[ev(z,h) for z in PC[j]]; ch=S7((32-(x+sig))/3); r=rho(x); F=ev(AT[j],h)/r
    s=x/LF; g=ch*F-(0 if bool(s>=1) else (aa*4*s+bb*arb(32)/3*s**3)*(1-s*s)**4); return ch*ch*p,ch*ch*C,ch*g,r
out=[0]*4; mx=[0.]*4; n=0; cov=arb(0); prev=None; worst=[]
for b in IB.boxes():
    n+=1; X=b['X']; cov+=b['dX']
    for f in (-0.9,0.,0.9):
        x=m(X.mid()+arb(f)*X.rad())
        if bool(x<0) or bool(x>x0): continue
        V=pts(x); E=(b['g'][1][0],b['g'][2][0],b['g'][3][0],b['rho'])
        for j in range(4):
            dd=float(abs(V[j]-E[j].mid()))/max(float(E[j].rad()),1e-300); mx[j]=max(mx[j],dd)
            if dd>1: out[j]+=1; worst.append((n,j,float(x),float(V[j]),E[j].str(8)))
print('boxes',n,'outside (chi f1, chi f2, chi f3, rho)',out,'max dist/rad',mx); print('sum dX - (32-sigma_tip)',float(cov.mid()-x0.mid()),float(cov.rad())); print(worst[:5]); print('A_MAG,B_MAG',IB.A_MAG,IB.B_MAG,'own a,b',aa.str(6),bb.str(6),'sec',round(time.time()-t0))
