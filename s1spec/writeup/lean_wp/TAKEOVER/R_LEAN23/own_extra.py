# extra rows (Cert1F, NumEIW, NumE0T.drift/strip, NumGard, FluxShell omW2, ClosureSigns); FLOAT on dense grids; written from the Lean text
import re,sys
src=open(sys.argv[1]).read()
src=src[:src.index('# ---------- F: W')]   # own_eval.py up to S1 profile
exec(compile(src.replace('for X in (20,30,40,50)','for X in (20,30,40,50,60)').replace('run(k0,p0,46,True)','run(k0,p0,61,True)').replace('end[3]-46','end[3]-61'),'own_eval','exec'))
src2=open(sys.argv[1]).read(); a=src2.index('# ---------- slow functions'); b=src2.index('# ---------- nodes')
lam=mpf(-576805778605229)/2251799813685248
exec(compile(src2[a:b],'slow','exec'))
import numpy as np
from math import *
def lit(f,n):
    s=re.findall(r'^ *%s := ([^\s]+)'%n,open(L+f).read(),re.M); assert len(s)==1,(n,s); return float(s[0])
E_=lambda n:lit('EIS/Const.lean',n); C_=lambda n:lit('E02S/Const.lean',n)
def show(n,v,b,up=True): print('%-12s %.12g  lit %.12g  %s room %.3g'%(n,v,b,'OK' if (v<=b if up else v>=b) else 'FAIL',abs(b-v)/abs(b)))
xs=[mpf(i)/64 for i in range(0,60*64+1)]+[xc0,xc1]; xs=sorted(xs)
SS=[S(x) for x in xs]; thinf=S(mpf(61)-mpf(1)/10**6)[4]
x=np.array([float(v) for v in xs]); k,m,p,q=[np.array([float(s[i]) for s in SS]) for i in range(4)]
dl=np.array([float(s[4]-thinf) for s in SS]); th=np.array([float(s[4]) for s in SS])
ry=q*np.cos(dl)-p*np.sin(dl)
ps=np.array([[float(v) for v in psi(t)] for t in xs]).T; hh=np.array([[float(v) for v in h2(t)] for t in xs]).T
R=lambda a,b:(x>=a)&(x<=b)
show('ArmEnd rayY',ry[-1],57,False);show('ArmRamp Y',ry[R(0,15)].max(),13.25);show('ArmRamp T',np.cos(dl[R(15,60)]).min(),.99,False);show('ArmRamp H',abs(np.sin(dl[R(15,60)])).max(),.1)
show('ArmCore k',abs(k[R(28,60)]).max(),1e-6);show('ArmCore pos',abs(ry-(x-2.2490776515))[R(28,60)].max(),1e-3)
show('GS2Cells',(abs(k)*(1e-4+2.5e-4*abs(ps[0])+2.5e-4**2*abs(hh[0])))[R(0,8)].max(),5.40e-4)
show('GS2 psi A',abs(ps[0])[R(8,16.25)].max(),140);show('GS2 h2 A',abs(hh[0])[R(8,16.25)].max(),430);show('GS2 psi B',abs(ps[0])[R(16.25,60)].max(),2400);show('GS2 h2 B',abs(hh[0])[R(16.25,60)].max(),32100)
show('GS2 dpsi',abs(ps[1]).max(),83.4);show('GS2 dh2',abs(hh[1]).max(),1700);show('GS2 k A',abs(k)[R(8,16.25)].max(),5e-3)
# weights, by Taylor jets
def mulj(a,b): return [sum(a[j]*b[i-j] for j in range(i+1)) for i in range(len(a))]
def pwj(a,al):
    o=[a[0]**al]
    for n in range(1,len(a)): o.append(sum((al*j-(n-j))*a[j]*o[n-j] for j in range(1,n+1))/(n*a[0]))
    return o
z=0*x;one=z+1;X=[x,one,z,z];r2=[1+x*x,2*x,one,z]
dph=[v/3 for v in mulj(X,pwj(r2,-1/3))]
t=np.clip((x-30.25)/8,0,1);tj=[t,one/8,z,z];t2=mulj(tj,tj);t4=mulj(t2,t2);pol=[35*a-84*b+70*c-20*d for a,b,c,d in zip([one,z,z,z],tj,t2,mulj(t2,tj))]
bl=mulj(t4,pol);bl=[np.where((x<=30.25)|(x>=38.25),(1.0*(x>=38.25) if i==0 else 0*x),v) for i,v in enumerate(bl)]
a4=[4*v for v in mulj(X,pwj(r2,-1.0))]; om=[(1-bl[0])]+[-v for v in bl[1:]]
dps=[u+v for u,v in zip(mulj(om,a4),mulj(bl,dph))]
D=lambda j:(j[0],j[1],2*j[2],6*j[3])
P1,P2,P3,P4=D(dps);f1_,f2_,f3_,f4_=D(dph)
def mu1Form(P1,P2,P3,P4,a2,a2p,a2pp,a1,a1p,a0):
    h=P1**2-P2;h1=2*P1*P2-P3;h2_=2*P2**2+2*P1*P3-P4;A=2*h-a2;A1=2*h1-a2p;A2=2*h2_-a2pp
    rrA=A2-2*P1*A1+h*A;rra2=a2pp-2*P1*a2p+h*a2;rrh=h2_-2*P1*h1+h*h
    V=a0-(a1p-P1*a1)/2+rra2/2-rrh/2
    return -A**2/2-rrA/2-V
IRZ=R(10.25,60)
a2=-k**2;a2p=-2*k*m;a2pp=-(2*m*m+k*p/2)
show('MU1',mu1Form(P1,P2,P3,P4,a2,a2p,a2pp,-(7*k*m+q/4),-(7*m*m+2*k*p+.25),-8*m*m-2.5*k*p)[IRZ].min(),E_('MU1'),False)
show('MU2',mu1Form(P1,P2,P3,P4,a2,a2p,a2pp,-(11*k*m)-q/4,-(11*m*m)-3*k*p-.25,-(24*m*m)-7*k*p-.5)[IRZ].min(),E_('MU2'),False)
show('E1',abs(-18.5*m*p+7*k*k*q)[IRZ].max(),E_('E1'));show('E0',abs(-(13/8)*p*p+11.5*k*m*q+2.5*k*k+2.5*k**3*p)[IRZ].max(),E_('E0'))
CO=R(0,32-float(sig)+1e-12)
show('R143',(-mu1Form(f1_,f2_,f3_,f4_,a2,a2p,a2pp,-(9*k*m)-q/4,-(9*m*m)-2.5*k*p-.25,-(15*m*m)-4.5*k*p-.25))[CO].max(),C_('R143'))
show('R163',abs(3.5*k*k*q-9*m*p)[CO].max(),C_('R163'));show('R107',abs(k**3*p+k*k+4.5*k*m*q-.625*p*p)[CO].max(),C_('R107'))
show('PSI1',P1[IRZ].max(),E_('PSI1'));show('PSI2',abs(P1**2-P2)[IRZ].max(),E_('PSI2'));show('C1W',((P1**2-P2)[IRZ].max())/2,E_('C1W'))
show('c1',(f1_**2-f2_)[R(0,34.25)].max()/2,E_('c1'));show('PHX',f1_[R(0,34.25)].max(),E_('PHX'))
kp=k*p;st=-np.cos(th);ct=np.sin(th)
show('T0',np.sqrt((P1*q/2+(1+kp)/2-1)**2+(P1/2+abs(k)/2)**2)[IRZ].max(),E_('T0'));show('T2',np.sqrt((P1*q/2+2.5*(1+kp)-1)**2+(P1/2+2.5*abs(k))**2)[IRZ].max(),E_('T2'))
show('Q2B',np.sqrt((m*p-k*k*q)**2+(m*st+k*k*ct)**2)[IRZ].max(),E_('Q2B'))
ph=(1+x*x)**(2/3)/4;ir=np.exp(ph)
for n,a,b in(('KREG01',0,1),('KREG12',1,2),('KREG24',2,4),('KREG48',4,8),('KREG812',8,12)): show(n,ir[R(a,b)].max(),E_(n))
show('KWIR',(1+16.25**2)**2,E_('KWIR'))
# psi by integration (mpmath-free Gauss)
gx,gw=np.polynomial.legendre.leggauss(20)
def dpsi(u):
    t=np.clip((u-30.25)/8,0,1);s=t**4*(35-84*t+70*t*t-20*t**3);return (1-s)*4*u/(1+u*u)+s*u/3*(1+u*u)**(-1/3)
psiG=np.zeros(len(x))
for i in range(1,len(x)): h=x[i]-x[i-1];psiG[i]=psiG[i-1]+h/2*np.dot(gw,dpsi((x[i]+x[i-1])/2+h/2*gx))
psf=lambda u:np.interp(u,x,psiG)
def integ(f,a,b,n):
    e=np.linspace(a,b,n+1);tot=0
    for u,v in zip(e,e[1:]): tot+=(v-u)/2*np.dot(gw,f((u+v)/2+(v-u)/2*gx))
    return tot
def psA(u): # accurate psi at array u
    out=[]
    for y in np.atleast_1d(u):
        i=min(np.searchsorted(x,y,'right')-1,len(x)-1);h=y-x[i];out.append(psiG[i]+h/2*np.dot(gw,dpsi(x[i]+h/2+h/2*gx)))
    return np.array(out)
show('PHI34',integ(lambda u:np.exp(psA(u)),16.25,34.25,72),E_('PHI34'));show('KW',np.exp(psiG[R(16.25,34.25)]).max(),E_('KW'))
show('omW2',integ(lambda u:np.exp(-psA(u)),57,60,48),float(re.search(r'def omW2 : ℝ := (\S+)',open(L+'Flux3/ShellNum.lean').read()).group(1)))
rho_=lambda u:np.exp(-(1+u*u)**(2/3)/4);X0,X1=float(xc0),float(xc1)
show('IR',integ(rho_,X0,X1,24),C_('IR'));show('IRW',sqrt(integ(lambda u:rho_(u)**2*np.exp(psA(u)),X0,X1,24)),C_('IRW'))
show('RW',(np.exp(-ph+psiG))[R(X0-1e-12,X1+1e-12)].max(),C_('RW'))
# drift at |alpha|<=2.5e-4: u0=al psi+al^2 h2
W={'AG':[],'CD1':[],'CD0':[],'CA1':[],'CA0':[],'CB0':[]}
for al in np.linspace(-2.5e-4,2.5e-4,41):
    u=abs(al*ps[0]+al*al*hh[0]);du=abs(al*ps[1]+al*al*hh[1]);g=1-abs(k)*(u+.02)
    W['AG'].append(g[CO].min());W['CD1'].append((abs(q)*abs(k)/(4*g**2))[CO].max());W['CD0'].append((abs(q)*du*k*k/(4*g**3))[CO].max())
    W['CA1'].append((abs(q)/g)[CO].max());W['CA0'].append((abs(q)*du*abs(k)/g**2)[CO].max());W['CB0'].append((du*abs(k)/g**2)[CO].max())
show('AG_MIN',min(W['AG']),C_('AG_MIN'),False)
for n in('CD1','CD0','CA1','CA0','CB0'): show(n,max(W[n]),C_(n))
# ClosureSigns: trapezoid, fixed point 200 bits
s=open(L+'C1/Gamma0Data.lean').read()
md=[(int(a),int(b),int(c)) for a,b,c in re.findall(r'\((\d+), (-?\d+), (-?\d+)\)',s)]
ends=[mpf(re.search(r'def b2_%s_q : ℚ := (-?[\d.]+)'%e,s).group(1)) for e in('lo','hi')]
print('modes',len(md),'max n',max(a for a,_,_ in md), '2 in modes',any(a==2 for a,_,_ in md))
for M in (3000,4096):
    tab=np.array([int(mp.nint(mp.sin(mp.pi*i/M)*mpf(2)**200)) for i in range(2*M)],dtype=object); j=np.arange(M+1)
    acc=np.array([0]*(M+1),dtype=object)
    for n,a_,e in md: acc=acc+tab[(n*j)%(2*M)]*(int(mp.nint(mpf(a_)*mpf(2)**(e+200))))
    base=[mpf(int(v))/mpf(2)**400 for v in acc]
    for nm,b in zip(('lo','hi'),ends):
        v=[mp.cos(mp.pi*i/M+base[i]+b*mp.sin(2*mp.pi*i/M)) for i in range(M+1)]
        print('closureInt(b2_%s) M=%d'%(nm,M),mp.nstr((mp.fsum(v)-(v[0]+v[-1])/2)*mp.pi/M,12),flush=True)
