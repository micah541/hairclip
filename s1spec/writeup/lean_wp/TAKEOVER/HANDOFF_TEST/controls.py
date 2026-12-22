"""Negative controls (does the test see a wrong convention?), graph-equation signs (Lean GraphOpDefs vs direct geometry), Cert facts on S1, xi_1."""
from handoff import *
B=Base(f'{OUT}/base_180_-1.npz'); (xc,L,al),_=solve_frame(B); sc=np.exp(B.lnlam); lam=sc*L
print('xi1: P1 tip',19.0627088,'; see out/xi.json')
r=json.load(open(OUT+'/xi.json')); s2=r[1]; s1=r[0]
# start: t96 lies in base slab 2 at tc=982986695892350/2^50
tca=982986695892350/2**50
from numpy.polynomial import polynomial as P
b2m,b2p=Base(f'{OUT}/base_2_-1.npz'),Base(f'{OUT}/base_2_+1.npz')
rem=(1-tca)/2*.15*.6825*s2[3]*(1+.0095/2*(1)); tip1=19.0627088+(r[-1][4]-(s2[4]-rem)); print('tip Re gamma(t1,pi)',tip1,' xi1(tc=+1)',tip1+sc*0+np.exp(-9.642351890413455)*(2.500806276619802+1.0071e-4),' t: 4.5978505394858304 + sum dt',4.5978505394858304+r[-1][5]-(s2[5]-(1-tca)/2*.15*s2[3]**4))
fl=lambda ok: 'ok  ' if ok else 'FAIL'
yy,ww=geo(14,60)
def H2(ray,sg,alp,sig=1):
    F=sD(chart_h(B,xc,L,yy,ray)[2],yy); U=U1D(alp,yy); return [shellE(sg*F[j]-U[j],yy,ww) for j in range(3)]
print('baseline h2',H2(None,1,al)); print('C1 alpha sign flipped in U1: h2',H2(None,1,-al),'thr 1e-8 1e-6 1e-3')
l,u,u1,u2,u3,_=chart_u(B,xc,L,Xq); 
E=energies(wjets([u,u1,u2,u3],-al,Xq)); print('C2 alpha sign flipped in wOf: sqrtLam',E[3]**.5,'thr 5e-8')
print('C3 normal flipped (nu=-iT): u->-u, best alpha ->',-al,'; with S.rayPt unchanged h2 =',H2(None,1,-al),' -> inconsistent, FAIL')
print('C4 ray chart on the mirror arm (conj ray, conj curve): f -> -f, h2',H2(None,-1,al))
E=energies(wjets([u,u1,u2,u3],al,Xq)); print('C5 full-line norms: sqrtLam',(2*E[3])**.5,'(constraints: even integrands, unchanged)')
# C6 tip parameter 0
G,T,k=B.full(np.array([B.ell])); print('C6 tip parameter 0 with this P1: c(0)=',(G[0]-xc)/L,' Gamma(0)=',-S.D,' nu(0)=+1 -> u(0)=',((G[0]-xc)/L).real+S.D,' |k u|(0)=',abs(((G[0]-xc)/L).real+S.D)*S.k0,'thr 0.5')
print('   any other P1 with tip 0: |k u|<=1/2,|u\'|<=1 needs lam ~ k0/|k(far)|: k(far) physical',k[0][0]/sc,'=> lam ~',S.k0/abs(k[0][0]/sc),'>> 6.75e-5')
# C7 thetaEnd = 2 pi
print('C7 thetaEnd=2pi: far_end sign (pi)*(theta60-pi) =',np.pi*(-np.pi*chart_u(B,xc,L,np.array([60.]))[0][0]/B.ell),'needs >=0 -> FAIL; vartheta700 in [vartheta490,2pi]? ',chart_h(B,xc,L,np.array([700.]))[0][0]<chart_h(B,xc,L,np.array([490.]))[0][0],'-> FAIL')
# C8 unit of lambda: physical-radius reading of ranges
print('C8 cU=1.3056 vs A*C1 of psi3C:',(1-4*LAMT)*DAT['psiC1'],' exponent',-4*LAMT)
# ---- graph equation
src=open(REPO+'/GraphOpDefs.lean').read(); co={}
for nm in('c000','c001','c010','c100','c110','c200','c300'):
    e=re.search(r'def '+nm+r' \(Ji al k m p q u0 u1 : ℝ\) : ℝ :=\n(.*?)\n\n',src,re.S).group(1); co[nm]=eval('lambda Ji,al,k,m,p,q,u0,u1: '+' '.join(e.split()).replace('^','**'))
def graphRHS(a,b,x,U):
    s=S.st(np.array([x])); k,m,p,q,T=[s[n][0] for n in 'kmpqT']; u0,u1,u2,u3,u4=U; g=1-k*u0; Ji=1/np.sqrt(g*g+u1*u1); c={n:f(Ji,g,k,m,p,q,u0,u1) for n,f in co.items()}
    F=c['c000']+c['c100']*u2+c['c010']*u3+c['c001']*u4+c['c110']*u2*u3+c['c200']*u2*u2+c['c300']*u2**3+(p+u0-u1*q/g)/4
    return F-a*(p+u0-u1*q/g)+b*(T.imag+u1*T.real/g)
def direct(a,bf,x0,uf):
    """Gamma_t = -k_ss N + (1/4-a) Gamma + bf*1 (frame law t'=lam^4, lam'=-(1/4-a)lam, xi'=-lam bf); u_t = <Gamma_t,N>/<nu,N>"""
    n=36; r=.5; z=np.cos(np.pi*np.arange(n+1)/n); X=x0+r*z; s=S.st(X); c=s['G']+uf(X)*1j*s['T']
    D=lambda f: Ch.Chebyshev(Ch.chebfit(z,f.real,n)+1j*Ch.chebfit(z,f.imag,n))
    c1=D(c).deriv()(z)/r; J=abs(c1); t=c1/J; ds=lambda f: D(f+0j).deriv()(z)/r/J
    kap=(ds(t)*np.conj(1j*t)).real; kss=ds(ds(kap)); i=n//2; N=1j*t[i]; V=-kss[i].real+((1/4-a)*(c[i]*np.conj(N)).real)+bf*N.real; return V/((1j*s['T'][i])*np.conj(N)).real
uf=lambda X: .05*np.cos(X)+.02*np.sin(2*X); 
for x0 in(.7,2.5,5.):
    U=[.05*np.cos(x0)+.02*np.sin(2*x0),-.05*np.sin(x0)+.04*np.cos(2*x0),-.05*np.cos(x0)-.08*np.sin(2*x0),.05*np.sin(x0)-.16*np.cos(2*x0),.05*np.cos(x0)+.32*np.sin(2*x0)]
    print(f'graph eq x={x0}: Lean RHS(a=.03,b_graph=-.07) {graphRHS(.03,-.07,x0,U):.9f}  direct(a=.03,b_frame=+.07) {direct(.03,.07,x0,uf):.9f}   wrong b sign {graphRHS(.03,.07,x0,U):.5f}')
# ---- Cert facts on S1 (sign / side sensitive ones)
x=np.linspace(0,60,6001); s=S.st(x); ry=np.conj(S.ray)*s['G']; rt=np.conj(S.ray)*s['T']; g=lambda n: (x>=n[0])&(x<=n[1])
Wk=np.sum((Wq*sq['k'])[Xq<=8]); xx,w8=gl(np.linspace(0,8-S.sig,60)); print('turning(X0)',np.sum(w8*S.st(xx)['k']),'>=3.4321 ; X0',8-S.sig,'<=10.2491; -sigmaTip',-S.sig,'in [2.2490776505754,2.2490776515195]')
print('ArmEndS',ry[-1].real,'>=57',abs(rt[-1].imag),'<=.1; ArmRampS max rayY on [0,15]',ry[g((0,15))].real.max(),'<=13.25, min rayY(T) [15,60]',rt[g((15,60))].real.min(),'>=.99, max|rayH(T)|',abs(rt[g((15,60))].imag).max(),'<=.1')
m=g((28,60)); print('ArmCoreS |k|',s['k'][m].max(),'|k\'|',abs(s['m'][m]).max(),'|rayH T|',abs(rt[m].imag).max(),'<=1e-6; |rayY-(x-yShift)|',abs(ry[m].real-(x[m]-2.2490776515)).max(),'<=1e-3')
a=2.5e-4; m=g((0,8)); print('GS2Cells',(abs(s['k'])*(1e-4+a*abs(psi3(x))+a*a*abs(h2(x))))[m].max(),'<=5.40e-4; |psi3\'|',abs(psi3(x,1)).max(),'<=83.4 |h2\'|',abs(h2(x,1)).max(),'<=1700')
for nm,rg in(('[8,16.25]',(8,16.25)),('[16.25,60]',(16.25,60))): m=g(rg); print('GS2Sups',nm,abs(s['k'][m]).max(),abs(psi3(x)[m]).max(),abs(h2(x)[m]).max())
