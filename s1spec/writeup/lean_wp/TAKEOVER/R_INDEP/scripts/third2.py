"""third route, part 2: far-field / weight / profile-free rows by direct maximisation of the Lean definitions (sympy derivatives, scipy), and S1 pointwise rows."""
import sys,json,re,numpy as np,sympy as sp
from scipy.optimize import minimize
S={r['field']:r for r in json.load(open('/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/INDEP_CHECK/out/SUMMARY.json'))['rows']}
g_=lambda s:float(re.sub(r'[\[\]]','',s).split('+/-')[0]) if s else None
OUT=[]
def R(n,v,sense='<='):
    r=S[n]; own=g_(r['own_hi'] or r['own_lo']); lean=g_(r['lean']); ok=v<=lean if sense=='<=' else v>=lean; OUT.append((n,v,own,lean,ok)); print('%-36s third %.12g checker %.12g (rel %.1e) lean %.12g %s'%(n,v,own,abs(v-own)/abs(own),lean,'ok' if ok else '*** EXCEEDS'),flush=True)
def maxi(f,box,n=60,k=6):
    ax=[np.linspace(a,b,n if len(box)<3 else 28) for a,b in box]; G=np.meshgrid(*ax,indexing='ij'); v=np.nan_to_num(f(*G),nan=-1); best=-1
    for i in np.argsort(v.ravel())[::-1][:k]:
        x0=[g.ravel()[i] for g in G]; r=minimize(lambda x:-float(f(*[np.clip(z,a,b) for z,(a,b) in zip(x,box)])),x0,method='Nelder-Mead',options=dict(xatol=1e-13,fatol=1e-15,maxiter=6000,maxfev=6000)); best=max(best,-r.fun,v.ravel()[i])
    return best
s,w,g,v=sp.symbols('s w g v',real=True); l2=sp.log(2); l1=sp.log(sp.Rational(3,2)); q=sp.Rational
def WU(x): return 1/(sp.exp(-4*(x+q(3,10)))+1+sp.exp(4*(x-l1-q(3,10))))
phi=sp.exp(sp.exp(-s)/1000); DUg=1+g*sp.exp(-4*s); uS=lambda t:10*t**3-15*t**4+6*t**5
Th=WU(s-sp.log(56)-w)*DUg*phi; eta=uS((s-sp.log(28))/l2); e2=eta**2
lam=lambda e,a:sp.lambdify(a,e,'numpy',cse=True)
def ratio(T,k): return sp.diff(T,s,k)/T if k else sp.Integer(1)
def ker(cs,Yc,T,E2):
    t=0
    for m,c in cs: t=t+c*sp.Abs(sum(sp.binomial(m,l)*sp.diff(E2,s,l)*ratio(T,m-l) for l in range(1,m+1)))
    L=-4+ratio(T,1); return t+Yc*sp.Abs(sp.diff(E2,s,2)+2*L*sp.diff(E2,s))/2
txt=open('/mnt/c/Users/micahw/hairclip/lean/CWFlow/Hairclip/LemmaU/NumUHairComps.lean',encoding='utf-8').read()
def comps(n): return [(int(a),float(b)) for a,b in re.findall(r'\((\d+), ([\d.e+-]+)\)',re.search('def '+n+r' : UComps := \[(.*?)\]',txt,re.S)[1])]
In=[(np.log(28),np.log(56)),(0,3),(3e5,6.4e5)]; A=(s,w,g)
for n,Yc in (('Kraw_22',1320.22),('Kz_2_123',0),('Kraw_12',0)): R('QLinkL.'+n,maxi(lam(ker(comps('comps_'+n),Yc,Th,e2),A),In))
L=-4+ratio(Th,1); R('QLinkL.C_eta',maxi(lam(sp.Abs(L*eta*sp.diff(eta,s)+sp.diff(eta,s)**2+eta*sp.diff(eta,s,2)),A),In))
R('QLinkL.L_max',maxi(lam(sp.Abs(L-0).subs(g,361147),(s,w)),In[:2]))
sr=sp.Symbol('sr'); T=WU(s-sr)*DUg.subs(g,361147)*phi
R('QLinkL.G3_Theta_phi',maxi(lam(sp.Abs(ratio(T,3)),(s,sr)),[(np.log(28),9),(np.log(56),9)])); R('QLinkL.G2_Theta_phi',maxi(lam(sp.Abs(ratio(T,2)),(s,sr)),[(np.log(28),9),(np.log(56),9)]))
c2=lam(sp.exp(s)/28*T,(s,sr)); 
for a,b in ((56,60),(200,220)): R('LaunchLink.c2_c%d_%d'%(a,b),maxi(c2,[(np.log(28),np.log(60)),(np.log(a),np.log(b))]))
W=lam(WU(s),(s,)); i=np.arange(200); R('QLinkL.qD',float((1+361147/350**4)*np.exp(1/350000)*W(np.log(350/56)+i*np.log(1.5)).sum()/.73492))
x,wq=np.polynomial.legendre.leggauss(400); a,b=np.log(28),np.log(350); xs=(a+b)/2+x*(b-a)/2; pE=5123/5000
print('raw Delta integral',float(np.sum(wq*(b-a)/2*lam(WU(s-sp.log(56))*DUg.subs(g,361147)*phi*sp.exp(2*q(5123,5000)*s),(s,))(xs))))
xs=np.linspace(-20,20,400001); R('QLinkL.int_W_em2s',float(np.trapezoid(W(xs)*np.exp(-2*xs),xs)))
# outer
eO=1-uS((s-sp.log(253))/l1); TO=WU(s-sp.log(253)+sp.Symbol('zz'))
f=sp.Symbol('f'); cA=1/(1+f**2)**2; cB=-3*f/(1+f**2)**3; ff=np.linspace(-.5,.5,200001)
for n,c,k,M in (('NumFabL2.O_b6',cB,6,.5),('NumFab.ramp_b3',cB,3,.05),('NumFabL2.O_a5',cA,5,.5),('QLinkL.Fb_8_base',cB,8,.15)): xx=np.linspace(-M,M,200001); R(n,float(np.abs(lam(sp.diff(c,f,k),(f,))(xx)).max()))
# forcing integrals: Feps2_i at alpha1
al=q(3,20000); V=q(816,625)*al*sp.exp(q(5123,5000)*s); a_=1/(1+V**2)**2; b_=-3*V/(1+V**2)**3; sl=a_*(sp.diff(V,s,2)-sp.diff(V,s))+b_*sp.diff(V,s)**2; Re=-sp.exp(-4*s)*(sp.diff(sl,s,2)-5*sp.diff(sl,s)+6*sl)
aa,bb=np.log(14),np.log(700); xs=(aa+bb)/2+x*(bb-aa)/2
for i in (0,1): R('NumForc.Feps2_%d'%i,float(np.sum(wq*(bb-aa)/2*lam(28*sp.exp(-s)*sp.diff(Re,s,i)**2,(s,))(xs))))
R('NumForc2.Feps2_2',float(np.sum(wq*(bb-aa)/2*lam(28*sp.exp(-s)*sp.diff(Re,s,2)**2,(s,))(xs)))); R('NumUprof.U_350',float(816/625*1.5e-4*350**pE)); R('NumForc.I_int',float(28*(700**(2*pE-1)-14**(2*pE-1))/(2*pE-1)))
t=sp.Symbol('t'); tt=np.linspace(0,1,1000001); y=350*2**tt; eps=y**-4*28/y; R('NumOuter2.sup_e2_over_theta',float((eps*(1-tt)**5).max())); R('NumOuter2.sup_thetaQ',float((eps*tt**4/(1+3*tt+6*tt**2)**2).max()))
R('NumOuter.HF',float((4*eps*((30*tt**2-60*tt**3+30*tt**4)/np.log(2))**2).max()))
json.dump([[a,b,c,d,bool(e)] for a,b,c,d,e in OUT],open(sys.argv[1],'w'),indent=1)
