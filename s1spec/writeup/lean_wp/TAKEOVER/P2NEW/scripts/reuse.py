# Part (c): (1) sympy check of the graph jets, (2) hand-off clauses with the OLD certified base numbers (ball containing the end of slab 180)
# plus the new error parts of out/transfer3.txt [float]. The base numbers are [cert]; the sums are [est].
import json,math,re,numpy as np,sympy as sp
x,s0=sp.symbols('x'),None
K=sp.Function('K')(x); psi=sp.Function('p')(x); t=sp.Symbol('t')
D=lambda e: sp.diff(e,x).subs(sp.diff(psi,x),K)/sp.cos(psi)          # d/dxi, xi'=cos psi, psi'=K
h=[sp.tan(psi)]
for _ in range(4): h.append(D(h[-1]))
k=[sp.Symbol('K%d'%i) for i in range(4)]; S=sp.Symbol('S')             # S=sec
f=[t,k[0]*S**3,S**4*(k[1]+3*k[0]**2*t),S**5*(k[2]+10*k[0]*k[1]*t+12*k[0]**3*t**2+3*k[0]**3*S**2),
   S**6*(k[3]+15*k[0]*k[2]*t+10*k[1]**2*t+19*k[0]**2*k[1]*S**2+86*k[0]**2*k[1]*t**2+60*k[0]**4*t**3+45*k[0]**4*t*S**2)]
c=sp.Symbol('c')
for i in range(5):
  e=h[i]
  for j in range(3,0,-1): e=e.subs(sp.diff(K,x,j),k[j])
  e=e.subs(K,k[0]); a=f[i].subs({t:sp.tan(psi),S:1/sp.cos(psi)})
  d=sp.simplify(sp.expand((e-a).rewrite(sp.cos)).subs(psi,sp.Symbol('q')))
  print('h^(%d) identity residual'%(i+1),sp.simplify(d))
R='/home/claude/s1spec/step4/p2/'
w=json.load(open(R+'out_v42/final/step4/p2/out_v33/m9/win_arb_v32_31.json')); h1=json.load(open(R+'out/t9_h1_0_coh_tip32.json'))
J=np.load(R+'t6c/jets/jets_180.npz',allow_pickle=True); X=J['x']; U=lambda v: math.nextafter(float(v),math.inf)
def ks(a,b): m=(X[...,1]>=a)&(X[...,0]<=b); return [U(np.abs(J['k%d'%i][m]).max()) for i in range(4)]
txt=open('out/transfer3.txt').read()
def chg(n):
  m=re.search('^'+re.escape(n)+r'\s+base (\S+)\s+change<= (\S+)\s+sum (\S+)',txt,re.M); return [float(m[i]) for i in (1,2,3)]
def quad(n,b,thr):                                                      # energies: triangle inequality for the square root
  b0,_,s=chg(n); r=(math.sqrt(b)+math.sqrt(s)-math.sqrt(b0))**2; print('%-10s old cert base %.3e -> with new error %.3e thr %.1e room x%.3g'%(n,b,r,thr,thr/r))
print('balls of t_c used:',w['tc_ball'],h1['tc'])
print('lambda box',h1['lam'],'alpha box',h1['alpha'])
b=h1['Lambda']['sqrtLam']; print('sqrt Lambda %.3e + %.1e thr 5e-8 room x%.3g'%(b,chg('sqrt Lambda')[1],5e-8/(b+chg('sqrt Lambda')[1])))
for j,th in enumerate((1e-8,1e-6,1e-3)): quad('H2 j=%d'%j,w['shells'][j],th)
for j,th in enumerate((1e-6,5e-6,1e-5)): quad('H2f j=%d'%j,w['G_60_700'][j],th)
for j,th in enumerate((2e-7,1e-5,1e-5,1e-5)): quad('H3 j=%d'%j,w['windows_max'][j],th)
def cyl(n,a,b,L,X_,G,M,s0,m2,n3):                                       # own tangent frame, |psi|<=K0*G, sup over the whole range
  k0,k1,k2,k3=ks(a,b); ps=k0*G; t=math.tan(ps); S=1/math.cos(ps); assert G*math.cos(ps)>=X_*L
  j=[t]+[float(f[i].subs({sp.Symbol('t'):t,sp.Symbol('S'):S,k[0]:k0,k[1]:k1,k[2]:k2,k[3]:k3})) for i in range(1,5)]
  v=[t,L*j[1],L**2*j[2],L**3*j[3],L**4*j[4]*math.sqrt(2*X_),L**2*j[2]*math.sqrt(2*X_)]
  names=[' slope'," h''",' h^(3)',' h^(4)',' |h5|_L2'," |h'''|_L2"]; th=[s0,m2,M,M,M,n3]
  print(n,'hull range x in [%g,%g]: k0..k3 = %.4e %.3e %.3e %.3e; G=%g'%(a,b,k0,k1,k2,k3,G))
  for nm,vv,tt in zip(names,v,th):
    c_=chg(n+nm)[1]; print('   %-10s base(cert hull) %.3e + change %.2e = %.3e thr %.3g room x%.3g'%(nm,vv,c_,vv+c_,tt,tt/(vv+c_)))
cyl('cone',145,540,50,3,150.3,.12,.08,.03,.004)
cyl('far',255,4e5,113,2,226.6,.15,.08,.04,.004)
k0,k1,k2,k3=ks(45,360); t=math.tan(k0*150.5); S=1/math.cos(k0*150.5); v=50**3*S**5*(k2+10*k0*k1*t+12*k0**3*t*t+3*k0**3*S*S); c_=chg('K4 centre 200')[1]
print('K4 centre 200: hull [45,360] base %.3e + %.2e thr .06 room x%.3g'%(v,c_,.06/(v+c_)))
g=w['coverage']; print('ray coordinate cover',g['shells']['first_yhi'],g['shells']['last_ylo'],g['windows']['first_yhi'],g['windows']['last_ylo'],'min cos',min(g['shells']['min_cos_phi'],g['windows']['min_cos_phi']))
x9=X[...,0].max(); print('hull reaches',X[...,1].max())
