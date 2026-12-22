"""Phi_F = F(u0) - lamt(alpha psi3 + 2 alpha^2 h2), u0=alpha psi3+alpha^2 h2, must be O(alpha^3) if L, F, psi3, h2 and lamt share one convention."""
src=open('controls.py').read(); exec(src.split("B=Base(")[0]); exec("src=open(REPO"+src.split("src=open(REPO")[1].split("def direct")[0])
for x in (1.2,3.3,6.5,12.3,25.):
    o=[]
    for a in (2e-3,1e-3):
        for h in (1,-1):
            U=[a*psi3(np.array([x]),d)[0]+h*a*a*h2(np.array([x]),d)[0] for d in range(5)]; o.append((graphRHS(0,0,x,U)-LAMT*(a*psi3(np.array([x]))[0]+2*h*a*a*h2(np.array([x]))[0]))/a**2)
    print(f'x={x}: Phi_F/alpha^2 at alpha=2e-3,1e-3: {o[0]:.3e} {o[2]:.3e}  (h2 sign flipped: {o[1]:.3e} {o[3]:.3e})')
import json; r=json.load(open('out/clauses.json')); a=[r[t]['P1']['alpha'] for t in('-1','+1')]; print('alpha growth rate over slab 180:',np.log(a[1]/a[0])/.15,'lamt',LAMT, ' lam rate',np.log(r['+1']['P1']['lam']/r['-1']['P1']['lam'])/.15,'(expect -1/4)')
xx=np.linspace(0,60,120001); G=S.st(xx)['G']; i=np.where(np.diff(np.sign(G.imag))!=0)[0]; print('S1 axis crossings on x in (0,60]:',xx[i[i>0]],G.real[i[i>0]])
