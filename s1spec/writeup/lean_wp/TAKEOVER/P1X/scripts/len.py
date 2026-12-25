"""[cert] length data of a slab: int m dsigma, w = sup |theta_c''|_2, dm h (P1Data.mean, w2, dm) from out/C_i.pkl and out/gate_i.json"""
import sys; sys.path.insert(0,'/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/P1X/scripts')
from chain import *
import pickle
setprec(256); O='/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/P1X/out/'
def cum(i): j=load(i)[2]; m,e,r,f=j['Lint']; return arb(int(m))*arb(2)**e,arb(int(r))*arb(2)**f
for i in (47,48,95):
    h,C=pickle.load(open(O+f'C_{i}.pkl','rb')); C=[[arb(a)*arb(2)**b for a,b in r] for r in C]; K=len(C)-1; M=len(C[0]); g=json.load(open(O+f'gate_{i}.json'))
    G=[[sum((C[j][n]*C[k][n]*arb(n+1)**4 for n in range(M)),arb(0)) if j<=k else None for k in range(K+1)] for j in range(K+1)]
    I=lambda m: arb(0) if m%2 else arb(2)/(1-m*m)
    T=sum((G[j][k]*(1 if j==k else 2)*(I(j+k)+I(k-j))/2 for j in range(K+1) for k in range(j,K+1)),arb(0))*arb(h)/2/2
    sup=sum((abs(G[j][k])*(1 if j==k else 2) for j in range(K+1) for k in range(j,K+1)),arb(0))/2; w=(sup*arb.pi()).sqrt()
    c=g['close']; A=arb(c['A']); lam=(arb(c['Q'])/A).root(5); z2=lam**2*A; dm=z2*(2*w+z2)/arb.pi()*arb(h)
    La,Lb=[(arb(int(load(q)[2]['L'][0]))*arb(2)**load(q)[2]['L'][1]) for q in (i,i+1)]
    print(i,'int m =',T.str(25),'w <= %.4g'%ub(w),'dm*h = %.2e'%ub(dm),'against log(L_i/L_i+1) of the old run: diff',(T-(La/Lb).log()).str(3))
j=load(96)[2]['L']; print('relative half-width of the L box at 96: %.2e'%ub(arb(int(j[2]))*arb(2)**j[3]/(arb(int(j[0]))*arb(2)**j[1])))
