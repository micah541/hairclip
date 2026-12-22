"""Own float recomputation of G1,q_j,G3,cc,c0pp (Lemma L), per slab, from t6c jets (numpy, finer strip quadrature, mid-point refined by max over hull)."""
import sys,json,numpy as np
S='/home/claude/s1spec/step4/'; sys.dont_write_bytecode=True
L=json.load(open(S+'p2/v43/out/lin43.json')); per=L['per_slab']; mu,e=.036,1e-5
rho=lambda x:np.exp(-(1+x*x)**(2/3)/4); T0=2.249077651121112
XE=32+T0; X1=29+T0; PH1=XE/(3*(1+XE**2)**(1/3)); s=(1/(2*e**.5)+.5804)**.5
H2=lambda x:(x+2*x**3/3+x**5/5)-(16.25+2*16.25**3/3+16.25**5/5)
ce2=lambda x:np.where(x<=16.25,(PH1+2*s)/rho(x),(PH1+2*s)/rho(16.25)+H2(x)/mu)
P=np.polynomial.Polynomial([0,0,0,0,35,-84,70,-20]); D=[P.deriv(m) for m in range(5)]
def Phi(s_):  # flattening: Phi'=1-psi(2s-1)
    psi=np.polynomial.Polynomial([0,0,0,0,0,21/4,-49/8,15/8]).integ(); u=np.clip(2*s_-1,0,1); return s_-psi(u)/2
print('Phi(1)',Phi(np.array(1.)))
def grid(J,n,xa,xb):  # sample points inside cells
    X=J['x'].reshape(-1,2); return X
bad=0; out={}
for sl in [2,3,10,25,60,100,150,180]:
    z=np.load(S+f'p2/t6c/jets/jets_{sl:03d}.npz'); X=z['x'].reshape(-1,2); mg=lambda k:np.abs(z[k].reshape(-1,2)).max(1); K=[mg(f'k{m}') for m in range(5)]; b1=mg('b1'); r=[mg('r'),mg('r1'),mg('r2')]
    ell=X.max()
    g3=0;cc=cp=0;G1=0;q=[0]*4
    for i in np.argsort(X[:,0]):
        a,b=X[i]
        if b<=10.25: continue
        a=max(a,10.25); t=np.linspace(a,b,9); t=(t[1:]+t[:-1])/2; h=(b-a)/8
        Wf=(1+(ell*Phi(t/ell))**2)**-2.
        g3+=(h*Wf*(10*K[1][i]*K[2][i]+4*K[0][i]*K[3][i])**2*ce2(t)).sum()
        cc=max(cc,74*K[1][i]*K[2][i]+28*K[0][i]*K[3][i]+3*(K[1][i]*r[0][i]+K[0][i]*r[1][i])); cp=max(cp,26*K[2][i]**2+36*K[1][i]*K[3][i]+10*K[0][i]*K[4][i]+K[2][i]*r[0][i]+2*K[1][i]*r[1][i]+K[0][i]*r[2][i])
        if b>X1 and a<XE:
            t=np.linspace(max(a,X1),min(b,XE),201); h=t[1]-t[0]; t=(t[1:]+t[:-1])/2; u=(XE-t)/3
            c=[abs(D[m](u))/3**m for m in range(5)]
            c0=c[4]+K[0][i]**2*c[2]+b1[i]*c[1]; c1=4*c[3]+2*K[0][i]**2*c[1]
            G1+=(h*rho(t)*c0**2*ce2(t)).sum(); q[0]+=(h*rho(t)*c0*ce2(t)**.5).sum()
            for m,cm in((1,c1),(2,6*c[2]),(3,4*c[1])): q[m]+=(h*rho(t)**2*cm**2*(1+t*t)**2).sum()
    SP=L['sup_phi']; o=dict(G1=G1**.5,q0=SP*q[0],q1=SP*q[1]**.5,q2=SP*q[2]**.5,q3=SP*q[3]**.5,G3=g3**.5,cc=cc,c0pp=cp); p=per[str(sl)]
    ref=dict(G1=p['G1'],q0=p['q'][0],q1=p['q'][1],q2=p['q'][2],q3=p['q'][3],G3=p['G3'],cc=p['cc'],c0pp=p['c0pp'])
    print(sl,{k:f'{o[k]:.4e} ({ref[k]/o[k]:.3f})' for k in o})
print('max over slabs',{k:max(v[k] for v in per.values()) for k in ('G1','G3','cc','c0pp','S1ramp','Send')},[max(v['q'][j] for v in per.values()) for j in range(4)],'supphi',L['sup_phi'])
