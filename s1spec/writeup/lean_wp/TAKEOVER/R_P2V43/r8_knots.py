"""Recover the xtip under which the proof-tree store is a closed base: (1) candidates: pow results +-1ulp per knot; integer least squares on r(x) - r_kit(x), slab 40, tc .3;
(2) verify on other slabs: turning defect and closing."""
import sys; sys.dont_write_bytecode=True
import json,time
exec(open('r6_resid.py').read().split("for sl in map")[0]); m7=open('r7_mesh.py').read(); exec("def turn"+m7.split("def turn")[1].split("from fractions")[0])
A0=S+'t1/polished_v2'; K='/home/claude/s1spec/kit4bv4_run_wsl1/step4/t1/polished_v2'; tc=arb('0.3')
def setx(B,v): B.mesh.xtip=v; B._mesh_tms(); B._scalars()
# local detector: kappa_tau - (theta-evolution) is heavy; use k at fixed x: kappa(x) of the two stores (true solutions agree to the seed change) -> knots act through h^m scalings
def kap(B,xs,ders=3):
    k=[x(tc) for x in B.x]; out=[]; P={}
    for x in xs:
        e=max(j for j in range(B.N) if float(k[j].mid())<x); h=k[e+1]-k[e]; s=(arb(x)-k[e])*2/h-1
        if e not in P:
            d,_=B.local_coeffs(e); P[e]=sum((B.Ns[q]*dq(tc) for q,dq in enumerate(d)),arb_poly([0]))
        p=P[e]; r=[]
        for j in range(ders+1): r.append(float((p(s)*(2/h)**j).mid()) if j<0 else p(s)*(2/h)**j); p=p.derivative()
        out+=r
    return out
B=SlabBase(40,poldir=A0); v0=B.mesh.xtip.copy(); BK=SlabBase(40,poldir=K); xs=[(v0[i]+v0[i+1])/2 for i in range(40)]+[v0[i]+.23*(v0[i+1]-v0[i]) for i in range(40)]
ref=kap(BK,xs); base=kap(B,xs); D=np.array([float((a-b).mid()) for a,b in zip(base,ref)]); G=[]; U=np.spacing(v0)
for j in range(1,40):
    v=v0.copy(); v[j]=np.nextafter(v[j],np.inf); setx(B,v); G.append([float((a-b).mid()) for a,b in zip(kap(B,xs),base)])
G=np.array(G).T; w=1/np.sqrt((G**2).sum(1)+1e-60); n,res,rk,sv=np.linalg.lstsq(G*w[:,None],-D*w,rcond=None)
print('rms D',np.sqrt((D**2).mean()),'fit resid rel',np.linalg.norm(G*w[:,None]@n+D*w)/np.linalg.norm(D*w),'cond',sv[0]/sv[-1]); print('fitted ulps',np.round(n,2))
v=v0.copy(); 
for j in range(39):
    for _ in range(int(abs(round(n[j])))): v[j+1]=np.nextafter(v[j+1],np.sign(n[j])*np.inf)
np.save('xtip_fit.npy',v); json.dump(dict(ulps=[int(round(a)) for a in n],xtip=[a.hex() for a in map(float,v)]),open('xtip_fit.json','w'))
for sl in (3,40,100,180): B=SlabBase(sl,poldir=A0); setx(B,v); print(sl,'defect with fitted knots %.3e'%turn(B))
